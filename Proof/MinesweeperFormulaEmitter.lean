import Proof.MinesweeperCellEmitter

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-!
# Formula-level cell emission for the Minesweeper reduction

The block- and row-level emitter routines live in `MinesweeperCellEmitter`.
This module supplies the remaining formula-level orchestration:

* constructing all-`none` micro-column rows and zeroed incidence bit vectors;
* verifying that the clause-parser and kind-builder agree with
  `formulaScanKinds`;
* iterating the `671` fine rows of one macro row;
* looping over the clauses of the input formula and inserting macro-gap rows.

The exported `concreteCellEmitterCertificate` packages the resulting routine,
its exact run theorem, and its polynomial step bound for the final assembly.
-/

namespace MinesweeperReductionMachine

open LeanNPHardness.Routines
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open MinesweeperGrid
open MinesweeperStatement
open LeanNPHardness.MinesweeperRender

/-! ## Local single-stack updates -/

def setW (S : RStacks) (w : WorkName) (xs : List WorkSymbol) : RStacks :=
  Function.update S (.work w) xs

theorem setW_self (S : RStacks) (w : WorkName) (xs : List WorkSymbol) :
    setW S w xs (.work w) = xs := by
  simp [setW]

theorem setW_of_ne {S : RStacks} {w t : WorkName} (h : w ≠ t)
    (xs : List WorkSymbol) :
    setW S w xs (.work t) = S (.work t) := by
  have hne : (.work t : MachineStack) ≠ .work w :=
    work_ne (Ne.symm h)
  exact Function.update_of_ne hne xs S

theorem setW_input (S : RStacks) (w : WorkName) (xs : List WorkSymbol) :
    setW S w xs .input = S .input := by
  simp [setW]

theorem setW_output (S : RStacks) (w : WorkName) (xs : List WorkSymbol) :
    setW S w xs .output = S .output := by
  simp [setW]

theorem setW_apply_of_ne (S : RStacks) (w : WorkName)
    (xs : List WorkSymbol) (q : MachineStack) (hq : q ≠ .work w) :
    setW S w xs q = S q := by
  cases q with
  | input => exact setW_input S w xs
  | output => exact setW_output S w xs
  | work t =>
      exact setW_of_ne (fun h : w = t => hq (congrArg MachineStack.work h.symm)) xs

theorem setW_same (S : RStacks) (w : WorkName) (xs : List WorkSymbol)
    (h : S (.work w) = xs) : setW S w xs = S := by
  funext q
  by_cases hq : q = .work w
  · subst hq
    rw [setW_self, h]
  · rw [setW_apply_of_ne S w xs q hq]

private theorem setW_comm {S : RStacks} {w t : WorkName} (h : w ≠ t)
    (xs ys : List WorkSymbol) :
    setW (setW S w xs) t ys = setW (setW S t ys) w xs := by
  simpa [setW] using Function.update_comm
    (fun e : MachineStack.work w = MachineStack.work t =>
      h (MachineStack.work.inj e)) xs ys S

private theorem setW_idem (S : RStacks) (w : WorkName) (xs ys : List WorkSymbol) :
    setW (setW S w xs) w ys = setW S w ys := by
  funext q
  by_cases hq : q = .work w
  · subst hq
    rw [setW_self, setW_self]
  · have hq1 : q ≠ .work w := hq
    have hq2 : q ≠ .work w := hq
    rw [setW_apply_of_ne (setW S w xs) w ys q hq1]
    rw [setW_apply_of_ne S w xs q hq]
    rw [setW_apply_of_ne S w ys q hq2]

/-! ## Reusable macro-row and bitset builders -/

@[simp] theorem localRowMarkers_length : localRowMarkers.length = blockFineExtent := by
  unfold localRowMarkers
  simp only [List.length_ofFn]

/-- Build an all-`none` macro-kind row of the full scan-grid width. -/
def buildAllNoneKinds : RRoutine :=
  seq (copyWork .blockCols .macroCols .scratch)
    (seq (repeatPush .macroCols .kinds
        [WorkSymbol.kind .none, WorkSymbol.kind .none])
      (pushWork .kinds
        [WorkSymbol.kind .none, WorkSymbol.kind .none, WorkSymbol.kind .none]))

private theorem flatten_replicate_none_pair_formula (width : Nat) :
    (List.replicate width
      ([WorkSymbol.kind .none, WorkSymbol.kind .none] : List WorkSymbol)).flatten =
      List.replicate (2 * width) (WorkSymbol.kind .none) := by
  induction width with
  | zero => rfl
  | succ width ih =>
      rw [List.replicate_succ, List.flatten_cons, ih]
      have hlen : 2 * (width + 1) = 2 + 2 * width := by omega
      rw [hlen, List.replicate_add]
      rfl

theorem buildAllNoneKinds_exits (width : Nat) (S : RStacks)
    (hrows : S (.work .blockCols) = marks width)
    (hkinds : S (.work .kinds) = [])
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = []) :
    buildAllNoneKinds.Exits S (7 * width + 4)
      (Function.update S (.work .kinds)
        (List.replicate (2 * width + 3) (WorkSymbol.kind .none))) := by
  let S1 := Function.update S (.work .macroCols) (marks width)
  have h1 := copyWork_exits .blockCols .macroCols .scratch
    (by decide) (by decide) (by decide) S hscratch
  have h1' : (copyWork .blockCols .macroCols .scratch).Exits S (4 * width + 2) S1 := by
    simpa [S1, hrows, hmacro] using h1
  have h2 := repeatPush_exits .macroCols .kinds (by decide)
    [WorkSymbol.kind .none, WorkSymbol.kind .none] S1 width (by simp [S1, hmacro])
  have hkindsS1 : S1 (.work .kinds) = [] := by
    simpa [S1, Function.update_of_ne] using hkinds
  let S2 := Function.update
    (Function.update S1 (.work .macroCols) [])
    (.work .kinds) (List.replicate (2 * width) (WorkSymbol.kind .none))
  have h2' : (repeatPush .macroCols .kinds
      [WorkSymbol.kind .none, WorkSymbol.kind .none]).Exits S1 (3 * width + 1) S2 := by
    simpa [S2, repeatPushStacks, flatten_replicate_none_pair_formula,
      hkindsS1, hkinds, Function.update_of_ne]
      using h2
  have h3 := pushWork_exits .kinds
    [WorkSymbol.kind .none, WorkSymbol.kind .none, WorkSymbol.kind .none] S2
  let S3 := Function.update S2 (.work .kinds)
    (List.replicate (2 * width + 3) (WorkSymbol.kind .none))
  have h3' : (pushWork .kinds
      [WorkSymbol.kind .none, WorkSymbol.kind .none, WorkSymbol.kind .none]).Exits
      S2 1 S3 := by
    have hrep : [WorkSymbol.kind .none, WorkSymbol.kind .none,
        WorkSymbol.kind .none] ++
        List.replicate (2 * width) (WorkSymbol.kind .none) =
          List.replicate (2 * width + 3) (WorkSymbol.kind .none) := by
      calc
        [WorkSymbol.kind .none, WorkSymbol.kind .none,
            WorkSymbol.kind .none] ++
              List.replicate (2 * width) (WorkSymbol.kind .none)
            = List.replicate 3 (WorkSymbol.kind .none) ++
                List.replicate (2 * width) (WorkSymbol.kind .none) := rfl
        _ = List.replicate (3 + 2 * width) (WorkSymbol.kind .none) :=
              (List.replicate_add 3 (2 * width) (WorkSymbol.kind .none)).symm
        _ = List.replicate (2 * width + 3) (WorkSymbol.kind .none) := by
              congr 1
              omega
    simpa [S3, S2, hrep] using h3
  have hcomb := seq_exits _ _ h1' (seq_exits _ _ h2' h3')
  have hfinal : S3 = Function.update S (.work .kinds)
      (List.replicate (2 * width + 3) (WorkSymbol.kind .none)) := by
    funext q
    cases q with
    | input => simp [S3, S2, S1]
    | output => simp [S3, S2, S1]
    | work w =>
        cases w <;> simp [S3, S2, S1, hmacro, Function.update_of_ne]
  rw [hfinal] at hcomb
  unfold buildAllNoneKinds
  convert hcomb using 1
  omega

/-- Build the all-false incidence vector of width `blockCols`. -/
def buildFalseBits : RRoutine :=
  seq (copyWork .blockCols .macroCols .scratch)
    (repeatPush .macroCols .bits [WorkSymbol.bit false false])

theorem buildFalseBits_exits (width : Nat) (S : RStacks)
    (hcols : S (.work .blockCols) = marks width)
    (hbits : S (.work .bits) = [])
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = []) :
    buildFalseBits.Exits S (7 * width + 3)
      (Function.update S (.work .bits) (falseBits width)) := by
  let S1 := Function.update S (.work .macroCols) (marks width)
  have h1 := copyWork_exits .blockCols .macroCols .scratch
    (by decide) (by decide) (by decide) S hscratch
  have h1' : (copyWork .blockCols .macroCols .scratch).Exits S (4 * width + 2) S1 := by
    simpa [S1, hcols, hmacro] using h1
  have h2 := repeatPush_exits .macroCols .bits (by decide)
    [WorkSymbol.bit false false] S1 width (by simp [S1, hmacro])
  have hbitsS1 : S1 (.work .bits) = [] := by
    simpa [S1, Function.update_of_ne] using hbits
  let S2 := Function.update
    (Function.update S1 (.work .macroCols) [])
    (.work .bits) (List.replicate width (WorkSymbol.bit false false))
  have h2' : (repeatPush .macroCols .bits [WorkSymbol.bit false false]).Exits
      S1 (3 * width + 1) S2 := by
    simpa [S2, repeatPushStacks, hbitsS1, hbits, Function.update_of_ne]
      using h2
  have hcomb := seq_exits _ _ h1' h2'
  have hfinal : S2 = Function.update S (.work .bits) (falseBits width) := by
    funext q
    cases q with
    | input => simp [S2, S1]
    | output => simp [S2, S1]
    | work w =>
        cases w <;> simp [S2, S1, falseBits, hmacro, Function.update_of_ne]
  rw [hfinal] at hcomb
  unfold buildFalseBits
  convert hcomb using 1
  omega

/-! ## Clause bits and scan-kind rows -/

theorem allBits_bitsOfClause (width : Nat) (clause : Clause ℕ) :
    AllBits (bitsOfClause width clause) := by
  intro b hb
  unfold bitsOfClause at hb
  rw [List.mem_ofFn] at hb
  obtain ⟨j, rfl⟩ := hb
  exact ⟨_, _, rfl⟩

theorem hasMixedPolarity_eq_true_iff (clause : Clause ℕ) :
    hasMixedPolarity clause = true ↔
      ∃ j, hasPositiveAt clause j = true ∧ hasNegativeAt clause j = true := by
  constructor
  · intro h
    unfold hasMixedPolarity at h
    rw [List.any_eq_true] at h
    obtain ⟨literal, hmem, hlit⟩ := h
    cases literal with
    | positive v =>
        refine ⟨v, ?_, hlit⟩
        exact (List.any_eq_true.mpr
          ⟨.positive v, hmem, by simp [literalVar, Literal.var]⟩)
    | negative v =>
        refine ⟨v, hlit, ?_⟩
        exact (List.any_eq_true.mpr
          ⟨.negative v, hmem, by simp [literalVar, Literal.var]⟩)
  · rintro ⟨j, hp, hn⟩
    unfold hasMixedPolarity
    rw [List.any_eq_true]
    obtain ⟨litP, hmemP, hlitP⟩ := List.any_eq_true.mp hp
    cases litP with
    | positive v =>
        simp only [literalVar, Literal.var, Bool.and_eq_true,
          decide_eq_true_eq] at hlitP
        rw [hlitP.1] at hmemP
        exact ⟨.positive j, hmemP, hn⟩
    | negative v => simp at hlitP

theorem flatMap_bitMixedMarker_bitsOfClause_ne_nil_iff_fin
    (width : Nat) (clause : Clause ℕ) :
    (bitsOfClause width clause).flatMap bitMixedMarker ≠ [] ↔
      ∃ j : Fin width,
        hasPositiveAt clause j.val = true ∧ hasNegativeAt clause j.val = true := by
  constructor
  · intro hne
    by_contra hnone
    push_neg at hnone
    apply hne
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨b, hb, hx'⟩ := hx
    unfold bitsOfClause at hb
    rw [List.mem_ofFn] at hb
    obtain ⟨j, rfl⟩ := hb
    cases hp : hasPositiveAt clause j <;> cases hn : hasNegativeAt clause j <;>
      simp [bitMixedMarker, hp, hn] at hx'
    exact hnone j hp hn
  · rintro ⟨j, hp, hn⟩
    apply List.ne_nil_of_mem (a := WorkSymbol.flag)
    rw [List.mem_flatMap]
    refine ⟨WorkSymbol.bit (hasPositiveAt clause j.val)
      (hasNegativeAt clause j.val), ?_, ?_⟩
    · unfold bitsOfClause
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    · simp [bitMixedMarker, hp, hn]

theorem flatMap_bitMixedMarker_bitsOfClause_ne_nil_iff
    (width : Nat) (clause : Clause ℕ)
    (hbounds : ∀ literal ∈ clause, literalVar literal < width) :
    (bitsOfClause width clause).flatMap bitMixedMarker ≠ [] ↔
      hasMixedPolarity clause = true := by
  rw [flatMap_bitMixedMarker_bitsOfClause_ne_nil_iff_fin,
    hasMixedPolarity_eq_true_iff]
  constructor
  · rintro ⟨j, hp, hn⟩
    exact ⟨j.val, hp, hn⟩
  · rintro ⟨j, hp, hn⟩
    have hj : j < width := by
      obtain ⟨lit, hmem, hlit⟩ := List.any_eq_true.mp hp
      cases lit with
      | positive v =>
          simp only [literalVar, Literal.var, Bool.and_eq_true,
            decide_eq_true_eq] at hlit
          rw [hlit.1] at hmem
          exact hbounds (.positive j) hmem
      | negative v => simp at hlit
    exact ⟨⟨j, hj⟩, hp, hn⟩

theorem kindOfBit_bitsOfClause (width : Nat) (clause : Clause ℕ) (j : Fin width) :
    kindOfBit (WorkSymbol.bit
      (hasPositiveAt clause j.val) (hasNegativeAt clause j.val)) =
        scanKindAt clause j.val := by
  unfold kindOfBit scanKindAt
  cases hp : hasPositiveAt clause j.val <;>
    cases hn : hasNegativeAt clause j.val <;> simp

theorem bitsOfClause_flatMap_bitKindPair_eq :
    ∀ (width : Nat) (clause : Clause ℕ),
      (bitsOfClause width clause).flatMap bitKindPair =
        (List.ofFn fun j : Fin width =>
          [WorkSymbol.kind .none,
            WorkSymbol.kind (scanKindAt clause j.val)]).flatten := by
  intro width clause
  unfold bitsOfClause
  rw [List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hp : hasPositiveAt clause i <;> by_cases hn : hasNegativeAt clause i <;>
      simp [bitKindPair, kindOfBit, scanKindAt, hp, hn]


/-! ## Scan-kind row of an even clause row -/

/-- The kind row of an even macro row, in the exact order consumed by the row
emitter. -/
def clauseKindsWork (formula : Formula ℕ) (i : Fin formula.length) :
    List WorkSymbol :=
  if hasMixedPolarity (formula.getD i.val []) = true then
    [WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none] ++
      List.replicate (2 * (formulaUnarySize formula + 1)) (WorkSymbol.kind .none)
  else
    [WorkSymbol.kind .anchorFalse] ++
      (bitsOfClause (formulaUnarySize formula + 1)
        (formula.getD i.val [])).flatMap bitKindPair ++
      [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]

def scanKindOfWork : WorkSymbol → ScanKind
  | .kind k => k
  | _ => .none

def clauseScanKinds (formula : Formula ℕ) (i : Fin formula.length) :
    List ScanKind :=
  (clauseKindsWork formula i).map scanKindOfWork

theorem clauseScanKinds_length (formula : Formula ℕ) (i : Fin formula.length) :
    (clauseScanKinds formula i).length = scanMacroCols formula := by
  have hrow : scanMacroCols formula = 2 * (formulaUnarySize formula + 1) + 3 := by
    unfold scanMacroCols
    ring
  unfold clauseScanKinds clauseKindsWork
  rw [List.length_map]
  split_ifs with hm
  · rw [hrow]
    simp
  · rw [hrow]
    have hb := bitsOfClause_length (formulaUnarySize formula + 1)
      (formula.getD i.val [])
    have hall := allBits_bitsOfClause (formulaUnarySize formula + 1)
      (formula.getD i.val [])
    have hlen := flatMap_bitKindPair_length
      (bitsOfClause (formulaUnarySize formula + 1) (formula.getD i.val [])) hall
    simp only [List.length_append, List.length_cons, List.length_singleton]
    rw [hlen, hb]
    simp only [List.length_nil]
    omega

theorem clauseScanKinds_eq_mixed
    (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = true) :
    clauseScanKinds formula i =
      ([.anchorFalse, .none, .none] : List ScanKind) ++
        List.replicate (2 * (formulaUnarySize formula + 1)) .none := by
  unfold clauseScanKinds clauseKindsWork
  rw [if_pos hm]
  simp [scanKindOfWork]

theorem clauseScanKinds_eq_nonmixed
    (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = false) :
    clauseScanKinds formula i =
      ([.anchorFalse] : List ScanKind) ++
        (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
          [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).flatten ++
        ([.none, .anchorTrue] : List ScanKind) := by
  unfold clauseScanKinds clauseKindsWork
  have hm' : ¬ hasMixedPolarity (formula.getD i.val []) = true := by
    rw [hm]
    decide
  rw [if_neg hm']
  rw [bitsOfClause_flatMap_bitKindPair_eq]
  have hmap : List.map scanKindOfWork
      ((List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
        [WorkSymbol.kind .none,
          WorkSymbol.kind (scanKindAt (formula.getD i.val []) j.val)]).flatten) =
      (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
        [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).flatten := by
    rw [List.map_flatten, List.map_ofFn]
    rfl
  simp only [List.map_append, List.map_cons, List.map_nil, scanKindOfWork]
  rw [hmap]

theorem bitsOfClause_map_bitKindPair_eq
    (formula : Formula ℕ) (i : Fin formula.length) :
    (bitsOfClause (formulaUnarySize formula + 1)
      (formula.getD i.val [])).map (fun b => List.map scanKindOfWork (bitKindPair b)) =
      List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
        [ScanKind.none, scanKindAt (formula.getD i.val []) j.val] := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    -- inspect the bit at index k
    unfold bitsOfClause
    rw [List.getElem_ofFn]
    simp only [List.getElem_map]
    have hget : formula.getD i.val [] = formula[i.val] :=
      List.getD_eq_getElem formula [] i.isLt
    cases hp : hasPositiveAt formula[i.val] k <;>
      cases hn : hasNegativeAt formula[i.val] k <;>
      simp [bitKindPair, scanKindOfWork, kindOfBit, scanKindAt, hget, hp, hn]

theorem clauseScanKinds_flatMap_pair_eq
    (formula : Formula ℕ) (i : Fin formula.length) :
    ((bitsOfClause (formulaUnarySize formula + 1)
        (formula.getD i.val [])).flatMap bitKindPair).map scanKindOfWork =
      (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
        [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).flatten := by
  rw [List.map_flatMap]
  exact congrArg List.flatten (bitsOfClause_map_bitKindPair_eq formula i)

theorem get_formulaScanKinds_even_zero (formula : Formula ℕ) (i : Fin formula.length) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ ⟨0, by
      unfold scanMacroCols; omega⟩ = .anchorFalse := by
  simp [formulaScanKinds, scanMacroRows, scanMacroCols]

theorem get_formulaScanKinds_even_last (formula : Formula ℕ) (i : Fin formula.length) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ ⟨scanMacroCols formula - 1, by
      unfold scanMacroCols; omega⟩ =
        if hasMixedPolarity (formula.getD i.val []) = true then .none else .anchorTrue := by
  have hlast : scanMacroCols formula - 1 ≠ 0 := by
    unfold scanMacroCols
    omega
  simp [formulaScanKinds, scanMacroRows, scanMacroCols, hlast]

theorem get_formulaScanKinds_even_odd_col (formula : Formula ℕ) (i : Fin formula.length)
    (j : Fin (scanMacroCols formula))
    (hj : j.val % 2 ≠ 0) (hj0 : j.val ≠ 0) (hjlast : j.val ≠ scanMacroCols formula - 1) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ j = .none := by
  simp [formulaScanKinds, scanMacroRows, hj, hj0, hjlast]

theorem get_formulaScanKinds_even_scan (formula : Formula ℕ) (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩
        ⟨2 * (j.val + 1), by unfold scanMacroCols; omega⟩ =
      if hasMixedPolarity (formula.getD i.val []) = true then .none
      else scanKindAt (formula.getD i.val []) j.val := by
  have hlast : 2 * (j.val + 1) ≠ scanMacroCols formula - 1 := by
    unfold scanMacroCols
    omega
  have hzero : 2 * (j.val + 1) ≠ 0 := by omega
  have hdiv1 : (2 * i.val) / 2 = i.val := by omega
  have hdiv2 : 2 * (j.val + 1) / 2 - 1 = j.val := by omega
  have hi2 : (2 * i.val) % 2 = 0 := by omega
  unfold formulaScanKinds
  dsimp only
  rw [if_pos hi2]
  rw [hdiv1]
  rw [if_neg hzero]
  rw [if_neg hlast]
  rw [if_pos (by omega : 2 * (j.val + 1) % 2 = 0)]
  rw [hdiv2]
theorem get_formulaScanKinds_odd_row (formula : Formula ℕ) (r : Fin (scanMacroRows formula))
    (hr : r.val % 2 ≠ 0) (j : Fin (scanMacroCols formula)) :
    formulaScanKinds formula r j = .none := by
  simp [formulaScanKinds, hr]

theorem get_formulaScanKinds_even_spacer (formula : Formula ℕ) (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩
      ⟨2 * (j.val + 1) + 1, by unfold scanMacroCols; omega⟩ = .none := by
  have hodd : (2 * (j.val + 1) + 1) % 2 ≠ 0 := by omega
  have hzero : 2 * (j.val + 1) + 1 ≠ 0 := by omega
  have hlast : 2 * (j.val + 1) + 1 ≠ scanMacroCols formula - 1 := by
    unfold scanMacroCols
    omega
  exact get_formulaScanKinds_even_odd_col formula i
    ⟨2 * (j.val + 1) + 1, by unfold scanMacroCols; omega⟩ hodd hzero hlast

theorem allBits_falseBits (width : Nat) : AllBits (falseBits width) := by
  intro b hb
  unfold falseBits at hb
  rw [List.mem_ofFn] at hb
  obtain ⟨j, rfl⟩ := hb
  exact ⟨false, false, rfl⟩

theorem encode_cons_map_symToWork (clause : Clause ℕ) (rest : Formula ℕ) :
    ((encodeClause clause).map symToWork) ++
        (encode rest).map symToWork =
      (encode (clause :: rest)).map symToWork := by
  rw [encode_cons, List.map_append]

def allNoneScanKinds (formula : Formula ℕ) : List ScanKind :=
  List.ofFn fun _ : Fin (scanMacroCols formula) => .none

theorem allNoneScanKinds_ne_nil (formula : Formula ℕ) :
    allNoneScanKinds formula ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [allNoneScanKinds] at hlen

theorem allNoneScanKinds_map_kind (formula : Formula ℕ) :
    (allNoneScanKinds formula).map WorkSymbol.kind =
      List.replicate (scanMacroCols formula) (WorkSymbol.kind .none) := by
  apply List.ext_getElem
  · unfold allNoneScanKinds
    simp only [List.length_map, List.length_ofFn, scanMacroCols, List.length_replicate]
  · intro i hi hj
    rw [List.getElem_map]
    have hi' : i < (List.ofFn fun _ : Fin (scanMacroCols formula) => ScanKind.none).length := by
      simpa [allNoneScanKinds] using hi
    change WorkSymbol.kind (List.ofFn (fun _ : Fin (scanMacroCols formula) => ScanKind.none))[i] =
      (List.replicate (scanMacroCols formula) (WorkSymbol.kind .none))[i]
    rw [List.getElem_ofFn]
    rw [List.getElem_replicate]

theorem clauseScanKinds_ne_nil (formula : Formula ℕ) (i : Fin formula.length) :
    clauseScanKinds formula i ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [clauseScanKinds_length] at hlen
  unfold scanMacroCols at hlen
  simp at hlen

theorem clauseScanKinds_map_kind (formula : Formula ℕ) (i : Fin formula.length) :
    (clauseScanKinds formula i).map WorkSymbol.kind = clauseKindsWork formula i := by
  unfold clauseScanKinds clauseKindsWork
  split_ifs with h
  · simp [scanKindOfWork]
  · simp only [List.map_append, List.map_cons, List.map_nil, scanKindOfWork,
      WorkSymbol.kind.injEq]
    simp only [List.map_flatMap, List.map_append, scanKindOfWork]
    unfold bitsOfClause
    rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]
    simp only [List.map_map, Function.comp_def]
    congr 1

/-! ## Preparing one clause's macro-kind row -/

def prepareClauseKinds : RRoutine :=
  seq buildFalseBits
    (seq parseClause
      (seq (popOne (.work .formula)) prepareEvenKinds))

set_option maxHeartbeats 1000000 in
theorem prepareClauseKinds_exits (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks)
    (hformula : S (.work .formula) =
      (encode (formula.drop i.val)).map symToWork)
    (hbits : S (.work .bits) = [])
    (hbitsRev : S (.work .bitsRev) = [])
    (hkinds : S (.work .kinds) = [])
    (hmixed : S (.work .mixedFlag) = [])
    (hbitTemp : S (.work .bitTemp) = [])
    (hblock : S (.work .blockCols) = marks (formulaUnarySize formula + 1))
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = []) :
    prepareClauseKinds.Exits S
      (let width := formulaUnarySize formula + 1
       let clause := formula[i.val]
       let bs := bitsOfClause width clause
       if hasMixedPolarity clause = true then
         24 * width + parseClauseCost clause + 18 +
           2 * (bs.flatMap bitMixedMarker).length
       else
         13 * width + parseClauseCost clause + 9)
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update S (.work .formula)
                      ((encode (formula.drop (i.val + 1))).map symToWork))
                    (.work .bits) [])
                  (.work .bitsRev) [])
                (.work .mixedFlag) [])
              (.work .bitTemp) [])
            (.work .kinds)
            (clauseKindsWork formula i))
          (.work .macroCols) [])
        (.work .scratch) []) := by
  let width := formulaUnarySize formula + 1
  let clause := formula[i.val]
  let rest := (encode (formula.drop (i.val + 1))).map symToWork
  have hget : formula.getD i.val [] = clause := by
    dsimp [clause]
    exact List.getD_eq_getElem formula [] i.isLt
  have hclmem : clause ∈ formula := List.getElem_mem i.isLt
  have hbounds : ∀ literal ∈ clause, literalVar literal < width := by
    intro literal hlit
    dsimp [width]
    have := literalVar_lt_unarySize (formula := formula) (clause := clause)
      hclmem hlit
    omega
  have hclen : (bitsOfClause width clause).length = width :=
    bitsOfClause_length width clause
  have hall : AllBits (bitsOfClause width clause) :=
    allBits_bitsOfClause width clause

  have hblock' : S (.work .blockCols) = marks width := by
    simpa [width] using hblock
  have hfalse := buildFalseBits_exits width S
    hblock'
    (by simpa using hbits)
    (by simpa using hmacro)
    (by simpa using hscratch)
  let S1 := Function.update S (.work .bits) (falseBits width)
  have hfalse' : buildFalseBits.Exits S (7 * width + 3) S1 := by
    simpa [S1] using hfalse

  have hparse := parseClause_exits clause (falseBits width) rest S1
    (by
      intro literal hlit
      simpa [falseBits_length] using hbounds literal hlit)
    (by
      intro b hb
      exact allBits_falseBits width b hb)
    (by simp [S1])
    (by
      change Function.update S (.work .bits) (falseBits width) (.work .formula) = _
      rw [Function.update_of_ne (work_ne (by decide :
        (.formula : WorkName) ≠ .bits))]
      rw [hformula]
      have hdrop : formula.drop i.val =
          formula[i.val] :: formula.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons (l := formula) i.isLt
      rw [hdrop]
      rw [encode_cons]
      rw [List.map_append])
    (by
      change Function.update S (.work .bits) (falseBits width) (.work .bitTemp) = []
      rw [Function.update_of_ne (work_ne (by decide :
        (.bitTemp : WorkName) ≠ .bits))]
      exact hbitTemp)
  let S2 := Function.update
    (Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits)
      (parseBitsPrefix clause (falseBits width) clause.length))
    (.work .bitTemp) []
  have hbitsEq : parseBitsPrefix clause (falseBits width) clause.length =
      bitsOfClause width clause :=
    parseClause_bits_eq clause width hbounds
  have hparse' : parseClause.Exits S1 (parseClauseCost clause) S2 := by
    simpa [S2, hbitsEq, List.append_nil] using hparse

  have hpop := popOne_exits (Γ := MachineAlphabet) (.work .formula) S2
  let S3 := Function.update S2 (.work .formula) (S2 (.work .formula)).tail
  have hpop' : (popOne (.work .formula)).Exits S2 1 S3 := hpop
  have hS2formula : S2 (.work .formula) = .sym .endClause :: rest := by
    let b := parseBitsPrefix clause (falseBits width) clause.length
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits) b (.work .formula) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .bits))]
    rw [Function.update_self]
    rfl
  have hS3formula : S3 (.work .formula) = rest := by
    change (S2 (.work .formula)).tail = rest
    rw [hS2formula]
    rfl

  have hbitsS3 : S3 (.work .bits) = bitsOfClause width clause := by
    let b : List WorkSymbol := parseBitsPrefix clause (falseBits width) clause.length
    change S2 (.work .bits) = _
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits) b (.work .bits) = _
    rw [Function.update_self]
    exact hbitsEq
  have hbitsRevS3 : S3 (.work .bitsRev) = [] := by
    let b : List WorkSymbol := parseBitsPrefix clause (falseBits width) clause.length
    change S2 (.work .bitsRev) = []
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits) b (.work .bitsRev) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bitsRev : WorkName) ≠ .bits))]
    change Function.update S1 (.work .formula) _ (.work .bitsRev) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bitsRev : WorkName) ≠ .formula))]
    change S1 (.work .bitsRev) = []
    change Function.update S (.work .bits) _ (.work .bitsRev) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bitsRev : WorkName) ≠ .bits))]
    exact hbitsRev
  have hkindsS3 : S3 (.work .kinds) = [] := by
    let b : List WorkSymbol := parseBitsPrefix clause (falseBits width) clause.length
    change S2 (.work .kinds) = []
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits) b (.work .kinds) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.kinds : WorkName) ≠ .bits))]
    change Function.update S1 (.work .formula) _ (.work .kinds) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.kinds : WorkName) ≠ .formula))]
    change S1 (.work .kinds) = []
    change Function.update S (.work .bits) _ (.work .kinds) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.kinds : WorkName) ≠ .bits))]
    exact hkinds
  have hmixedS3 : S3 (.work .mixedFlag) = [] := by
    let b : List WorkSymbol := parseBitsPrefix clause (falseBits width) clause.length
    change S2 (.work .mixedFlag) = []
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits) b (.work .mixedFlag) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.mixedFlag : WorkName) ≠ .bits))]
    change Function.update S1 (.work .formula) _ (.work .mixedFlag) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.mixedFlag : WorkName) ≠ .formula))]
    change S1 (.work .mixedFlag) = []
    change Function.update S (.work .bits) _ (.work .mixedFlag) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.mixedFlag : WorkName) ≠ .bits))]
    exact hmixed
  have hbitTempS3 : S3 (.work .bitTemp) = [] := by
    change S2 (.work .bitTemp) = []
    change Function.update
      (Function.update
        (Function.update S1 (.work .formula)
          ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
        (.work .bits)
          (parseBitsPrefix clause (falseBits width) clause.length))
      (.work .bitTemp) [] (.work .bitTemp) = []
    rw [Function.update_self]
  have hblockS3 : S3 (.work .blockCols) = marks width := by
    change S2 (.work .blockCols) = _
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits)
        (parseBitsPrefix clause (falseBits width) clause.length)
      (.work .blockCols) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.blockCols : WorkName) ≠ .bits))]
    change Function.update S (.work .bits)
      (falseBits width) (.work .blockCols) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.blockCols : WorkName) ≠ .bits))]
    exact hblock
  have hmacS3 : S3 (.work .macroCols) = [] := by
    change S2 (.work .macroCols) = []
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits)
        (parseBitsPrefix clause (falseBits width) clause.length)
      (.work .macroCols) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.macroCols : WorkName) ≠ .bits))]
    change Function.update S (.work .bits)
      (falseBits width) (.work .macroCols) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.macroCols : WorkName) ≠ .bits))]
    exact hmacro
  have hscratchS3 : S3 (.work .scratch) = [] := by
    change S2 (.work .scratch) = []
    change Function.update
      (Function.update S1 (.work .formula)
        ((encodeClause ([] : Clause ℕ)).map symToWork ++ rest))
      (.work .bits)
        (parseBitsPrefix clause (falseBits width) clause.length)
      (.work .scratch) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.scratch : WorkName) ≠ .bits))]
    change Function.update S (.work .bits)
      (falseBits width) (.work .scratch) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.scratch : WorkName) ≠ .bits))]
    exact hscratch

  let S4 := Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update S3 (.work .bits) [])
            (.work .bitsRev) [])
          (.work .mixedFlag) [])
        (.work .bitTemp) [])
      (.work .kinds) (clauseKindsWork formula i))
    (.work .macroCols) []
  have hprep' : prepareEvenKinds.Exits S3
      (if hasMixedPolarity clause = true then
        17 * width + 2 * ((bitsOfClause width clause).flatMap bitMixedMarker).length + 14
       else 6 * width + 5) S4 := by
    by_cases hm : hasMixedPolarity clause = true
    · have hsome : (bitsOfClause width clause).flatMap bitMixedMarker ≠ [] :=
        (flatMap_bitMixedMarker_bitsOfClause_ne_nil_iff width clause hbounds).mpr hm
      have h := prepareEvenKinds_mixed_exits width (bitsOfClause width clause) S3
        hclen hall (by simpa [width] using hbitsS3) hbitsRevS3 hkindsS3
        hmixedS3 hbitTempS3 hblockS3 hmacS3 hscratchS3 hsome
      simp only [hm, ↓reduceIte]
      have hk : clauseKindsWork formula i =
          [WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none,
              WorkSymbol.kind .none] ++
            List.replicate (2 * width) (WorkSymbol.kind .none) := by
        unfold clauseKindsWork
        simp only [hget, hm, ↓reduceIte, width]
      simpa [S4, width, clause, hget, hk] using h
    · have hmfalse : hasMixedPolarity clause = false := by
        cases hval : hasMixedPolarity clause <;> simp_all
      have hnone : (bitsOfClause width clause).flatMap bitMixedMarker = [] := by
        by_contra hne
        exact hm ((flatMap_bitMixedMarker_bitsOfClause_ne_nil_iff width clause hbounds).mp hne)
      have h := prepareEvenKinds_nonmixed_exits width (bitsOfClause width clause) S3
        hclen hall (by simpa [width] using hbitsS3) hbitsRevS3 hkindsS3
        hmixedS3 hbitTempS3 hblockS3 hmacS3 hscratchS3 hnone
      simp only [hm, ↓reduceIte]
      have hk : clauseKindsWork formula i =
          [WorkSymbol.kind .anchorFalse] ++
            (bitsOfClause width clause).flatMap bitKindPair ++
            [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue] := by
        unfold clauseKindsWork
        simp only [hget, hm, Bool.false_eq_true, ↓reduceIte, width]
      simpa [S4, width, clause, hget, hk] using h

  have hcomb := seq_exits buildFalseBits
    (seq parseClause (seq (popOne (.work .formula)) prepareEvenKinds))
    hfalse'
    (seq_exits parseClause (seq (popOne (.work .formula)) prepareEvenKinds)
      hparse'
      (seq_exits (popOne (.work .formula)) prepareEvenKinds hpop' hprep'))
  have hfinal : S4 = Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update S (.work .formula) rest)
                    (.work .bits) [])
                  (.work .bitsRev) [])
                (.work .mixedFlag) [])
              (.work .bitTemp) [])
            (.work .kinds)
            (clauseKindsWork formula i))
          (.work .macroCols) [])
        (.work .scratch) [] := by
    funext q
    cases q with
    | input =>
        change S .input = S .input
        rfl
    | output =>
        change S .output = S .output
        rfl
    | work w =>
        cases w <;>
          simp [S4, S3, S2, S1, Function.update, hS3formula, encodeClause,
            symToWork, hbitsRevS3, hmixedS3, hbitTempS3, hkindsS3,
            hscratchS3, hmixed, hscratch, hmacro]
  rw [hfinal] at hcomb
  unfold prepareClauseKinds
  have hsteps' :
      7 * width + 3 + (parseClauseCost clause + (1 +
        (if hasMixedPolarity formula[i.val] = true then
          17 * width +
            2 * (List.map (fun a => (bitMixedMarker a).length)
              (bitsOfClause width clause)).sum + 14
         else 6 * width + 5))) =
      (if hasMixedPolarity formula[i.val] = true then
        24 * width + parseClauseCost clause + 18 +
          2 * (List.map (fun a => (bitMixedMarker a).length)
            (bitsOfClause width clause)).sum
       else 13 * width + parseClauseCost clause + 9) := by
    cases hval : hasMixedPolarity formula[i.val] <;> simp [hval] <;> omega
  have hflat : (List.flatMap bitMixedMarker (bitsOfClause width clause)).length =
      (List.map (fun a => (bitMixedMarker a).length)
        (bitsOfClause width clause)).sum :=
    List.length_flatMap
  have hgoal :
    (seq buildFalseBits
      (seq parseClause (seq (popOne (.work .formula)) prepareEvenKinds))).Exits S
      (if hasMixedPolarity formula[i.val] = true then
        24 * width + parseClauseCost clause + 18 +
          2 * (List.map (fun a => (bitMixedMarker a).length)
            (bitsOfClause width clause)).sum
       else 13 * width + parseClauseCost clause + 9)
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update S (.work .formula) rest)
                    (.work .bits) [])
                  (.work .bitsRev) [])
                (.work .mixedFlag) [])
              (.work .bitTemp) [])
            (.work .kinds)
            (clauseKindsWork formula i))
          (.work .macroCols) [])
        (.work .scratch) []) := by
    rw [← hsteps']
    simpa only [hflat, hget, width, clause] using hcomb
  simpa [prepareClauseKinds, width, clause, rest, hget] using hgoal




/-! ## Emitting all fine rows of one macro row -/

/-- Emit one fine row chosen by the next `localRow` marker. -/
def emitLocalRowHandler (family : ScanBlockFamily) : WorkSymbol → RRoutine
  | .localRow rr => emitFineRow family rr
  | _ => skip

def emitFineRows (family : ScanBlockFamily) : RRoutine :=
  loop (.work .localRows)
    (dispatch (.work .localRows) (emitLocalRowHandler family))

private theorem emitLocalRowHandler_exits (family : ScanBlockFamily)
    (rr : Fin blockFineExtent) (ks : List ScanKind) (S : RStacks)
    (hne : ks ≠ [])
    (hkinds : S (.work .kinds) = ks.map WorkSymbol.kind)
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = []) :
    (emitLocalRowHandler family (.localRow rr)).Exits S (7 * ks.length + 4)
      (Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowTokens family ks rr)).reverse ++ S (.work .rev))) := by
  simpa [emitLocalRowHandler] using
    emitFineRow_exits family rr ks S hne hkinds hrowCopy hscratch

private def fineRowsState (family : ScanBlockFamily) (S : RStacks)
    (ks : List ScanKind) (i : Nat) : RStacks
  | .input => S .input
  | .output => S .output
  | .work .localRows => localRowMarkers.drop i
  | .work .rev =>
      (workTokens
        ((List.ofFn fun r : Fin blockFineExtent =>
          fineRowTokens family ks r).take i).flatten).reverse ++ S (.work .rev)
  | .work w => S (.work w)

private theorem update3_apply_rev (S : RStacks)
    (x y z : List WorkSymbol) :
    Function.update
        (Function.update
          (Function.update S (.work .localRows) x)
          (.work .rowCopy) y)
        (.work .rev) z (.work .rev) = z := by
  rw [Function.update_self]

private theorem update3_apply_row (S : RStacks)
    (x y z : List WorkSymbol) :
    Function.update
        (Function.update
          (Function.update S (.work .localRows) x)
          (.work .rowCopy) y)
        (.work .rev) z (.work .rowCopy) = y := by
  rw [Function.update_of_ne (work_ne (by decide :
    (.rowCopy : WorkName) ≠ .rev))]
  rw [Function.update_self]

private theorem update3_apply_local (S : RStacks)
    (x y z : List WorkSymbol) :
    Function.update
        (Function.update
          (Function.update S (.work .localRows) x)
          (.work .rowCopy) y)
        (.work .rev) z (.work .localRows) = x := by
  rw [Function.update_of_ne (work_ne (by decide :
    (.localRows : WorkName) ≠ .rev))]
  rw [Function.update_of_ne (work_ne (by decide :
    (.localRows : WorkName) ≠ .rowCopy))]
  rw [Function.update_self]

private theorem fineRowsState_other (family : ScanBlockFamily) (S : RStacks)
    (ks : List ScanKind) (i : Nat) (q : MachineStack)
    (hrev : q ≠ .work .rev) (hloc : q ≠ .work .localRows) :
    fineRowsState family S ks (i + 1) q = fineRowsState family S ks i q := by
  cases q with
  | input => rfl
  | output => rfl
  | work w =>
      cases w with
      | rev => exact False.elim (hrev rfl)
      | localRows => exact False.elim (hloc rfl)
      | _ => rfl

private theorem fineRowsState_succ (family : ScanBlockFamily)
    (S : RStacks) (ks : List ScanKind) (i : Nat) (hi : i < blockFineExtent)
    (hrowCopy : S (.work .rowCopy) = []) :
    fineRowsState family S ks (i + 1) =
      Function.update
        (Function.update
          (Function.update (fineRowsState family S ks i) (.work .localRows)
            (localRowMarkers.drop (i + 1)))
          (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowTokens family ks ⟨i, hi⟩)).reverse ++
          fineRowsState family S ks i (.work .rev)) := by
  funext q
  by_cases hrev : q = .work .rev
  · subst q
    rw [update3_apply_rev]
    change
      (workTokens
        ((List.ofFn fun r : Fin blockFineExtent =>
          fineRowTokens family ks r).take (i + 1)).flatten).reverse ++
          S (.work .rev) =
      (workTokens (fineRowTokens family ks ⟨i, hi⟩)).reverse ++
        ((workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).take i).flatten).reverse ++
          S (.work .rev))
    have htake : (List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).take (i + 1) =
        (List.ofFn fun r : Fin blockFineExtent =>
          fineRowTokens family ks r).take i ++ [fineRowTokens family ks ⟨i, hi⟩] := by
      rw [List.take_add_one]
      have hlen : i < ((List.ofFn fun r : Fin blockFineExtent =>
          fineRowTokens family ks r)).length := by
        rw [List.length_ofFn]
        exact hi
      rw [List.getElem?_eq_getElem hlen]
      rw [List.getElem_ofFn]
      simp only [Option.toList_some]
    rw [htake, List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
      workTokens, List.map_append, List.reverse_append, List.append_assoc]
  by_cases hrow : q = .work .rowCopy
  · subst q
    rw [update3_apply_row]
    change S (.work .rowCopy) = []
    exact hrowCopy
  by_cases hloc : q = .work .localRows
  · subst q
    rw [update3_apply_local]
    change localRowMarkers.drop (i + 1) = localRowMarkers.drop (i + 1)
    rfl
  have hother := fineRowsState_other family S ks i q hrev hloc
  rw [hother]
  rw [Function.update_of_ne hrev]
  rw [Function.update_of_ne hrow]
  rw [Function.update_of_ne hloc]

private theorem fineRowsState_zero (family : ScanBlockFamily) (S : RStacks)
    (ks : List ScanKind) (hrows : S (.work .localRows) = localRowMarkers) :
    fineRowsState family S ks 0 = S := by
  funext q
  cases q with
  | input => rfl
  | output => rfl
  | work w =>
      cases w with
      | rev =>
          change ([] : List WorkSymbol) ++ S (.work .rev) = S (.work .rev)
          rfl
      | localRows =>
          simp [fineRowsState, hrows]
      | _ => rfl

private theorem fineRowsRev_succ
    (family : ScanBlockFamily) (S : RStacks) (ks : List ScanKind) (i : Nat)
    (hi : i < blockFineExtent) :
    fineRowsState family S ks (i + 1) (.work .rev) =
      (workTokens (fineRowTokens family ks ⟨i, hi⟩)).reverse ++
        fineRowsState family S ks i (.work .rev) := by
  change
    (workTokens
      ((List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).take (i + 1)).flatten).reverse ++
        S (.work .rev) =
      (workTokens (fineRowTokens family ks ⟨i, hi⟩)).reverse ++
        ((workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).take i).flatten).reverse ++
          S (.work .rev))
  have htake : (List.ofFn fun r : Fin blockFineExtent =>
      fineRowTokens family ks r).take (i + 1) =
      (List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).take i ++ [fineRowTokens family ks ⟨i, hi⟩] := by
    rw [List.take_add_one]
    have hlen : i < (List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).length := by
      rw [List.length_ofFn]
      exact hi
    rw [List.getElem?_eq_getElem hlen]
    rw [List.getElem_ofFn]
    simp only [Option.toList_some]
  rw [htake, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
    workTokens, List.map_append, List.reverse_append, List.append_assoc]

private theorem fineRowsState_finish (family : ScanBlockFamily) (S : RStacks)
    (ks : List ScanKind) :
    fineRowsState family S ks blockFineExtent =
      Function.update
        (Function.update S (.work .localRows) [])
        (.work .rev)
        ((workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).flatten)).reverse ++ S (.work .rev)) := by
  funext q
  match q with
  | .input => rfl
  | .output => rfl
  | .work .rev =>
      change
        (workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).take blockFineExtent).flatten).reverse ++
          S (.work .rev) =
        (workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).flatten)).reverse ++ S (.work .rev)
      have hlen : ((List.ofFn fun r : Fin blockFineExtent =>
          fineRowTokens family ks r)).length = blockFineExtent := List.length_ofFn
      rw [List.take_of_length_le (by rw [hlen])]
  | .work .localRows =>
      change localRowMarkers.drop blockFineExtent = []
      exact List.drop_eq_nil_of_le (by rw [show localRowMarkers.length = blockFineExtent from localRowMarkers_length])
  | .work w =>
      by_cases hrev : w = .rev
      · subst hrev
        rfl
      by_cases hloc : w = .localRows
      · subst hloc
        simp only [Function.update_of_ne (work_ne (by decide :
          (.localRows : WorkName) ≠ .rev))]
        rw [Function.update_self]
        exact List.drop_eq_nil_of_le (by
          rw [show localRowMarkers.length = blockFineExtent from localRowMarkers_length])
      · rw [Function.update_of_ne (work_ne hrev)]
        rw [Function.update_of_ne (work_ne hloc)]
        cases w with
        | rev => exact False.elim (hrev rfl)
        | localRows => exact False.elim (hloc rfl)
        | rowCounter => rfl
        | counter => rfl
        | counterCopy => rfl
        | scratch => rfl
        | formula => rfl
        | formulaRev => rfl
        | size => rfl
        | clauses => rfl
        | blockRows => rfl
        | blockCols => rfl
        | fineRows => rfl
        | fineCols => rfl
        | kinds => rfl
        | rowCopy => rfl
        | macroCols => rfl
        | macroColsRaw => rfl
        | bits => rfl
        | bitsRev => rfl
        | bitCopy => rfl
        | bitTemp => rfl
        | mixedFlag => rfl

theorem emitFineRows_exits (family : ScanBlockFamily) (ks : List ScanKind)
    (S : RStacks)
    (hne : ks ≠ [])
    (hkinds : S (.work .kinds) = ks.map WorkSymbol.kind)
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = [])
    (hrows : S (.work .localRows) = localRowMarkers) :
    (emitFineRows family).Exits S
      (loopSteps (fun _ => 7 * ks.length + 5) blockFineExtent)
      (Function.update
        (Function.update S (.work .localRows) [])
        (.work .rev)
        ((workTokens
          ((List.ofFn fun r : Fin blockFineExtent =>
            fineRowTokens family ks r).flatten)).reverse ++ S (.work .rev))) := by
  have hbody : ∀ i < blockFineExtent,
      (dispatch (.work .localRows) (emitLocalRowHandler family)).Exits
        (fineRowsState family S ks i) (7 * ks.length + 5)
        (fineRowsState family S ks (i + 1)) := by
    intro i hi
    let rr : Fin blockFineExtent := ⟨i, hi⟩
    have hstate : fineRowsState family S ks i (.work .localRows) =
        WorkSymbol.localRow rr :: localRowMarkers.drop (i + 1) := by
      change localRowMarkers.drop i = _
      rw [localRowMarkers]
      have hlen : i < blockFineExtent := hi
      change (List.ofFn fun r : Fin blockFineExtent => WorkSymbol.localRow r).drop i =
        WorkSymbol.localRow ⟨i, hlen⟩ ::
          (List.ofFn fun r : Fin blockFineExtent => WorkSymbol.localRow r).drop (i + 1)
      have hlistlen : i < (List.ofFn fun r : Fin blockFineExtent =>
          WorkSymbol.localRow r).length := by
        rw [List.length_ofFn]
        exact hi
      rw [List.drop_eq_getElem_cons hlistlen]
      congr 1
      rw [List.getElem_ofFn]
    have hnext := fineRowsState_succ family S ks i hi hrowCopy
    let T := Function.update (fineRowsState family S ks i) (.work .localRows)
      (localRowMarkers.drop (i + 1))
    have hkindsT : T (.work .kinds) = ks.map WorkSymbol.kind := by
      change Function.update (fineRowsState family S ks i) (.work .localRows)
        (localRowMarkers.drop (i + 1)) (.work .kinds) = _
      rw [Function.update_of_ne (work_ne (by decide :
        (.kinds : WorkName) ≠ .localRows))]
      exact hkinds
    have hrowCopyT : T (.work .rowCopy) = [] := by
      change Function.update (fineRowsState family S ks i) (.work .localRows)
        (localRowMarkers.drop (i + 1)) (.work .rowCopy) = _
      rw [Function.update_of_ne (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .localRows))]
      exact hrowCopy
    have hscratchT : T (.work .scratch) = [] := by
      change Function.update (fineRowsState family S ks i) (.work .localRows)
        (localRowMarkers.drop (i + 1)) (.work .scratch) = _
      rw [Function.update_of_ne (work_ne (by decide :
        (.scratch : WorkName) ≠ .localRows))]
      exact hscratch
    have hhandler := emitLocalRowHandler_exits family rr ks T
      hne hkindsT hrowCopyT hscratchT
    have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .localRows)
      (emitLocalRowHandler family) (fineRowsState family S ks i)
      (.localRow rr) (localRowMarkers.drop (i + 1)) hstate hhandler
    have hcost : 7 * ks.length + 4 + 1 = 7 * ks.length + 5 := by omega
    rw [hcost] at hdisp
    have hfinal : Function.update
        (Function.update T (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowTokens family ks rr)).reverse ++ T (.work .rev)) =
        fineRowsState family S ks (i + 1) := by
      funext q
      by_cases hrev : q = .work .rev
      · subst q
        rw [Function.update_self]
        dsimp only [T]
        rw [Function.update_of_ne (work_ne (by decide :
          (.rev : WorkName) ≠ .localRows))]
        exact (fineRowsRev_succ family S ks i hi).symm
      by_cases hrow : q = .work .rowCopy
      · subst q
        rw [Function.update_of_ne (work_ne (by decide :
          (.rowCopy : WorkName) ≠ .rev))]
        rw [Function.update_self]
        rw [hnext]
        rw [Function.update_of_ne (work_ne (by decide :
          (.rowCopy : WorkName) ≠ .rev))]
        rw [Function.update_self]
      by_cases hloc : q = .work .localRows
      · subst q
        rw [Function.update_of_ne (work_ne (by decide :
          (.localRows : WorkName) ≠ .rev))]
        rw [Function.update_of_ne (work_ne (by decide :
          (.localRows : WorkName) ≠ .rowCopy))]
        dsimp only [T]
        rw [Function.update_self]
        rw [hnext]
        rw [Function.update_of_ne (work_ne (by decide :
          (.localRows : WorkName) ≠ .rev))]
        rw [Function.update_of_ne (work_ne (by decide :
          (.localRows : WorkName) ≠ .rowCopy))]
        rw [Function.update_self]
      · have hTrev : T q = fineRowsState family S ks i q := by
          change Function.update (fineRowsState family S ks i) (.work .localRows)
            (localRowMarkers.drop (i + 1)) q = _
          rw [Function.update_of_ne]
          exact hloc
        rw [Function.update_of_ne hrev, Function.update_of_ne hrow, hTrev]
        exact (fineRowsState_other family S ks i q hrev hloc).symm
    rw [hfinal] at hdisp
    exact hdisp
  have hloop := loop_exits (.work .localRows)
    (dispatch (.work .localRows) (emitLocalRowHandler family))
    blockFineExtent (fineRowsState family S ks) (fun _ => 7 * ks.length + 5)
    hbody
    (fun i hi => by
      intro h
      change localRowMarkers.drop i = [] at h
      have hlen := congrArg List.length h
      rw [List.length_drop, show localRowMarkers.length = blockFineExtent from localRowMarkers_length] at hlen
      simp at hlen
      omega)
    (by
      change localRowMarkers.drop blockFineExtent = []
      exact List.drop_eq_nil_of_le (by rw [show localRowMarkers.length = blockFineExtent from localRowMarkers_length]))
  rw [fineRowsState_zero family S ks hrows, fineRowsState_finish family S ks] at hloop
  unfold emitFineRows
  exact hloop

def macroFineRows (family : ScanBlockFamily) (ks : List ScanKind) : List Token :=
  (List.ofFn fun r : Fin blockFineExtent => fineRowTokens family ks r).flatten

def emitMacroRow (family : ScanBlockFamily) : RRoutine :=
  seq (pushWork .localRows localRowMarkers) (emitFineRows family)

theorem emitMacroRow_exits (family : ScanBlockFamily) (ks : List ScanKind)
    (S : RStacks)
    (hne : ks ≠ [])
    (hkinds : S (.work .kinds) = ks.map WorkSymbol.kind)
    (hrows : S (.work .localRows) = [])
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = []) :
    (emitMacroRow family).Exits S
      (loopSteps (fun _ => 7 * ks.length + 5) blockFineExtent + 1)
      (Function.update
        (Function.update S (.work .localRows) [])
        (.work .rev)
        ((workTokens (macroFineRows family ks)).reverse ++ S (.work .rev))) := by
  let S1 := Function.update S (.work .localRows) localRowMarkers
  have hrevS1 : S1 (.work .rev) = S (.work .rev) := by
    change Function.update S (.work .localRows) localRowMarkers (.work .rev) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.rev : WorkName) ≠ .localRows))]
  have hotherS1 : ∀ q : MachineStack, q ≠ .work .localRows → S1 q = S q := by
    intro q hq
    change Function.update S (.work .localRows) localRowMarkers q = S q
    rw [Function.update_of_ne]
    exact hq
  have hpush := pushWork_exits .localRows localRowMarkers S
  have hpush' : (pushWork .localRows localRowMarkers).Exits S 1 S1 := by
    simpa [S1, hrows] using hpush
  have hrowsS1 : S1 (.work .localRows) = localRowMarkers := by simp [S1]
  have hkindsS1 : S1 (.work .kinds) = ks.map WorkSymbol.kind := by
    change Function.update S (.work .localRows) localRowMarkers (.work .kinds) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.kinds : WorkName) ≠ .localRows))]
    exact hkinds
  have hrowCopyS1 : S1 (.work .rowCopy) = [] := by
    change Function.update S (.work .localRows) localRowMarkers (.work .rowCopy) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .localRows))]
    exact hrowCopy
  have hscratchS1 : S1 (.work .scratch) = [] := by
    change Function.update S (.work .localRows) localRowMarkers (.work .scratch) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.scratch : WorkName) ≠ .localRows))]
    exact hscratch
  have hmain := emitFineRows_exits family ks S1 hne
    hkindsS1 hrowCopyS1 hscratchS1 hrowsS1
  have hcomb := seq_exits _ _ hpush' hmain
  have hfinal : Function.update
      (Function.update S1 (.work .localRows) [])
      (.work .rev)
      ((workTokens (macroFineRows family ks)).reverse ++ S1 (.work .rev)) =
      Function.update
        (Function.update S (.work .localRows) [])
        (.work .rev)
        ((workTokens (macroFineRows family ks)).reverse ++ S (.work .rev)) := by
    funext q
    by_cases hrev : q = .work .rev
    · subst q
      rw [Function.update_self]
      rw [Function.update_self]
      rw [hrevS1]
    by_cases hloc : q = .work .localRows
    · subst q
      simp only [Function.update_of_ne (work_ne (by decide :
        (.localRows : WorkName) ≠ .rev)), Function.update_self]
    · rw [Function.update_of_ne hrev]
      rw [Function.update_of_ne hloc]
      rw [Function.update_of_ne hrev]
      rw [Function.update_of_ne hloc]
      rw [hotherS1 q hloc]
  have hfinal' : Function.update
      (Function.update S1 (.work .localRows) [])
      (.work .rev)
      ((workTokens (List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).flatten).reverse ++ S1 (.work .rev)) =
      Function.update
        (Function.update S (.work .localRows) [])
        (.work .rev)
        ((workTokens (macroFineRows family ks)).reverse ++ S (.work .rev)) := by
    rw [show workTokens (List.ofFn fun r : Fin blockFineExtent =>
        fineRowTokens family ks r).flatten =
          workTokens (macroFineRows family ks) by rfl]
    exact hfinal
  rw [hfinal'] at hcomb
  unfold emitMacroRow
  convert hcomb using 1
  · omega

/-! ## One clause panel: even row, gap, odd row, optional trailing gap -/

def emitTrailingGapIfMore (family : ScanBlockFamily) : RRoutine :=
  emptyBranch .blockRows skip (emitGapRow family)

def clausePanel (family : ScanBlockFamily) : RRoutine :=
  seq (popOne (.work .blockRows))
    (seq prepareClauseKinds
      (seq (emitMacroRow family)
        (seq (emitGapRow family)
          (seq (drain (.work .kinds))
            (seq buildAllNoneKinds
              (seq (emitMacroRow family)
                (seq (emitTrailingGapIfMore family)
                  (drain (.work .kinds)))))))))

def formulaCellEmitter (family : ScanBlockFamily) : RRoutine :=
  loop (.work .blockRows) (clausePanel family)

def emittedClausePrefix (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : List Token :=
  macroFineRows family (clauseScanKinds formula i) ++
    gapRowTokens (scanMacroCols formula) ++
      macroFineRows family (allNoneScanKinds formula)

def emittedClausePanel (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : List Token :=
  emittedClausePrefix family formula i ++
    if i.val + 1 < formula.length then
      gapRowTokens (scanMacroCols formula)
    else []

def emittedFormulaChunks (family : ScanBlockFamily) (formula : Formula ℕ) : List Token :=
  (List.ofFn fun i : Fin formula.length =>
    emittedClausePanel family formula i).flatten

def formulaLoopState (family : ScanBlockFamily) (formula : Formula ℕ)
    (k : Nat) (S : RStacks) : RStacks :=
  setW (setW (setW S .formula
    ((encode (formula.drop k)).map symToWork))
    .blockRows (marks (formula.length - k)))
    .rev
    ((workTokens
      ((List.ofFn fun j : Fin formula.length =>
        emittedClausePanel family formula j).take k).flatten).reverse ++ S (.work .rev))

private theorem formulaLoopState_formula (family : ScanBlockFamily) (formula : Formula ℕ)
    (k : Nat) (S : RStacks) :
    formulaLoopState family formula k S (.work .formula) =
      (encode (formula.drop k)).map symToWork := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide : (.formula : WorkName) ≠ .rev)),
    setW_apply_of_ne _ .blockRows _ _ (work_ne (by decide : (.formula : WorkName) ≠ .blockRows))]
  exact setW_self _ .formula _

private theorem formulaLoopState_blockRows (family : ScanBlockFamily) (formula : Formula ℕ)
    (k : Nat) (S : RStacks) :
    formulaLoopState family formula k S (.work .blockRows) =
      marks (formula.length - k) := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide : (.blockRows : WorkName) ≠ .rev))]
  exact setW_self _ .blockRows _

theorem formulaLoopState_rev (family : ScanBlockFamily) (formula : Formula ℕ)
    (k : Nat) (S : RStacks) :
    formulaLoopState family formula k S (.work .rev) =
      (workTokens
        ((List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take k).flatten).reverse ++
          S (.work .rev) := by
  unfold formulaLoopState
  exact setW_self _ .rev _

private theorem formulaLoopState_other (family : ScanBlockFamily) (formula : Formula ℕ)
    (k : Nat) (S : RStacks) (q : MachineStack)
    (hformula : q ≠ .work .formula) (hrows : q ≠ .work .blockRows)
    (hrev : q ≠ .work .rev) :
    formulaLoopState family formula k S q = S q := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ q hrev,
    setW_apply_of_ne _ .blockRows _ q hrows,
    setW_apply_of_ne _ .formula _ q hformula]

private def clausePreparedState (formula : Formula ℕ) (i : Fin formula.length)
    (S : RStacks) : RStacks :=
  let S1 := setW S .formula ((encode (formula.drop (i.val + 1))).map symToWork)
  let S2 := setW S1 .bits []
  let S3 := setW S2 .bitsRev []
  let S4 := setW S3 .mixedFlag []
  let S5 := setW S4 .bitTemp []
  let S6 := setW S5 .kinds (clauseKindsWork formula i)
  let S7 := setW S6 .macroCols []
  setW S7 .scratch []

private theorem clausePreparedState_formula (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .formula) =
      (encode (formula.drop (i.val + 1))).map symToWork := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.formula : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.formula : WorkName) ≠ .macroCols)),
    setW_apply_of_ne _ .kinds _ _ (work_ne (by decide : (.formula : WorkName) ≠ .kinds)),
    setW_apply_of_ne _ .bitTemp _ _ (work_ne (by decide : (.formula : WorkName) ≠ .bitTemp)),
    setW_apply_of_ne _ .mixedFlag _ _ (work_ne (by decide : (.formula : WorkName) ≠ .mixedFlag)),
    setW_apply_of_ne _ .bitsRev _ _ (work_ne (by decide : (.formula : WorkName) ≠ .bitsRev)),
    setW_apply_of_ne _ .bits _ _ (work_ne (by decide : (.formula : WorkName) ≠ .bits))]
  exact setW_self _ .formula _

private theorem clausePreparedState_bits (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .bits) = [] := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.bits : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.bits : WorkName) ≠ .macroCols)),
    setW_apply_of_ne _ .kinds _ _ (work_ne (by decide : (.bits : WorkName) ≠ .kinds)),
    setW_apply_of_ne _ .bitTemp _ _ (work_ne (by decide : (.bits : WorkName) ≠ .bitTemp)),
    setW_apply_of_ne _ .mixedFlag _ _ (work_ne (by decide : (.bits : WorkName) ≠ .mixedFlag)),
    setW_apply_of_ne _ .bitsRev _ _ (work_ne (by decide : (.bits : WorkName) ≠ .bitsRev))]
  exact setW_self _ .bits _

private theorem clausePreparedState_bitsRev (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .bitsRev) = [] := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.bitsRev : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.bitsRev : WorkName) ≠ .macroCols)),
    setW_apply_of_ne _ .kinds _ _ (work_ne (by decide : (.bitsRev : WorkName) ≠ .kinds)),
    setW_apply_of_ne _ .bitTemp _ _ (work_ne (by decide : (.bitsRev : WorkName) ≠ .bitTemp)),
    setW_apply_of_ne _ .mixedFlag _ _ (work_ne (by decide : (.bitsRev : WorkName) ≠ .mixedFlag))]
  exact setW_self _ .bitsRev _

private theorem clausePreparedState_mixedFlag (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .mixedFlag) = [] := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.mixedFlag : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.mixedFlag : WorkName) ≠ .macroCols)),
    setW_apply_of_ne _ .kinds _ _ (work_ne (by decide : (.mixedFlag : WorkName) ≠ .kinds)),
    setW_apply_of_ne _ .bitTemp _ _ (work_ne (by decide : (.mixedFlag : WorkName) ≠ .bitTemp))]
  exact setW_self _ .mixedFlag _

private theorem clausePreparedState_bitTemp (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .bitTemp) = [] := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.bitTemp : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.bitTemp : WorkName) ≠ .macroCols)),
    setW_apply_of_ne _ .kinds _ _ (work_ne (by decide : (.bitTemp : WorkName) ≠ .kinds))]
  exact setW_self _ .bitTemp _

private theorem clausePreparedState_kinds (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .kinds) =
      clauseKindsWork formula i := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.kinds : WorkName) ≠ .scratch)),
    setW_apply_of_ne _ .macroCols _ _ (work_ne (by decide : (.kinds : WorkName) ≠ .macroCols))]
  exact setW_self _ .kinds _

private theorem clausePreparedState_macroCols (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .macroCols) = [] := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ _ (work_ne (by decide : (.macroCols : WorkName) ≠ .scratch))]
  exact setW_self _ .macroCols _

private theorem clausePreparedState_scratch (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) :
    clausePreparedState formula i S (.work .scratch) = [] := by
  unfold clausePreparedState
  exact setW_self _ .scratch _

private theorem clausePreparedState_other (formula : Formula ℕ)
    (i : Fin formula.length) (S : RStacks) (q : MachineStack)
    (hformula : q ≠ .work .formula) (hbits : q ≠ .work .bits)
    (hbitsRev : q ≠ .work .bitsRev) (hmixed : q ≠ .work .mixedFlag)
    (hbitTemp : q ≠ .work .bitTemp) (hkinds : q ≠ .work .kinds)
    (hmacro : q ≠ .work .macroCols) (hscratch : q ≠ .work .scratch) :
    clausePreparedState formula i S q = S q := by
  unfold clausePreparedState
  rw [setW_apply_of_ne _ .scratch _ q hscratch,
    setW_apply_of_ne _ .macroCols _ q hmacro,
    setW_apply_of_ne _ .kinds _ q hkinds,
    setW_apply_of_ne _ .bitTemp _ q hbitTemp,
    setW_apply_of_ne _ .mixedFlag _ q hmixed,
    setW_apply_of_ne _ .bitsRev _ q hbitsRev,
    setW_apply_of_ne _ .bits _ q hbits,
    setW_apply_of_ne _ .formula _ q hformula]

private theorem clauseKindsWork_length (formula : Formula ℕ) (i : Fin formula.length) :
    (clauseKindsWork formula i).length = scanMacroCols formula := by
  rw [← clauseScanKinds_map_kind, List.length_map, clauseScanKinds_length]

private theorem clauseKindsWork_eq_map_kind (formula : Formula ℕ)
    (i : Fin formula.length) :
    clauseKindsWork formula i = (clauseScanKinds formula i).map WorkSymbol.kind := by
  rw [clauseScanKinds_map_kind]

def clausePanelCost (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : Nat :=
  let width := formulaUnarySize formula + 1
  let clause := formula[i.val]
  let bs := bitsOfClause width clause
  let parse := parseClauseCost clause
  let prep :=
    if hasMixedPolarity clause = true then
      24 * width + parse + 18 + 2 * (bs.flatMap bitMixedMarker).length
    else 13 * width + parse + 9
  let row := loopSteps (fun _ => 7 * scanMacroCols formula + 5) blockFineExtent + 1
  let gap := 7 * scanMacroCols formula + 4
  let buildNone := 7 * width + 4
  let drainKinds := 2 * scanMacroCols formula + 1
  let trailing :=
    if i.val + 1 < formula.length then 7 * scanMacroCols formula + 5 else 2
  1 + prep + row + gap + drainKinds + buildNone + row + trailing + drainKinds

private theorem allNoneScanKinds_length (formula : Formula ℕ) :
    (allNoneScanKinds formula).length = scanMacroCols formula := by
  simp only [allNoneScanKinds, List.length_ofFn]

private theorem emitTrailingGapIfMore_exits (family : ScanBlockFamily)
    (formula : Formula ℕ) (i : Fin formula.length) (S : RStacks)
    (hremaining : S (.work .blockRows) =
      marks (formula.length - (i.val + 1)))
    (hkinds : S (.work .kinds) =
      (allNoneScanKinds formula).map WorkSymbol.kind)
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = []) :
    (emitTrailingGapIfMore family).Exits S
      (if i.val + 1 < formula.length then
          7 * scanMacroCols formula + 5
        else 2)
      (if i.val + 1 < formula.length then
        Function.update
          (Function.update S (.work .rowCopy) [])
          (.work .rev)
          ((workTokens (gapRowTokens (scanMacroCols formula))).reverse ++
            S (.work .rev))
       else S) := by
  by_cases more : i.val + 1 < formula.length
  · have hne : S (.work .blockRows) ≠ [] := by
      rw [hremaining]
      intro h
      have hlen := congrArg List.length h
      simp [marks] at hlen
      omega
    have hg := emitGapRow_exits family (allNoneScanKinds formula) S
      (allNoneScanKinds_ne_nil formula) hkinds hrowCopy hscratch
    have hlenAll := allNoneScanKinds_length formula
    have hgapRowEq : gapRowTokens (allNoneScanKinds formula).length =
        gapRowTokens (scanMacroCols formula) := by rw [hlenAll]
    have hg0 : (emitGapRow family).Exits S
        (7 * (allNoneScanKinds formula).length + 4)
        (Function.update
          (Function.update S (.work .rowCopy) [])
          (.work .rev)
          ((workTokens (gapRowTokens (scanMacroCols formula))).reverse ++
            S (.work .rev))) := by
      convert hg using 1
      · rw [hgapRowEq]
    have hg' : (emitGapRow family).Exits S
        (7 * scanMacroCols formula + 4)
        (Function.update
          (Function.update S (.work .rowCopy) [])
          (.work .rev)
          ((workTokens (gapRowTokens (scanMacroCols formula))).reverse ++
            S (.work .rev))) := by
      convert hg0 using 1
      rw [hlenAll]
    have hbr := emptyBranch_exits_nonempty .blockRows
      skip (emitGapRow family) S _ _ hne hg'
    have hcost : (7 * scanMacroCols formula + 4) + 1 =
        7 * scanMacroCols formula + 5 := by omega
    simp only [more, ↓reduceIte] at *
    simpa [emitTrailingGapIfMore, hcost] using hbr
  · have hempty : S (.work .blockRows) = [] := by
      rw [hremaining]
      have hge : formula.length ≤ i.val + 1 := by omega
      have hn : formula.length - (i.val + 1) = 0 := by omega
      rw [hn]
      rfl
    have hbr := emptyBranch_exits_empty .blockRows
      skip (emitGapRow family) S 1 S hempty (skip_exits S)
    simp only [more, ↓reduceIte] at *
    simpa [emitTrailingGapIfMore] using hbr

private theorem clauseFinalState_eq
    (family : ScanBlockFamily) (formula : Formula ℕ) (i : Fin formula.length)
    (S0 P S3 S4 S5 S6 S7 S8 S9 : RStacks)
    (hPformula : P (.work .formula) =
      (encode (formula.drop (i.val + 1))).map symToWork)
    (hPblockRows : P (.work .blockRows) =
      marks (formula.length - (i.val + 1)))
    (hPrev : P (.work .rev) =
      (workTokens
        ((List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take i.val).flatten).reverse ++
        S0 (.work .rev))
    (hS0kinds : S0 (.work .kinds) = [])
    (hS0localRows : S0 (.work .localRows) = [])
    (hS0rowCopy : S0 (.work .rowCopy) = [])
    (hPbits : P (.work .bits) = [])
    (hPbitsRev : P (.work .bitsRev) = [])
    (hPmixed : P (.work .mixedFlag) = [])
    (hPbitTemp : P (.work .bitTemp) = [])
    (hPmacro : P (.work .macroCols) = [])
    (hPscratch : P (.work .scratch) = [])
    (hS0bits : S0 (.work .bits) = [])
    (hS0bitsRev : S0 (.work .bitsRev) = [])
    (hS0mixed : S0 (.work .mixedFlag) = [])
    (hS0bitTemp : S0 (.work .bitTemp) = [])
    (hS0macro : S0 (.work .macroCols) = [])
    (hS0scratch : S0 (.work .scratch) = [])
    (hPother : ∀ q : MachineStack,
      q ≠ .work .formula → q ≠ .work .blockRows → q ≠ .work .rev →
        q ≠ .work .kinds → q ≠ .work .localRows → q ≠ .work .rowCopy →
        P q = S0 q)
    (hS3 : S3 = setW (setW P .localRows [])
      .rev
      ((workTokens (macroFineRows family (clauseScanKinds formula i))).reverse ++
        P (.work .rev)))
    (hS4 : S4 = setW (setW S3 .rowCopy [])
      .rev
      ((workTokens (gapRowTokens (scanMacroCols formula))).reverse ++
        S3 (.work .rev)))
    (hS5 : S5 = setW S4 .kinds [])
    (hS6 : S6 = setW S5 .kinds
      ((allNoneScanKinds formula).map WorkSymbol.kind))
    (hS7 : S7 = setW (setW S6 .localRows [])
      .rev
      ((workTokens (macroFineRows family (allNoneScanKinds formula))).reverse ++
        S6 (.work .rev)))
    (hS8 : S8 = if i.val + 1 < formula.length then
      setW (setW S7 .rowCopy [])
        .rev
        ((workTokens (gapRowTokens (scanMacroCols formula))).reverse ++
          S7 (.work .rev))
      else S7)
    (hS9 : S9 = setW S8 .kinds []) :
    S9 = formulaLoopState family formula (i.val + 1) S0 := by
  have hS3formula : S3 (.work .formula) = P (.work .formula) := by
    rw [hS3]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .localRows))]
  have hS3blockRows : S3 (.work .blockRows) = P (.work .blockRows) := by
    rw [hS3]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .localRows))]
  have hS4formula : S4 (.work .formula) = S3 (.work .formula) := by
    rw [hS4]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .rowCopy))]
  have hS4blockRows : S4 (.work .blockRows) = S3 (.work .blockRows) := by
    rw [hS4]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rowCopy))]
  have hS5formula : S5 (.work .formula) = S4 (.work .formula) := by
    rw [hS5]
    exact setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .kinds))
  have hS5blockRows : S5 (.work .blockRows) = S4 (.work .blockRows) := by
    rw [hS5]
    exact setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .kinds))
  have hS6formula : S6 (.work .formula) = S5 (.work .formula) := by
    rw [hS6]
    exact setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .kinds))
  have hS6blockRows : S6 (.work .blockRows) = S5 (.work .blockRows) := by
    rw [hS6]
    exact setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .kinds))
  have hS7formula : S7 (.work .formula) = S6 (.work .formula) := by
    rw [hS7]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .localRows))]
  have hS7blockRows : S7 (.work .blockRows) = S6 (.work .blockRows) := by
    rw [hS7]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .localRows))]
  have hS8formula : S8 (.work .formula) = S7 (.work .formula) := by
    rw [hS8]
    by_cases more : i.val + 1 < formula.length
    · simp only [more, ↓reduceIte]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.formula : WorkName) ≠ .rev))]
      rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
        (.formula : WorkName) ≠ .rowCopy))]
    · simp only [more, ↓reduceIte]
  have hS8blockRows : S8 (.work .blockRows) = S7 (.work .blockRows) := by
    rw [hS8]
    by_cases more : i.val + 1 < formula.length
    · simp only [more, ↓reduceIte]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.blockRows : WorkName) ≠ .rev))]
      rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
        (.blockRows : WorkName) ≠ .rowCopy))]
    · simp only [more, ↓reduceIte]
  have hS9formula : S9 (.work .formula) =
      (encode (formula.drop (i.val + 1))).map symToWork := by
    rw [hS9]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.formula : WorkName) ≠ .kinds))]
    rw [hS8formula, hS7formula, hS6formula, hS5formula, hS4formula, hS3formula]
    exact hPformula
  have hS9blockRows : S9 (.work .blockRows) =
      marks (formula.length - (i.val + 1)) := by
    rw [hS9]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .kinds))]
    rw [hS8blockRows, hS7blockRows, hS6blockRows, hS5blockRows, hS4blockRows, hS3blockRows]
    exact hPblockRows
  have hS9rev : S9 (.work .rev) =
      (workTokens
        ((List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take (i.val + 1)).flatten).reverse ++
          S0 (.work .rev) := by
    rw [hS9]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.rev : WorkName) ≠ .kinds))]
    rw [hS8]
    by_cases more : i.val + 1 < formula.length
    · simp only [more, ↓reduceIte]
      rw [setW_self, hS7, setW_self, hS6]
      rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rev : WorkName) ≠ .kinds))]
      rw [hS5, setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rev : WorkName) ≠ .kinds))]
      rw [hS4, setW_self, hS3, setW_self]
      rw [hPrev]
      have htake : (List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take (i.val + 1) =
          (List.ofFn fun j : Fin formula.length =>
            emittedClausePanel family formula j).take i.val ++
            [emittedClausePanel family formula i] := by
        rw [List.take_add_one]
        rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
        simp
      rw [htake]
      have hpanel : workTokens (emittedClausePanel family formula i) =
          workTokens (macroFineRows family (clauseScanKinds formula i)) ++
            workTokens (gapRowTokens (scanMacroCols formula)) ++
              workTokens (macroFineRows family (allNoneScanKinds formula)) ++
                workTokens (gapRowTokens (scanMacroCols formula)) := by
        simp [emittedClausePanel, emittedClausePrefix, workTokens, more,
          List.append_assoc]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, hpanel, workTokens_append, List.map_append,
        List.reverse_append, List.append_assoc]
    · simp only [more, ↓reduceIte, hS7]
      rw [setW_self, hS6]
      rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rev : WorkName) ≠ .kinds))]
      rw [hS5, setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rev : WorkName) ≠ .kinds))]
      rw [hS4, setW_self, hS3, setW_self, hPrev]
      have htake : (List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take (i.val + 1) =
          (List.ofFn fun j : Fin formula.length =>
            emittedClausePanel family formula j).take i.val ++
            [emittedClausePanel family formula i] := by
        rw [List.take_add_one]
        rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
        simp
      rw [htake]
      have hpanel : workTokens (emittedClausePanel family formula i) =
          workTokens (macroFineRows family (clauseScanKinds formula i)) ++
            workTokens (gapRowTokens (scanMacroCols formula)) ++
              workTokens (macroFineRows family (allNoneScanKinds formula)) := by
        simp [emittedClausePanel, emittedClausePrefix, workTokens, more,
          List.append_assoc]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, hpanel, workTokens_append, List.map_append,
        List.reverse_append, List.append_assoc]
  have hStageOther : ∀ q : MachineStack,
      q ≠ .work .kinds → q ≠ .work .localRows → q ≠ .work .rowCopy →
      q ≠ .work .rev → S9 q = P q := by
    intro q hqk hql hqrc hqv
    rw [hS9]
    rw [setW_apply_of_ne _ .kinds _ q hqk]
    rw [hS8]
    by_cases more : i.val + 1 < formula.length <;> simp only [more, ↓reduceIte]
    · rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .rowCopy _ q hqrc]
      rw [hS7]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .localRows _ q hql]
      rw [hS6]
      rw [setW_apply_of_ne _ .kinds _ q hqk]
      rw [hS5]
      rw [setW_apply_of_ne _ .kinds _ q hqk]
      rw [hS4]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .rowCopy _ q hqrc]
      rw [hS3]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .localRows _ q hql]
    · rw [hS7]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .localRows _ q hql]
      rw [hS6]
      rw [setW_apply_of_ne _ .kinds _ q hqk]
      rw [hS5]
      rw [setW_apply_of_ne _ .kinds _ q hqk]
      rw [hS4]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .rowCopy _ q hqrc]
      rw [hS3]
      rw [setW_apply_of_ne _ .rev _ q hqv]
      rw [setW_apply_of_ne _ .localRows _ q hql]
  have hS9kinds : S9 (.work .kinds) = [] := by
    rw [hS9]
    exact setW_self S8 .kinds []
  have hS9local : S9 (.work .localRows) = [] := by
    rw [hS9]
    rw [setW_apply_of_ne S8 .kinds [] (.work .localRows) (work_ne (by decide :
      (.localRows : WorkName) ≠ .kinds))]
    rw [hS8]
    by_cases more : i.val + 1 < formula.length <;> simp only [more, ↓reduceIte]
    · rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.localRows : WorkName) ≠ .rev))]
      rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
        (.localRows : WorkName) ≠ .rowCopy))]
      rw [hS7]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.localRows : WorkName) ≠ .rev))]
      exact setW_self _ .localRows _
    · rw [hS7]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.localRows : WorkName) ≠ .rev))]
      exact setW_self _ .localRows _
  have hS9rowCopy : S9 (.work .rowCopy) = [] := by
    rw [hS9]
    rw [setW_apply_of_ne S8 .kinds [] (.work .rowCopy) (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .kinds))]
    rw [hS8]
    by_cases more : i.val + 1 < formula.length <;> simp only [more, ↓reduceIte]
    · rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .rev))]
      exact setW_self _ .rowCopy _
    · rw [hS7]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .rev))]
      rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .localRows))]
      rw [hS6]
      rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .kinds))]
      rw [hS5]
      rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .kinds))]
      rw [hS4]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.rowCopy : WorkName) ≠ .rev))]
      exact setW_self _ .rowCopy _
  have hS9bits : S9 (.work .bits) = [] :=
    (hStageOther (.work .bits) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPbits
  have hS9bitsRev : S9 (.work .bitsRev) = [] :=
    (hStageOther (.work .bitsRev) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPbitsRev
  have hS9mixed : S9 (.work .mixedFlag) = [] :=
    (hStageOther (.work .mixedFlag) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPmixed
  have hS9bitTemp : S9 (.work .bitTemp) = [] :=
    (hStageOther (.work .bitTemp) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPbitTemp
  have hS9macro : S9 (.work .macroCols) = [] :=
    (hStageOther (.work .macroCols) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPmacro
  have hS9scratch : S9 (.work .scratch) = [] :=
    (hStageOther (.work .scratch) (work_ne (by decide)) (work_ne (by decide))
      (work_ne (by decide)) (work_ne (by decide))).trans hPscratch
  funext q
  cases q with
  | input =>
      have hs9p : S9 .input = P .input :=
        hStageOther .input (by decide) (by decide) (by decide) (by decide)
      rw [hs9p]
      rw [formulaLoopState_other family formula (i.val + 1) S0 .input
        (by decide) (by decide) (by decide)]
      exact hPother .input (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
  | output =>
      have hs9p : S9 .output = P .output :=
        hStageOther .output (by decide) (by decide) (by decide) (by decide)
      rw [hs9p]
      rw [formulaLoopState_other family formula (i.val + 1) S0 .output
        (by decide) (by decide) (by decide)]
      exact hPother .output (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
  | work w =>
      cases w with
      | formula => exact hS9formula
      | blockRows => exact hS9blockRows
      | rev => exact hS9rev
      | localRows =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .localRows)
            (by decide) (by decide) (by decide)]
          exact hS9local.trans hS0localRows.symm
      | rowCopy =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .rowCopy)
            (by decide) (by decide) (by decide)]
          exact hS9rowCopy.trans hS0rowCopy.symm
      | kinds =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .kinds)
            (by decide) (by decide) (by decide)]
          exact hS9kinds.trans hS0kinds.symm
      | bits =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .bits)
            (by decide) (by decide) (by decide)]
          exact hS9bits.trans hS0bits.symm
      | bitsRev =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .bitsRev)
            (by decide) (by decide) (by decide)]
          exact hS9bitsRev.trans hS0bitsRev.symm
      | mixedFlag =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .mixedFlag)
            (by decide) (by decide) (by decide)]
          exact hS9mixed.trans hS0mixed.symm
      | bitTemp =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .bitTemp)
            (by decide) (by decide) (by decide)]
          exact hS9bitTemp.trans hS0bitTemp.symm
      | macroCols =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .macroCols)
            (by decide) (by decide) (by decide)]
          exact hS9macro.trans hS0macro.symm
      | scratch =>
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .scratch)
            (by decide) (by decide) (by decide)]
          exact hS9scratch.trans hS0scratch.symm
      | counter =>
          have hs9p : S9 (.work .counter) = P (.work .counter) :=
            hStageOther (.work .counter) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .counter)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .counter) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | counterCopy =>
          have hs9p : S9 (.work .counterCopy) = P (.work .counterCopy) :=
            hStageOther (.work .counterCopy) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .counterCopy)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .counterCopy) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | rowCounter =>
          have hs9p : S9 (.work .rowCounter) = P (.work .rowCounter) :=
            hStageOther (.work .rowCounter) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .rowCounter)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .rowCounter) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | formulaRev =>
          have hs9p : S9 (.work .formulaRev) = P (.work .formulaRev) :=
            hStageOther (.work .formulaRev) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .formulaRev)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .formulaRev) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | size =>
          have hs9p : S9 (.work .size) = P (.work .size) :=
            hStageOther (.work .size) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .size)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .size) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | clauses =>
          have hs9p : S9 (.work .clauses) = P (.work .clauses) :=
            hStageOther (.work .clauses) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .clauses)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .clauses) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | blockCols =>
          have hs9p : S9 (.work .blockCols) = P (.work .blockCols) :=
            hStageOther (.work .blockCols) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .blockCols)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .blockCols) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | fineRows =>
          have hs9p : S9 (.work .fineRows) = P (.work .fineRows) :=
            hStageOther (.work .fineRows) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .fineRows)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .fineRows) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | fineCols =>
          have hs9p : S9 (.work .fineCols) = P (.work .fineCols) :=
            hStageOther (.work .fineCols) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .fineCols)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .fineCols) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | macroColsRaw =>
          have hs9p : S9 (.work .macroColsRaw) = P (.work .macroColsRaw) :=
            hStageOther (.work .macroColsRaw) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .macroColsRaw)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .macroColsRaw) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
      | bitCopy =>
          have hs9p : S9 (.work .bitCopy) = P (.work .bitCopy) :=
            hStageOther (.work .bitCopy) (by decide) (by decide) (by decide) (by decide)
          rw [hs9p]
          rw [formulaLoopState_other family formula (i.val + 1) S0 (.work .bitCopy)
            (by decide) (by decide) (by decide)]
          exact hPother (.work .bitCopy) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
private theorem clausePanel_exits (family : ScanBlockFamily)
    (formula : Formula ℕ) (i : Fin formula.length) (S : RStacks)
    (S0 : RStacks) (hS : S = formulaLoopState family formula i.val S0)
    (hkinds : S (.work .kinds) = [])
    (hbits : S (.work .bits) = [])
    (hbitsRev : S (.work .bitsRev) = [])
    (hmixed : S (.work .mixedFlag) = [])
    (hbitTemp : S (.work .bitTemp) = [])
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = [])
    (hrowCopy : S (.work .rowCopy) = [])
    (hlocalRows : S (.work .localRows) = [])
    (hblock : S (.work .blockCols) = marks (formulaUnarySize formula + 1)) :
    (clausePanel family).Exits S (clausePanelCost family formula i)
      (formulaLoopState family formula (i.val + 1) S0) := by
  have hp := popOne_exits (Γ := MachineAlphabet) (.work .blockRows) S
  let S1 := Function.update S (.work .blockRows) (S (.work .blockRows)).tail
  have hp' : (popOne (.work .blockRows)).Exits S 1 S1 := hp
  have hrowsS : S (.work .blockRows) = marks (formula.length - i.val) := by
    rw [hS, formulaLoopState_blockRows]
  have hrowsNonempty : S (.work .blockRows) ≠ [] := by
    rw [hrowsS]
    intro h
    have hlen := congrArg List.length h
    simp [marks] at hlen
    omega
  have hrowsS1 : S1 (.work .blockRows) = marks (formula.length - (i.val + 1)) := by
    change (S (.work .blockRows)).tail = _
    rw [hrowsS]
    have hpos : 0 < formula.length - i.val := by omega
    cases hlt : formula.length - i.val with
    | zero => omega
    | succ n =>
        rw [tail_marks]
        congr 1
        omega
  have hformulaS : S (.work .formula) =
      (encode (formula.drop i.val)).map symToWork := by
    rw [hS, formulaLoopState_formula]
  have hrevS : S (.work .rev) =
      (workTokens
        ((List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take i.val).flatten).reverse ++
          S0 (.work .rev) := by
    rw [hS, formulaLoopState_rev]
  have hbitsS1 : S1 (.work .bits) = [] := by
    change Function.update S (.work .blockRows) _ (.work .bits) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bits : WorkName) ≠ .blockRows))]
    exact hbits
  have hbitsRevS1 : S1 (.work .bitsRev) = [] := by
    change Function.update S (.work .blockRows) _ (.work .bitsRev) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bitsRev : WorkName) ≠ .blockRows))]
    exact hbitsRev
  have hkindsS1 : S1 (.work .kinds) = [] := by
    change Function.update S (.work .blockRows) _ (.work .kinds) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.kinds : WorkName) ≠ .blockRows))]
    exact hkinds
  have hmixedS1 : S1 (.work .mixedFlag) = [] := by
    change Function.update S (.work .blockRows) _ (.work .mixedFlag) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.mixedFlag : WorkName) ≠ .blockRows))]
    exact hmixed
  have hbitTempS1 : S1 (.work .bitTemp) = [] := by
    change Function.update S (.work .blockRows) _ (.work .bitTemp) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.bitTemp : WorkName) ≠ .blockRows))]
    exact hbitTemp
  have hmacroS1 : S1 (.work .macroCols) = [] := by
    change Function.update S (.work .blockRows) _ (.work .macroCols) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.macroCols : WorkName) ≠ .blockRows))]
    exact hmacro
  have hscratchS1 : S1 (.work .scratch) = [] := by
    change Function.update S (.work .blockRows) _ (.work .scratch) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.scratch : WorkName) ≠ .blockRows))]
    exact hscratch
  have hrowCopyS1 : S1 (.work .rowCopy) = [] := by
    change Function.update S (.work .blockRows) _ (.work .rowCopy) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .blockRows))]
    exact hrowCopy
  have hlocalRowsS1 : S1 (.work .localRows) = [] := by
    change Function.update S (.work .blockRows) _ (.work .localRows) = []
    rw [Function.update_of_ne (work_ne (by decide :
      (.localRows : WorkName) ≠ .blockRows))]
    exact hlocalRows
  have hrevS1 : S1 (.work .rev) = S (.work .rev) := by
    change Function.update S (.work .blockRows) _ (.work .rev) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.rev : WorkName) ≠ .blockRows))]
  have hblockS1 : S1 (.work .blockCols) = marks (formulaUnarySize formula + 1) := by
    change Function.update S (.work .blockRows) _ (.work .blockCols) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.blockCols : WorkName) ≠ .blockRows))]
    exact hblock
  have hformulaS1 : S1 (.work .formula) =
      (encode (formula.drop i.val)).map symToWork := by
    change Function.update S (.work .blockRows) _ (.work .formula) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .blockRows))]
    exact hformulaS

  have hprep := prepareClauseKinds_exits formula i S1 hformulaS1
    hbitsS1 hbitsRevS1 hkindsS1 hmixedS1 hbitTempS1 hblockS1 hmacroS1 hscratchS1
  let S2 := Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update S1 (.work .formula)
                      ((encode (formula.drop (i.val + 1))).map symToWork))
                    (.work .bits) [])
                  (.work .bitsRev) [])
                (.work .mixedFlag) [])
              (.work .bitTemp) [])
            (.work .kinds)
            (clauseKindsWork formula i))
          (.work .macroCols) [])
        (.work .scratch) []
  have hprep' : prepareClauseKinds.Exits S1
      (let width := formulaUnarySize formula + 1
       let clause := formula[i.val]
       let bs := bitsOfClause width clause
       if hasMixedPolarity clause = true then
         24 * width + parseClauseCost clause + 18 +
           2 * (bs.flatMap bitMixedMarker).length
       else
         13 * width + parseClauseCost clause + 9) S2 := by
    simpa [S2] using hprep
  have hS2eq : S2 = clausePreparedState formula i S1 := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w with
        | formula => rfl
        | bits => rfl
        | bitsRev => rfl
        | mixedFlag => rfl
        | bitTemp => rfl
        | kinds => rfl
        | macroCols => rfl
        | scratch => rfl
        | rev => exact (clausePreparedState_other formula i S1 (.work .rev)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | counter => exact (clausePreparedState_other formula i S1 (.work .counter)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | counterCopy => exact (clausePreparedState_other formula i S1 (.work .counterCopy)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | rowCounter => exact (clausePreparedState_other formula i S1 (.work .rowCounter)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | formulaRev => exact (clausePreparedState_other formula i S1 (.work .formulaRev)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | size => exact (clausePreparedState_other formula i S1 (.work .size)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | clauses => exact (clausePreparedState_other formula i S1 (.work .clauses)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | blockRows => exact (clausePreparedState_other formula i S1 (.work .blockRows)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | blockCols => exact (clausePreparedState_other formula i S1 (.work .blockCols)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | fineRows => exact (clausePreparedState_other formula i S1 (.work .fineRows)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | fineCols => exact (clausePreparedState_other formula i S1 (.work .fineCols)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | rowCopy => exact (clausePreparedState_other formula i S1 (.work .rowCopy)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | localRows => exact (clausePreparedState_other formula i S1 (.work .localRows)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | macroColsRaw => exact (clausePreparedState_other formula i S1 (.work .macroColsRaw)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
        | bitCopy => exact (clausePreparedState_other formula i S1 (.work .bitCopy)
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).symm
  have hS2formula : S2 (.work .formula) =
      (encode (formula.drop (i.val + 1))).map symToWork := by
    change Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S1 (.work .formula) _)
                (.work .bits) [])
              (.work .bitsRev) [])
            (.work .mixedFlag) [])
          (.work .bitTemp) [])
        (.work .kinds) (clauseKindsWork formula i))
      (.work .macroCols) [] (.work .formula) = _
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .macroCols))]
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .kinds))]
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .bitTemp))]
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .mixedFlag))]
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .bitsRev))]
    rw [Function.update_of_ne (work_ne (by decide :
      (.formula : WorkName) ≠ .bits))]
    rw [Function.update_self]
    rfl
  let P := clausePreparedState formula i S1
  have hprepCP : prepareClauseKinds.Exits S1
      (let width := formulaUnarySize formula + 1
       let clause := formula[i.val]
       let bs := bitsOfClause width clause
       if hasMixedPolarity clause = true then
         24 * width + parseClauseCost clause + 18 +
           2 * (bs.flatMap bitMixedMarker).length
       else
         13 * width + parseClauseCost clause + 9) P := by
    simpa [P, hS2eq] using hprep'
  have hPformula : P (.work .formula) =
      (encode (formula.drop (i.val + 1))).map symToWork :=
    clausePreparedState_formula formula i S1
  have hPkinds : P (.work .kinds) =
      (clauseScanKinds formula i).map WorkSymbol.kind := by
    rw [show P (.work .kinds) = clauseKindsWork formula i from
      clausePreparedState_kinds formula i S1,
      clauseKindsWork_eq_map_kind]
  have hPbits : P (.work .bits) = [] := clausePreparedState_bits formula i S1
  have hPbitsRev : P (.work .bitsRev) = [] := clausePreparedState_bitsRev formula i S1
  have hPmixed : P (.work .mixedFlag) = [] := clausePreparedState_mixedFlag formula i S1
  have hPbitTemp : P (.work .bitTemp) = [] := clausePreparedState_bitTemp formula i S1
  have hPmacro : P (.work .macroCols) = [] := clausePreparedState_macroCols formula i S1
  have hPscratch : P (.work .scratch) = [] := clausePreparedState_scratch formula i S1
  have hProwCopy : P (.work .rowCopy) = [] := by
    rw [show P = clausePreparedState formula i S1 from rfl]
    exact clausePreparedState_other formula i S1 (.work .rowCopy)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ▸ hrowCopyS1
  have hPlocalRows : P (.work .localRows) = [] := by
    rw [show P = clausePreparedState formula i S1 from rfl]
    exact clausePreparedState_other formula i S1 (.work .localRows)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ▸ hlocalRowsS1
  have hPrev : P (.work .rev) = S (.work .rev) := by
    rw [show P = clausePreparedState formula i S1 from rfl]
    exact clausePreparedState_other formula i S1 (.work .rev)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ▸ hrevS1
  have hPblockCols : P (.work .blockCols) = marks (formulaUnarySize formula + 1) := by
    rw [show P = clausePreparedState formula i S1 from rfl]
    exact clausePreparedState_other formula i S1 (.work .blockCols)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ▸ hblockS1
  have hPblockRows : P (.work .blockRows) =
      marks (formula.length - (i.val + 1)) := by
    rw [show P = clausePreparedState formula i S1 from rfl]
    exact clausePreparedState_other formula i S1 (.work .blockRows)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ▸ hrowsS1

  let w := scanMacroCols formula
  let width := formulaUnarySize formula + 1
  let M := workTokens (macroFineRows family (clauseScanKinds formula i))
  let N := workTokens (macroFineRows family (allNoneScanKinds formula))
  let G := workTokens (gapRowTokens w)
  let rowCost := loopSteps (fun _ => 7 * w + 5) blockFineExtent + 1
  let S3 := setW (setW P .localRows []) .rev (M.reverse ++ P (.work .rev))
  have h3 : (emitMacroRow family).Exits P rowCost S3 := by
    have h := emitMacroRow_exits family (clauseScanKinds formula i) P
      (clauseScanKinds_ne_nil formula i) hPkinds hPlocalRows hProwCopy hPscratch
    have hlen : (clauseScanKinds formula i).length = w := clauseScanKinds_length formula i
    have hcost : loopSteps (fun _ => 7 * (clauseScanKinds formula i).length + 5)
        blockFineExtent + 1 = rowCost := by
      simp [rowCost, hlen, w]
    rw [hcost] at h
    change (emitMacroRow family).Exits P rowCost
      (Function.update (Function.update P (.work .localRows) [])
        (.work .rev)
        ((workTokens (macroFineRows family (clauseScanKinds formula i))).reverse ++
          P (.work .rev)))
    exact h

  let S4 := setW (setW S3 .rowCopy []) .rev (G.reverse ++ S3 (.work .rev))
  have hS3kinds : S3 (.work .kinds) = (clauseScanKinds formula i).map WorkSymbol.kind := by
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .localRows))]
    exact hPkinds
  have hS3row : S3 (.work .rowCopy) = [] := by
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .localRows))]
    exact hProwCopy
  have hS3scratch : S3 (.work .scratch) = [] := by
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .localRows))]
    exact hPscratch
  have h4 : (emitGapRow family).Exits S3 (7 * w + 4) S4 := by
    have h := emitGapRow_exits family (clauseScanKinds formula i) S3
      (clauseScanKinds_ne_nil formula i) hS3kinds hS3row hS3scratch
    have hlen : (clauseScanKinds formula i).length = w := clauseScanKinds_length formula i
    rw [hlen] at h
    change (emitGapRow family).Exits S3 (7 * w + 4)
      (Function.update (Function.update S3 (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (gapRowTokens w)).reverse ++ S3 (.work .rev)))
    exact h

  let S5 := setW S4 .kinds []
  have hS4kinds : S4 (.work .kinds) = (clauseScanKinds formula i).map WorkSymbol.kind := by
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .rowCopy))]
    exact hS3kinds
  have h5 : (drain (.work .kinds)).Exits S4 (2 * w + 1) S5 := by
    have h := drain_exits (.work .kinds) S4
    have hlen : (S4 (.work .kinds)).length = w := by
      rw [hS4kinds, List.length_map, clauseScanKinds_length]
    rw [hlen] at h
    change (drain (.work .kinds)).Exits S4 (2 * w + 1) (setW S4 .kinds [])
    exact h

  let S6 := setW S5 .kinds ((allNoneScanKinds formula).map WorkSymbol.kind)
  have h5kinds : S5 (.work .kinds) = [] := by rfl
  have h5macro : S5 (.work .macroCols) = [] := by
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.macroCols : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.macroCols : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.macroCols : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.macroCols : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.macroCols : WorkName) ≠ .localRows))]
    exact hPmacro
  have h5scratch : S5 (.work .scratch) = [] := by
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .localRows))]
    exact hPscratch
  have h5block : S5 (.work .blockCols) = marks width := by
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockCols : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockCols : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.blockCols : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockCols : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.blockCols : WorkName) ≠ .localRows))]
    exact hPblockCols
  have h6 : buildAllNoneKinds.Exits S5 (7 * width + 4) S6 := by
    have h := buildAllNoneKinds_exits width S5 h5block h5kinds h5macro h5scratch
    have hlenCut : scanMacroCols formula = 2 * width + 3 := by
      simp [scanMacroCols, width]
    have hrep : List.replicate (2 * width + 3) (WorkSymbol.kind .none) =
        (allNoneScanKinds formula).map WorkSymbol.kind := by
      rw [hlenCut.symm, ← allNoneScanKinds_map_kind]
    have hpost : Function.update S5 (.work .kinds)
        (List.replicate (2 * width + 3) (WorkSymbol.kind .none)) = S6 := by
      funext q
      by_cases hq : q = .work .kinds
      · subst hq
        simp [S6, setW, hrep]
      · rw [Function.update_of_ne hq]
        simp [S6, setW, setW_apply_of_ne, hq]
    rw [hpost] at h
    exact h

  have hS6kinds : S6 (.work .kinds) =
      (allNoneScanKinds formula).map WorkSymbol.kind := by
    simp [S6, setW]
  have hS6localRows : S6 (.work .localRows) = [] := by
    rw [show S6 = setW S5 .kinds _ from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.localRows : WorkName) ≠ .kinds))]
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.localRows : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.localRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.localRows : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.localRows : WorkName) ≠ .rev))]
    rw [setW_self]
  have hS6rowCopy : S6 (.work .rowCopy) = [] := by
    rw [show S6 = setW S5 .kinds _ from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .kinds))]
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .rev))]
    rw [setW_self]
  have hS6scratch : S6 (.work .scratch) = [] := by
    rw [show S6 = setW S5 .kinds _ from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .kinds))]
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .localRows))]
    exact hPscratch
  have hS6blockRows : S6 (.work .blockRows) =
      marks (formula.length - (i.val + 1)) := by
    rw [show S6 = setW S5 .kinds _ from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .kinds))]
    rw [show S5 = setW S4 .kinds [] from rfl]
    rw [setW_apply_of_ne _ .kinds _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .kinds))]
    rw [show S4 = setW (setW S3 .rowCopy []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rowCopy))]
    rw [show S3 = setW (setW P .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .localRows))]
    exact hPblockRows
  let S7 := setW (setW S6 .localRows []) .rev (N.reverse ++ S6 (.work .rev))
  have h7 : (emitMacroRow family).Exits S6 rowCost S7 := by
    have h := emitMacroRow_exits family (allNoneScanKinds formula) S6
      (allNoneScanKinds_ne_nil formula) hS6kinds hS6localRows hS6rowCopy hS6scratch
    have hlen : (allNoneScanKinds formula).length = w := allNoneScanKinds_length formula
    have hcost : loopSteps (fun _ => 7 * (allNoneScanKinds formula).length + 5)
        blockFineExtent + 1 = rowCost := by
      simp [rowCost, hlen, w]
    rw [hcost] at h
    change (emitMacroRow family).Exits S6 rowCost
      (Function.update (Function.update S6 (.work .localRows) [])
        (.work .rev)
        ((workTokens (macroFineRows family (allNoneScanKinds formula))).reverse ++
          S6 (.work .rev)))
    exact h

  have hS7kinds : S7 (.work .kinds) =
      (allNoneScanKinds formula).map WorkSymbol.kind := by
    rw [show S7 = setW (setW S6 .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.kinds : WorkName) ≠ .localRows))]
    exact hS6kinds
  have hS7rowCopy : S7 (.work .rowCopy) = [] := by
    rw [show S7 = setW (setW S6 .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.rowCopy : WorkName) ≠ .localRows))]
    exact hS6rowCopy
  have hS7scratch : S7 (.work .scratch) = [] := by
    rw [show S7 = setW (setW S6 .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.scratch : WorkName) ≠ .localRows))]
    exact hS6scratch
  have hS7blockRows : S7 (.work .blockRows) =
      marks (formula.length - (i.val + 1)) := by
    rw [show S7 = setW (setW S6 .localRows []) .rev _ from rfl]
    rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .rev))]
    rw [setW_apply_of_ne _ .localRows _ _ (work_ne (by decide :
      (.blockRows : WorkName) ≠ .localRows))]
    exact hS6blockRows
  have h8 := emitTrailingGapIfMore_exits family formula i S7 hS7blockRows
    hS7kinds hS7rowCopy hS7scratch
  let S8 := if i.val + 1 < formula.length then
      setW (setW S7 .rowCopy []) .rev (G.reverse ++ S7 (.work .rev))
    else S7
  have h8' : (emitTrailingGapIfMore family).Exits S7
      (if i.val + 1 < formula.length then 7 * w + 5 else 2) S8 := by
    simpa [S8, w, setW] using h8
  have hS8kinds : S8 (.work .kinds) =
      (allNoneScanKinds formula).map WorkSymbol.kind := by
    by_cases more : i.val + 1 < formula.length
    · simp only [S8, more, ↓reduceIte]
      rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide :
        (.kinds : WorkName) ≠ .rev))]
      rw [setW_apply_of_ne _ .rowCopy _ _ (work_ne (by decide :
        (.kinds : WorkName) ≠ .rowCopy))]
      exact hS7kinds
    · simp [S8, more, hS7kinds]
  let S9 := setW S8 .kinds []
  have h9 : (drain (.work .kinds)).Exits S8 (2 * w + 1) S9 := by
    have h := drain_exits (.work .kinds) S8
    have hlen : (S8 (.work .kinds)).length = w := by
      rw [hS8kinds, List.length_map, allNoneScanKinds_length]
    rw [hlen] at h
    change (drain (.work .kinds)).Exits S8 (2 * w + 1) (setW S8 .kinds [])
    exact h

  have hS0kinds : S0 (.work .kinds) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .kinds)
      (by decide) (by decide) (by decide)
    rw [hS] at hkinds
    exact h.symm.trans hkinds
  have hS0localRows : S0 (.work .localRows) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .localRows)
      (by decide) (by decide) (by decide)
    rw [hS] at hlocalRows
    exact h.symm.trans hlocalRows
  have hS0rowCopy : S0 (.work .rowCopy) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .rowCopy)
      (by decide) (by decide) (by decide)
    rw [hS] at hrowCopy
    exact h.symm.trans hrowCopy
  have hS0bits : S0 (.work .bits) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .bits)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .bits)
    exact h.trans (hs.symm.trans hbits)
  have hS0bitsRev : S0 (.work .bitsRev) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .bitsRev)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .bitsRev)
    exact h.trans (hs.symm.trans hbitsRev)
  have hS0mixed : S0 (.work .mixedFlag) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .mixedFlag)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .mixedFlag)
    exact h.trans (hs.symm.trans hmixed)
  have hS0bitTemp : S0 (.work .bitTemp) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .bitTemp)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .bitTemp)
    exact h.trans (hs.symm.trans hbitTemp)
  have hS0macro : S0 (.work .macroCols) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .macroCols)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .macroCols)
    exact h.trans (hs.symm.trans hmacro)
  have hS0scratch : S0 (.work .scratch) = [] := by
    have h := formulaLoopState_other family formula i.val S0 (.work .scratch)
      (by decide) (by decide) (by decide)
    have hs := congrFun hS (.work .scratch)
    exact h.trans (hs.symm.trans hscratch)
  have hPgen : ∀ q : MachineStack,
      q ≠ .work .formula → q ≠ .work .blockRows → q ≠ .work .rev →
        q ≠ .work .bits → q ≠ .work .bitsRev → q ≠ .work .mixedFlag →
        q ≠ .work .bitTemp → q ≠ .work .kinds → q ≠ .work .macroCols →
        q ≠ .work .scratch → P q = S0 q := by
    intro q hqf hqr hqv hqb hqbr hqm hqbt hqk hqmc hqs
    refine (clausePreparedState_other formula i S1 q hqf hqb hqbr hqm hqbt
      hqk hqmc hqs).trans ?_
    have hS1q : S1 q = S q := by
      change Function.update S (.work .blockRows) _ q = S q
      rw [Function.update_of_ne hqr]
    rw [hS1q]
    have hsq : S q = formulaLoopState family formula i.val S0 q := congrFun hS q
    rw [hsq]
    exact formulaLoopState_other family formula i.val S0 q hqf hqr hqv
  have hPother : ∀ q : MachineStack,
      q ≠ .work .formula → q ≠ .work .blockRows → q ≠ .work .rev →
        q ≠ .work .kinds → q ≠ .work .localRows → q ≠ .work .rowCopy →
        P q = S0 q := by
    intro q hqf hqr hqv hqk hql hqrc
    have hbitsW : ∀ w : WorkName, w ≠ .formula → w ≠ .blockRows → w ≠ .rev →
        w ≠ .bits → w ≠ .bitsRev → w ≠ .mixedFlag → w ≠ .bitTemp →
        w ≠ .kinds → w ≠ .macroCols → w ≠ .scratch →
        P (.work w) = S0 (.work w) := by
      intro w hf hb hv hbits hbr hm hbt hk hmc hs
      exact hPgen (.work w) (work_ne hf) (work_ne hb) (work_ne hv)
        (work_ne hbits) (work_ne hbr) (work_ne hm) (work_ne hbt)
        (work_ne hk) (work_ne hmc) (work_ne hs)
    cases q with
    | input =>
        exact hPgen .input (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
    | output =>
        exact hPgen .output (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)
    | work w =>
        by_cases hf : w = .formula
        · subst hf; exact (hqf rfl).elim
        by_cases hb : w = .blockRows
        · subst hb; exact (hqr rfl).elim
        by_cases hv : w = .rev
        · subst hv; exact (hqv rfl).elim
        by_cases hk : w = .kinds
        · subst hk; exact (hqk rfl).elim
        by_cases hl : w = .localRows
        · subst hl; exact (hql rfl).elim
        by_cases hrc : w = .rowCopy
        · subst hrc; exact (hqrc rfl).elim
        cases w with
        | bits => exact (clausePreparedState_bits formula i S1).trans hS0bits.symm
        | bitsRev => exact (clausePreparedState_bitsRev formula i S1).trans hS0bitsRev.symm
        | mixedFlag => exact (clausePreparedState_mixedFlag formula i S1).trans hS0mixed.symm
        | bitTemp => exact (clausePreparedState_bitTemp formula i S1).trans hS0bitTemp.symm
        | macroCols => exact (clausePreparedState_macroCols formula i S1).trans hS0macro.symm
        | scratch => exact (clausePreparedState_scratch formula i S1).trans hS0scratch.symm
        | _ =>
            exact hbitsW _ hf hb hv (by decide) (by decide) (by decide) (by decide)
              hk (by decide) (by decide)

  have hPprev : P (.work .rev) =
      (workTokens
        ((List.ofFn fun j : Fin formula.length =>
          emittedClausePanel family formula j).take i.val).flatten).reverse ++
        S0 (.work .rev) := by
    rw [hPrev, hrevS]
  let panelTail := seq (emitMacroRow family)
      (seq (emitGapRow family)
        (seq (drain (.work .kinds))
          (seq buildAllNoneKinds
            (seq (emitMacroRow family)
              (seq (emitTrailingGapIfMore family) (drain (.work .kinds)))))))
  have ht : panelTail.Exits P _ S9 :=
    seq_exits (emitMacroRow family) _
      h3
      (seq_exits (emitGapRow family) _
        h4
        (seq_exits (drain (.work .kinds)) _
          h5
          (seq_exits buildAllNoneKinds _
            h6
            (seq_exits (emitMacroRow family) _
              h7
              (seq_exits (emitTrailingGapIfMore family) (drain (.work .kinds))
                h8' h9)))))
  have hcomb := seq_exits (popOne (.work .blockRows)) (seq prepareClauseKinds panelTail)
    hp' (seq_exits prepareClauseKinds panelTail hprepCP ht)
  have hfinalEq : S9 = formulaLoopState family formula (i.val + 1) S0 :=
    clauseFinalState_eq family formula i S0 P S3 S4 S5 S6 S7 S8 S9
      hPformula hPblockRows hPprev
      hS0kinds hS0localRows hS0rowCopy
      hPbits hPbitsRev hPmixed hPbitTemp hPmacro hPscratch
      hS0bits hS0bitsRev hS0mixed hS0bitTemp hS0macro hS0scratch
      hPother (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl)
  rw [hfinalEq] at hcomb
  have hcostEq :
      1 + ((let width := formulaUnarySize formula + 1
           let clause := formula[i.val]
           let bs := bitsOfClause width clause
           if hasMixedPolarity clause = true then
             24 * width + parseClauseCost clause + 18 +
               2 * (bs.flatMap bitMixedMarker).length
           else
             13 * width + parseClauseCost clause + 9) +
        (rowCost + ((7 * w + 4) + ((2 * w + 1) +
          ((7 * width + 4) + (rowCost +
            ((if i.val + 1 < formula.length then 7 * w + 5 else 2) +
              (2 * w + 1)))))))) =
      clausePanelCost family formula i := by
    unfold clausePanelCost
    dsimp [width, rowCost, w]
    omega
  unfold clausePanel
  rw [← hcostEq]
  exact hcomb


/-! ## Outer loop over the clauses and cleanup -/

private theorem pushWork_none (dst : WorkName) (S : RStacks) :
    (pushWork dst []).Exits S 1 S := by
  simpa using pushWork_exits dst ([] : List WorkSymbol) S

private theorem drain_empty (w : WorkName) (S : RStacks)
    (h : S (.work w) = []) :
    (drain (.work w)).Exits S 1 S := by
  have hd := drain_exits (.work w) S
  have hupd : Function.update S (.work w) [] = S := by
    funext q
    by_cases hq : q = .work w
    · subst hq; simp [h]
    · rw [Function.update_of_ne hq]
  have hlen : (S (.work w)).length = 0 := by rw [h]; rfl
  rw [hlen, hupd] at hd
  norm_num at hd
  exact hd

private theorem popOne_exits_of_cons {k : MachineStack} {a : MachineAlphabet k} {rest : List (MachineAlphabet k)}
    (S : RStacks) (h : S k = a :: rest) :
    (popOne k).Exits S 1 (Function.update S k rest) := by
  simpa [h] using popOne_exits k S

private def loopState (family : ScanBlockFamily) (formula : Formula ℕ)
    (S0 : RStacks) (k : ℕ) : RStacks :=
  formulaLoopState family formula k S0

private theorem formulaLoopState_step (family : ScanBlockFamily) (formula : Formula ℕ)
    (S0 : RStacks) (i : Fin formula.length) :
    loopState family formula S0 i.val =
      formulaLoopState family formula i.val S0 := rfl

private theorem clausePanel_exits_public (family : ScanBlockFamily)
    (formula : Formula ℕ) (i : Fin formula.length) (S : RStacks)
    (S0 : RStacks) (hS : S = formulaLoopState family formula i.val S0)
    (hkinds : S (.work .kinds) = [])
    (hbits : S (.work .bits) = [])
    (hbitsRev : S (.work .bitsRev) = [])
    (hmixed : S (.work .mixedFlag) = [])
    (hbitTemp : S (.work .bitTemp) = [])
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = [])
    (hrowCopy : S (.work .rowCopy) = [])
    (hlocalRows : S (.work .localRows) = [])
    (hblock : S (.work .blockCols) = marks (formulaUnarySize formula + 1)) :
    (clausePanel family).Exits S (clausePanelCost family formula i)
      (formulaLoopState family formula (i.val + 1) S0) :=
  clausePanel_exits family formula i S S0 hS hkinds hbits hbitsRev hmixed
    hbitTemp hmacro hscratch hrowCopy hlocalRows hblock

private theorem formulaLoopState_zero (family : ScanBlockFamily) (formula : Formula ℕ)
    (S0 : RStacks) :
    formulaLoopState family formula 0 S0 =
      setW (setW (setW S0 .formula ((encode formula).map symToWork))
        .blockRows (marks formula.length)) .rev (S0 (.work .rev)) := by
  unfold formulaLoopState
  simp [List.take_zero, workTokens]

theorem formulaCellEmitter_exits (family : ScanBlockFamily)
    (formula : Formula ℕ) (S0 : RStacks)
    (hkinds : S0 (.work .kinds) = [])
    (hbits : S0 (.work .bits) = [])
    (hbitsRev : S0 (.work .bitsRev) = [])
    (hmixed : S0 (.work .mixedFlag) = [])
    (hbitTemp : S0 (.work .bitTemp) = [])
    (hmacro : S0 (.work .macroCols) = [])
    (hscratch : S0 (.work .scratch) = [])
    (hrowCopy : S0 (.work .rowCopy) = [])
    (hlocalRows : S0 (.work .localRows) = [])
    (hblock : S0 (.work .blockCols) = marks (formulaUnarySize formula + 1))
    (hblockRows : S0 (.work .blockRows) = marks formula.length)
    (hformula : S0 (.work .formula) = (encode formula).map symToWork) :
    (formulaCellEmitter family).Exits
      (formulaLoopState family formula 0 S0)
      (loopSteps (fun i : ℕ => if h : i < formula.length then
        clausePanelCost family formula ⟨i, h⟩ else 0) formula.length)
      (formulaLoopState family formula formula.length S0) := by
  let Sseq : ℕ → RStacks := fun i => formulaLoopState family formula i S0
  change (formulaCellEmitter family).Exits
    (formulaLoopState family formula 0 S0)
    (loopSteps (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0) formula.length)
    (formulaLoopState family formula formula.length S0)
  have hrowMarks : ∀ i, (Sseq i) (.work .blockRows) = marks (formula.length - i) := by
    intro i
    exact formulaLoopState_blockRows family formula i S0
  have hbody : ∀ i < formula.length,
      (clausePanel family).Exits (Sseq i)
        (if h : i < formula.length then clausePanelCost family formula ⟨i, h⟩ else 0)
        (Sseq (i + 1)) := by
    intro i hi
    let i' : Fin formula.length := ⟨i, hi⟩
    rw [dif_pos hi]
    have hS : Sseq i = formulaLoopState family formula i' S0 := rfl
    have hk := formulaLoopState_other family formula i S0 (.work .kinds)
      (by decide) (by decide) (by decide)
    have hb := formulaLoopState_other family formula i S0 (.work .bits)
      (by decide) (by decide) (by decide)
    have hbr := formulaLoopState_other family formula i S0 (.work .bitsRev)
      (by decide) (by decide) (by decide)
    have hm := formulaLoopState_other family formula i S0 (.work .mixedFlag)
      (by decide) (by decide) (by decide)
    have hbt := formulaLoopState_other family formula i S0 (.work .bitTemp)
      (by decide) (by decide) (by decide)
    have hmc := formulaLoopState_other family formula i S0 (.work .macroCols)
      (by decide) (by decide) (by decide)
    have hs := formulaLoopState_other family formula i S0 (.work .scratch)
      (by decide) (by decide) (by decide)
    have hrc := formulaLoopState_other family formula i S0 (.work .rowCopy)
      (by decide) (by decide) (by decide)
    have hlr := formulaLoopState_other family formula i S0 (.work .localRows)
      (by decide) (by decide) (by decide)
    have hbc := formulaLoopState_other family formula i S0 (.work .blockCols)
      (by decide) (by decide) (by decide)
    have hbrs := hrowMarks i
    have hcs : (Sseq i) (.work .kinds) = [] := by
      change formulaLoopState family formula i S0 (.work .kinds) = []
      rw [hk]; exact hkinds
    have hbs : (Sseq i) (.work .bits) = [] := by
      change formulaLoopState family formula i S0 (.work .bits) = []
      rw [hb]; exact hbits
    have hbrs' : (Sseq i) (.work .bitsRev) = [] := by
      change formulaLoopState family formula i S0 (.work .bitsRev) = []
      rw [hbr]; exact hbitsRev
    have hms : (Sseq i) (.work .mixedFlag) = [] := by
      change formulaLoopState family formula i S0 (.work .mixedFlag) = []
      rw [hm]; exact hmixed
    have hbts : (Sseq i) (.work .bitTemp) = [] := by
      change formulaLoopState family formula i S0 (.work .bitTemp) = []
      rw [hbt]; exact hbitTemp
    have hmcs : (Sseq i) (.work .macroCols) = [] := by
      change formulaLoopState family formula i S0 (.work .macroCols) = []
      rw [hmc]; exact hmacro
    have hss : (Sseq i) (.work .scratch) = [] := by
      change formulaLoopState family formula i S0 (.work .scratch) = []
      rw [hs]; exact hscratch
    have hrcs : (Sseq i) (.work .rowCopy) = [] := by
      change formulaLoopState family formula i S0 (.work .rowCopy) = []
      rw [hrc]; exact hrowCopy
    have hlrs : (Sseq i) (.work .localRows) = [] := by
      change formulaLoopState family formula i S0 (.work .localRows) = []
      rw [hlr]; exact hlocalRows
    have hbcs : (Sseq i) (.work .blockCols) = marks (formulaUnarySize formula + 1) := by
      change formulaLoopState family formula i S0 (.work .blockCols) = _
      rw [hbc]; exact hblock
    have hbrow : (Sseq i) (.work .blockRows) = marks (formula.length - i) := by
      simpa [Sseq, i'] using hbrs
    have hneRows : (Sseq i) (.work .blockRows) ≠ [] := by
      rw [hbrow]
      intro h
      have hlen := congrArg List.length h
      simp [marks] at hlen
      omega
    exact clausePanel_exits family formula i' (Sseq i) S0 hS hcs hbs hbrs' hms hbts hmcs
      hss hrcs hlrs hbcs
  have hne : ∀ i < formula.length, Sseq i (.work .blockRows) ≠ [] := by
    intro i hi
    rw [hrowMarks]
    intro h
    have hlen := congrArg List.length h
    simp [marks] at hlen
    omega
  have hempty : Sseq formula.length (.work .blockRows) = [] := by
    rw [hrowMarks]
    simp [marks]
  have hloop := loop_exits (.work .blockRows) (clausePanel family) formula.length
    Sseq (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0)
    (fun i hi => by
      exact hbody i hi)
    hne hempty
  have hstart : Sseq 0 = formulaLoopState family formula 0 S0 := rfl
  rw [hstart] at hloop
  simpa [formulaCellEmitter] using hloop


/-! ## Finishing the header state: drain fine-row, fine-column, and block-column counters -/

def formulaCleanup : RRoutine :=
  seq (drain (.work .fineRows))
    (seq (drain (.work .fineCols)) (drain (.work .blockCols)))

def formulaCleanupCost (formula : Formula ℕ) : ℕ :=
  (2 * (1344 * formula.length - 1) + 1) +
    ((2 * (1344 * (formulaUnarySize formula + 1) + 2015) + 1) +
      (2 * (formulaUnarySize formula + 1) + 1))

theorem formulaCleanup_exits_general (formula : Formula ℕ) (S : RStacks)
    (hfineRows : S (.work .fineRows) = marks (1344 * formula.length - 1))
    (hfineCols : S (.work .fineCols) =
      marks (1344 * (formulaUnarySize formula + 1) + 2015))
    (hblockCols : S (.work .blockCols) = marks (formulaUnarySize formula + 1)) :
    formulaCleanup.Exits S (formulaCleanupCost formula)
      (Function.update
        (Function.update
          (Function.update S (.work .fineRows) [])
          (.work .fineCols) [])
        (.work .blockCols) []) := by
  let S1 := setW S .fineRows []
  let S2 := setW S1 .fineCols []
  have h1 := drain_exits (.work .fineRows) S
  have h2 := drain_exits (.work .fineCols) S1
  have h3 := drain_exits (.work .blockCols) S2
  have hlen1 : (S (.work .fineRows)).length = 1344 * formula.length - 1 := by
    rw [hfineRows, marks_length]
  have hS1fc : S1 (.work .fineCols) = S (.work .fineCols) :=
    setW_apply_of_ne S .fineRows [] (.work .fineCols) (work_ne (by decide))
  have hlen2 : (S1 (.work .fineCols)).length =
      1344 * (formulaUnarySize formula + 1) + 2015 := by
    rw [hS1fc, hfineCols, marks_length]
  have hS2bc : S2 (.work .blockCols) = S (.work .blockCols) := by
    rw [show S2 = setW S1 .fineCols [] from rfl]
    rw [setW_apply_of_ne S1 .fineCols [] (.work .blockCols) (work_ne (by decide))]
    exact setW_apply_of_ne S .fineRows [] (.work .blockCols) (work_ne (by decide))
  have hlen3 : (S2 (.work .blockCols)).length = formulaUnarySize formula + 1 := by
    rw [hS2bc, hblockCols, marks_length]
  rw [hlen1] at h1
  rw [hlen2] at h2
  rw [hlen3] at h3
  have hcomb := seq_exits _ _ h1 (seq_exits _ _ h2 h3)
  simpa [formulaCleanup, formulaCleanupCost, S1, S2, setW, Nat.add_assoc] using hcomb

theorem formulaCleanup_exits (formula : Formula ℕ) :
    formulaCleanup.Exits (headeredState (encode formula))
      (formulaCleanupCost formula)
      (Function.update
        (Function.update
          (Function.update (headeredState (encode formula)) (.work .fineRows) [])
          (.work .fineCols) [])
        (.work .blockCols) []) := by
  apply formulaCleanup_exits_general formula (headeredState (encode formula))
  · simp [headeredState, countEnds_encode]
  · simp [headeredState, formulaUnarySize]
  · simp [headeredState, formulaUnarySize]
