import Proof.MinesweeperGridBlockCompiler

namespace MinesweeperGrid

open LeanNPHardness.CNF

/-!
# Equivalence between the spaced block layout and CNF scan semantics

Each logical scan cell is separated from its neighbors by an identity block.
The two shared-gap complements therefore cancel between scan cells.  A
dedicated start anchor fixes the initial state to `false`, and a dedicated
acceptance anchor forces the final state to `true`.  Tautological clauses are
removed beforehand so each column update is one of identity, `x`, or `!x`.
-/

theorem scanBlockStride_pos : 0 < scanBlockStride := by
  decide

theorem stride_mul_lt {rows : Nat} (br : Fin rows) (lr : Fin scanBlockStride) :
    br.val * scanBlockStride + lr.val < scanBlockStride * rows := by
  nlinarith [br.isLt, lr.isLt, scanBlockStride_pos]

theorem stride_mul_add_div {a n : Nat} (hn : n < scanBlockStride) :
    (a * scanBlockStride + n) / scanBlockStride = a := by
  rw [Nat.mul_comm a scanBlockStride, Nat.mul_add_div (by decide : 0 < scanBlockStride)]
  simp [Nat.div_eq_of_lt hn]

theorem stride_mul_add_mod {a n : Nat} :
    (a * scanBlockStride + n) % scanBlockStride = n % scanBlockStride := by
  rw [Nat.mul_comm a scanBlockStride, Nat.mul_add_mod]

def macroRowCell {rows : Nat} (br : Fin rows) (lr : Fin scanBlockStride) :
    Fin (scanBlockStride * rows) :=
  ⟨br.val * scanBlockStride + lr.val, stride_mul_lt br lr⟩

def macroColCell {cols : Nat} (bc : Fin cols) (lc : Fin scanBlockStride) :
    Fin (scanBlockStride * cols) :=
  ⟨bc.val * scanBlockStride + lc.val, stride_mul_lt bc lc⟩

@[simp] theorem blockRowOf_macroRowCell {rows : Nat} (br : Fin rows)
    (lr : Fin scanBlockStride) :
    ScanBlockFamily.blockRowOf (macroRowCell br lr) = br := by
  apply Fin.ext
  simp only [ScanBlockFamily.blockRowOf, macroRowCell, stride_mul_add_div lr.isLt]

@[simp] theorem localRow_macroRowCell {rows : Nat} (br : Fin rows)
    (lr : Fin scanBlockStride) :
    ScanBlockFamily.localRow (macroRowCell br lr) = lr := by
  apply Fin.ext
  simp only [ScanBlockFamily.localRow, macroRowCell, stride_mul_add_mod, Nat.mod_eq_of_lt lr.isLt]

@[simp] theorem blockColOf_macroColCell {cols : Nat} (bc : Fin cols)
    (lc : Fin scanBlockStride) :
    ScanBlockFamily.blockColOf (macroColCell bc lc) = bc := by
  apply Fin.ext
  simp only [ScanBlockFamily.blockColOf, macroColCell, stride_mul_add_div lc.isLt]

@[simp] theorem localCol_macroColCell {cols : Nat} (bc : Fin cols)
    (lc : Fin scanBlockStride) :
    ScanBlockFamily.localCol (macroColCell bc lc) = lc := by
  apply Fin.ext
  simp only [ScanBlockFamily.localCol, macroColCell, stride_mul_add_mod, Nat.mod_eq_of_lt lc.isLt]

@[simp] theorem flatten_tile_at {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols)
    (lr lc : Fin scanBlockStride) :
    (family.flatten kindAt).tile (macroRowCell br lr) (macroColCell bc lc) =
      (family.block (kindAt br bc)).grid.tile lr lc := by
  simp [ScanBlockFamily.flatten, blockRowOf_macroRowCell, blockColOf_macroColCell,
    localRow_macroRowCell, localCol_macroColCell]

/-- Restricting a satisfying flattened assignment to one macro block gives a
satisfying assignment of that block's primitive grid. -/
theorem flatten_restrict_satisfies {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (br : Fin rows) (bc : Fin cols) :
    (family.block (kindAt br bc)).grid.Satisfies
      (fun lr lc => bits (macroRowCell br lr) (macroColCell bc lc)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lr lc
    have hlocal := hsat.1 (macroRowCell br lr) (macroColCell bc lc)
    simpa [Grid.LocalOK, flatten_tile_at] using hlocal
  · intro lr lc ld hcd
    have hstep : (macroColCell bc lc).val + 1 = (macroColCell bc ld).val := by
      dsimp [macroColCell]
      omega
    have hgap := hsat.2.1 (macroRowCell br lr)
      (macroColCell bc lc) (macroColCell bc ld) hstep
    simpa only [flatten_tile_at]
      using hgap
  · intro lr ls c hlr
    have hstep : (macroRowCell br lr).val + 1 = (macroRowCell br ls).val := by
      dsimp [macroRowCell]
      omega
    have hgap := hsat.2.2 (macroRowCell br lr) (macroRowCell br ls)
      (macroColCell bc c) hstep
    simpa only [flatten_tile_at]
      using hgap

/-- The four raw boundary bits of macro block `(br, bc)` inside a flattened
assignment. -/
def flattenBoundaryPorts {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    (bits : PortAssignment (family.flatten kindAt))
    (br : Fin rows) (bc : Fin cols) : Ports :=
  { top := (bits (macroRowCell br blockTopRow) (macroColCell bc blockMidCol)).top
    right := (bits (macroRowCell br blockMidRow) (macroColCell bc blockRightCol)).right
    bottom := (bits (macroRowCell br blockBottomRow) (macroColCell bc blockMidCol)).bottom
    left := (bits (macroRowCell br blockMidRow) (macroColCell bc blockLeftCol)).left }

theorem flatten_block_rel {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (br : Fin rows) (bc : Fin cols) :
    (kindAt br bc).Rel
      (flattenBoundaryPorts kindAt bits br bc).top
      (flattenBoundaryPorts kindAt bits br bc).left
      (flattenBoundaryPorts kindAt bits br bc).bottom
      (flattenBoundaryPorts kindAt bits br bc).right := by
  have hlocal := flatten_restrict_satisfies kindAt hsat br bc
  have hs := (family.block (kindAt br bc)).boundary_iff
    (flattenBoundaryPorts kindAt bits br bc).top
    (flattenBoundaryPorts kindAt bits br bc).left
    (flattenBoundaryPorts kindAt bits br bc).bottom
    (flattenBoundaryPorts kindAt bits br bc).right
  have hblockrel := hs.mp
    ⟨fun lr lc => bits (macroRowCell br lr) (macroColCell bc lc),
      hlocal,
      by simp [flattenBoundaryPorts, BlockBoundaryBits, blockTopRow, blockMidCol],
      by simp [flattenBoundaryPorts, BlockBoundaryBits, blockMidRow, blockRightCol],
      by simp [flattenBoundaryPorts, BlockBoundaryBits, blockBottomRow, blockMidCol],
      by simp [flattenBoundaryPorts, BlockBoundaryBits, blockMidRow, blockLeftCol]⟩
  have hkind := family.kind_eq (kindAt br bc)
  simpa [hkind] using hblockrel

/-- Adjacent macro blocks exchange complementary right/left port bits. -/
theorem flatten_hgap_boundary {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (br : Fin rows) (bc bc' : Fin cols) (hbc : bc.val + 1 = bc'.val) :
    ExactlyOne
      (flattenBoundaryPorts kindAt bits br bc).right
      (flattenBoundaryPorts kindAt bits br bc').left := by
  have hstep :
      (macroColCell bc blockRightCol).val + 1 =
        (macroColCell bc' blockLeftCol).val := by
    dsimp [macroColCell, blockRightCol, blockLeftCol, scanBlockLast, scanBlockStride]
    omega
  have hgap := hsat.2.1 (macroRowCell br blockMidRow)
    (macroColCell bc blockRightCol) (macroColCell bc' blockLeftCol) hstep
  have hActiveLeft : ((family.flatten kindAt).tile
      (macroRowCell br blockMidRow) (macroColCell bc blockRightCol)).active .right = true := by
    rw [flatten_tile_at]
    rcases (family.block (kindAt br bc)).outer_ports_only with
      ⟨_, hright, _, _, _, _, _, _⟩
    exact hright
  have hgapBits := hgap.2 hActiveLeft
  simpa [flattenBoundaryPorts] using hgapBits

/-- Adjacent macro blocks exchange complementary bottom/top port bits. -/
theorem flatten_vgap_boundary {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (br br' : Fin rows) (bc : Fin cols) (hbr : br.val + 1 = br'.val) :
    ExactlyOne
      (flattenBoundaryPorts kindAt bits br bc).bottom
      (flattenBoundaryPorts kindAt bits br' bc).top := by
  have hstep :
      (macroRowCell br blockBottomRow).val + 1 =
        (macroRowCell br' blockTopRow).val := by
    dsimp [macroRowCell, blockBottomRow, blockTopRow, scanBlockLast, scanBlockStride]
    omega
  have hgap := hsat.2.2
    (macroRowCell br blockBottomRow) (macroRowCell br' blockTopRow)
    (macroColCell bc blockMidCol) hstep
  have hActiveBottom : ((family.flatten kindAt).tile
      (macroRowCell br blockBottomRow) (macroColCell bc blockMidCol)).active .bottom = true := by
    rw [flatten_tile_at]
    rcases (family.block (kindAt br bc)).outer_ports_only with
      ⟨_, _, hbottom, _, _, _, _, _⟩
    exact hbottom
  have hgapBits := hgap.2 hActiveBottom
  simpa [flattenBoundaryPorts] using hgapBits

theorem bool_eq_not_of_exactlyOne {a b : Bool} (h : ExactlyOne a b) : b = !a := by
  cases a <;> cases b <;> simp [ExactlyOne] at h ⊢

theorem bool_eq_of_exactlyOne {a b : Bool} (h : ExactlyOne a b) : a = !b := by
  cases a <;> cases b <;> simp [ExactlyOne] at h ⊢

def macroClauseRow (formula : Formula ℕ) (i : Fin formula.length) :
    Fin (scanMacroRows formula) :=
  ⟨2 * i.val, by unfold scanMacroRows; omega⟩

def macroVarCol (formula : Formula ℕ)
    (j : Fin (formulaUnarySize formula + 1)) :
    Fin (scanMacroCols formula) :=
  ⟨2 * (j.val + 1), by unfold scanMacroCols; omega⟩

def macroLastCol (formula : Formula ℕ) :
    Fin (scanMacroCols formula) :=
  ⟨scanMacroCols formula - 1, by unfold scanMacroCols; omega⟩

@[simp] theorem macroClauseRow_val (formula : Formula ℕ)
    (i : Fin formula.length) :
    (macroClauseRow formula i).val = 2 * i.val := rfl

@[simp] theorem macroVarCol_val (formula : Formula ℕ)
    (j : Fin (formulaUnarySize formula + 1)) :
    (macroVarCol formula j).val = 2 * (j.val + 1) := rfl

@[simp] theorem macroLastCol_val (formula : Formula ℕ) :
    (macroLastCol formula).val = scanMacroCols formula - 1 := rfl

theorem formulaScanKinds_anchorFalse (formula : Formula ℕ)
    (i : Fin formula.length) :
    formulaScanKinds formula (macroClauseRow formula i) ⟨0, by
      unfold scanMacroCols
      omega⟩ = .anchorFalse := by
  simp [formulaScanKinds, macroClauseRow, scanMacroRows, scanMacroCols]

theorem formulaScanKinds_scan (formula : Formula ℕ)
    (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    formulaScanKinds formula (macroClauseRow formula i) (macroVarCol formula j) =
      if hasMixedPolarity (formula.getD i.val []) = true then .none
      else scanKindAt (formula.getD i.val []) j.val := by
  have hjlast :
      2 * (j.val + 1) ≠ 2 * (formulaUnarySize formula + 1) + 2 := by
    omega
  have hdiv : (macroVarCol formula j).val / 2 - 1 = j.val := by
    simp only [macroVarCol_val]
    omega
  simp [formulaScanKinds, macroClauseRow, macroVarCol, scanMacroRows,
    scanMacroCols, hjlast, hdiv]

theorem formulaScanKinds_last (formula : Formula ℕ) (i : Fin formula.length) :
    formulaScanKinds formula (macroClauseRow formula i) (macroLastCol formula) =
      if hasMixedPolarity (formula.getD i.val []) = true then .none
      else .anchorTrue := by
  have hlast : (macroLastCol formula).val = scanMacroCols formula - 1 := rfl
  simp [formulaScanKinds, macroClauseRow, macroLastCol, scanMacroRows,
    scanMacroCols, hlast]

theorem formulaScanKinds_odd_row (formula : Formula ℕ)
    {i : Fin (scanMacroRows formula)} (hi : i.val % 2 ≠ 0)
    (j : Fin (scanMacroCols formula)) :
    formulaScanKinds formula i j = .none := by
  simp [formulaScanKinds, hi]

theorem formulaScanKinds_odd_col (formula : Formula ℕ)
    {i : Fin (scanMacroRows formula)} (j : Fin (scanMacroCols formula))
    (hj : j.val % 2 ≠ 0) :
    formulaScanKinds formula i j = .none := by
  by_cases hi : i.val % 2 = 0
  · have hzero : j.val ≠ 0 := by omega
    have hlast : j.val ≠ scanMacroCols formula - 1 := by
      unfold scanMacroCols
      omega
    simp [formulaScanKinds, hi, hzero, hlast, hj]
  · simp [formulaScanKinds, hi]

theorem formulaScanKinds_start_spacer (formula : Formula ℕ)
    (i : Fin formula.length) :
    formulaScanKinds formula (macroClauseRow formula i) ⟨1, by unfold scanMacroCols; omega⟩ =
      .none := by
  apply formulaScanKinds_odd_col
  simp

theorem formulaScanKinds_scan_spacer (formula : Formula ℕ)
    (i : Fin formula.length) (j : Fin (formulaUnarySize formula + 1)) :
    formulaScanKinds formula (macroClauseRow formula i)
      ⟨2 * (j.val + 1) + 1, by unfold scanMacroCols; omega⟩ = .none := by
  apply formulaScanKinds_odd_col
  simp [Nat.add_mod]

theorem flatten_none_bridge_h {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (r : Fin rows) (c c1 c2 : Fin cols)
    (h1 : c.val + 1 = c1.val) (h2 : c1.val + 1 = c2.val)
    (hnone : kindAt r c1 = .none) :
    (flattenBoundaryPorts kindAt bits r c2).left =
      (flattenBoundaryPorts kindAt bits r c).right := by
  have hg1 := flatten_hgap_boundary kindAt hsat r c c1 h1
  have hg2 := flatten_hgap_boundary kindAt hsat r c1 c2 h2
  have hrel := flatten_block_rel kindAt hsat r c1
  rw [hnone, none_rel_iff] at hrel
  have hL1 : (flattenBoundaryPorts kindAt bits r c1).left =
      !(flattenBoundaryPorts kindAt bits r c).right :=
    bool_eq_not_of_exactlyOne hg1
  have hR1 : (flattenBoundaryPorts kindAt bits r c1).right =
      !(flattenBoundaryPorts kindAt bits r c2).left :=
    bool_eq_of_exactlyOne hg2
  cases hR : (flattenBoundaryPorts kindAt bits r c).right <;>
    cases hL : (flattenBoundaryPorts kindAt bits r c2).left <;>
    simp_all

theorem flatten_none_bridge_v {family : ScanBlockFamily} {rows cols : Nat}
    (kindAt : Fin rows → Fin cols → ScanKind)
    {bits : PortAssignment (family.flatten kindAt)}
    (hsat : (family.flatten kindAt).Satisfies bits)
    (r r1 r2 : Fin rows) (c : Fin cols)
    (h1 : r.val + 1 = r1.val) (h2 : r1.val + 1 = r2.val)
    (hnone : kindAt r1 c = .none) :
    (flattenBoundaryPorts kindAt bits r2 c).top =
      (flattenBoundaryPorts kindAt bits r c).bottom := by
  have hg1 := flatten_vgap_boundary kindAt hsat r r1 c h1
  have hg2 := flatten_vgap_boundary kindAt hsat r1 r2 c h2
  have hrel := flatten_block_rel kindAt hsat r1 c
  rw [hnone, none_rel_iff] at hrel
  have hT1 : (flattenBoundaryPorts kindAt bits r1 c).top =
      !(flattenBoundaryPorts kindAt bits r c).bottom :=
    bool_eq_not_of_exactlyOne hg1
  have hB1 : (flattenBoundaryPorts kindAt bits r1 c).bottom =
      !(flattenBoundaryPorts kindAt bits r2 c).top :=
    bool_eq_of_exactlyOne hg2
  cases hB : (flattenBoundaryPorts kindAt bits r c).bottom <;>
    cases hT : (flattenBoundaryPorts kindAt bits r2 c).top <;>
    simp_all

theorem columnEval_eq_of_pos_no_neg {clause : Clause ℕ} {j : Nat}
    {a : Nat → Bool}
    (hp : hasPositiveAt clause j = true)
    (hn : hasNegativeAt clause j = false) :
    columnEval clause j a = a j := by
  have hnegAll := List.any_eq_false.mp hn
  have hposAny := List.any_eq_true.mp hp
  unfold columnEval
  cases ha : a j
  · apply List.any_eq_false.mpr
    intro literal hmem
    cases literal with
    | positive v =>
        by_cases hv : v = j
        · simp_all [literalVar, Literal.var, Literal.eval]
        · simp_all [literalVar, Literal.var, Literal.eval]
    | negative v =>
        have hfalse := hnegAll (Literal.negative v) hmem
        by_cases hv : v = j
        · subst v
          simp [hasNegativeAt, literalVar, Literal.var] at hfalse
        · simp_all [literalVar, Literal.var, Literal.eval]
  · rw [List.any_eq_true]
    obtain ⟨literal, hmem, hflag⟩ := hposAny
    cases literal with
    | positive v =>
        simp only [literalVar, Literal.var, Bool.and_eq_true] at hflag
        have hv : v = j := of_decide_eq_true hflag.1
        refine ⟨Literal.positive v, hmem, ?_⟩
        simp [literalVar, Literal.var, Literal.eval, hv, ha]
    | negative v => simp at hflag

theorem columnEval_eq_of_neg_no_pos {clause : Clause ℕ} {j : Nat}
    {a : Nat → Bool}
    (hn : hasNegativeAt clause j = true)
    (hp : hasPositiveAt clause j = false) :
    columnEval clause j a = !(a j) := by
  have hposAll := List.any_eq_false.mp hp
  have hnegAny := List.any_eq_true.mp hn
  unfold columnEval
  cases ha : a j
  · show clause.any (fun literal => decide (literalVar literal = j) && Literal.eval a literal) = true
    rw [List.any_eq_true]
    obtain ⟨literal, hmem, hflag⟩ := hnegAny
    cases literal with
    | positive v => simp at hflag
    | negative v =>
        simp only [literalVar, Literal.var, Bool.and_eq_true] at hflag
        have hv : v = j := of_decide_eq_true hflag.1
        refine ⟨Literal.negative v, hmem, ?_⟩
        simp [literalVar, Literal.var, Literal.eval, hv, ha]
  · apply List.any_eq_false.mpr
    intro literal hmem
    cases literal with
    | positive v =>
        have hfalse := hposAll (Literal.positive v) hmem
        by_cases hv : v = j
        · subst v
          simp [hasPositiveAt, literalVar, Literal.var] at hfalse
        · simp_all [literalVar, Literal.var, Literal.eval]
    | negative v =>
        by_cases hv : v = j
        · simp_all [literalVar, Literal.var, Literal.eval]
        · simp_all [literalVar, Literal.var, Literal.eval]

theorem columnEval_eq_false_of_no_polarity {clause : Clause ℕ} {j : Nat}
    {a : Nat → Bool}
    (hp : hasPositiveAt clause j = false)
    (hn : hasNegativeAt clause j = false) :
    columnEval clause j a = false := by
  have hposAll := List.any_eq_false.mp hp
  have hnegAll := List.any_eq_false.mp hn
  unfold columnEval
  apply List.any_eq_false.mpr
  intro literal hmem
  cases literal with
  | positive v =>
      have hfalse := hposAll (Literal.positive v) hmem
      by_cases hv : v = j
      · subst v
        simp [hasPositiveAt, literalVar, Literal.var] at hfalse
      · simp_all [literalVar, Literal.var, Literal.eval]
  | negative v =>
      have hfalse := hnegAll (Literal.negative v) hmem
      by_cases hv : v = j
      · subst v
        simp [hasNegativeAt, literalVar, Literal.var] at hfalse
      · simp_all [literalVar, Literal.var, Literal.eval]

theorem hasNegativeAt_false_of_not_mixed {clause : Clause ℕ} {j : Nat}
    (hno : hasMixedPolarity clause = false)
    (hp : hasPositiveAt clause j = true) :
    hasNegativeAt clause j = false := by
  cases hn : hasNegativeAt clause j
  · rfl
  · obtain ⟨v, hvmem, hvj⟩ := exists_positive_of_hasPositiveAt hp
    subst j
    have htrue : hasMixedPolarity clause = true := by
      unfold hasMixedPolarity
      rw [List.any_eq_true]
      refine ⟨Literal.positive v, hvmem, ?_⟩
      exact hn
    simp_all

theorem hasPositiveAt_false_of_not_mixed {clause : Clause ℕ} {j : Nat}
    (hno : hasMixedPolarity clause = false)
    (hn : hasNegativeAt clause j = true) :
    hasPositiveAt clause j = false := by
  cases hp : hasPositiveAt clause j
  · rfl
  · obtain ⟨v, hvmem, hvj⟩ := exists_negative_of_hasNegativeAt hn
    subst j
    have htrue : hasMixedPolarity clause = true := by
      unfold hasMixedPolarity
      rw [List.any_eq_true]
      refine ⟨Literal.negative v, hvmem, ?_⟩
      exact hp
    simp_all

noncomputable def scanWitnessOfFlattened (family : ScanBlockFamily)
    (formula : Formula ℕ)
    (bits : PortAssignment (family.flatten (formulaScanKinds formula))) :
    ScanWitness formula where
  vars j :=
    if h : 0 < formula.length then
      (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula ⟨0, h⟩) (macroVarCol formula j)).top
    else false
  state i k :=
    if k.val = 0 then false
    else
      let j : Fin (formulaUnarySize formula + 1) :=
        ⟨k.val - 1, by have := k.isLt; omega⟩
      (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).right

theorem scanWitnessOfFlattened_state_zero (family : ScanBlockFamily)
    (formula : Formula ℕ)
    (bits : PortAssignment (family.flatten (formulaScanKinds formula)))
    (i : Fin formula.length) :
    (scanWitnessOfFlattened family formula bits).state i ⟨0, by omega⟩ = false := by
  simp [scanWitnessOfFlattened]

theorem scanWitnessOfFlattened_state_succ (family : ScanBlockFamily)
    (formula : Formula ℕ)
    (bits : PortAssignment (family.flatten (formulaScanKinds formula)))
    (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    (scanWitnessOfFlattened family formula bits).state i ⟨j.val + 1, by omega⟩ =
      (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).right := by
  have hne : j.val + 1 ≠ 0 := by omega
  have hfin : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ :
      Fin (formulaUnarySize formula + 1)) = j := by
    apply Fin.ext
    simp
  simp only [scanWitnessOfFlattened, hne, ↓reduceIte]
  rw [hfin]

theorem scanWitnessOfFlattened_assign (family : ScanBlockFamily)
    (formula : Formula ℕ)
    (bits : PortAssignment (family.flatten (formulaScanKinds formula)))
    (j : Fin (formulaUnarySize formula + 1)) :
    (scanWitnessOfFlattened family formula bits).assign j.val =
      (scanWitnessOfFlattened family formula bits).vars j := by
  simp [ScanWitness.assign, scanWitnessOfFlattened, j.isLt]

theorem flatten_var_bottom_eq_top {family : ScanBlockFamily}
    (formula : Formula ℕ)
    {bits : PortAssignment (family.flatten (formulaScanKinds formula))}
    (hsat : (family.flatten (formulaScanKinds formula)).Satisfies bits)
    (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).bottom =
      (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).top := by
  have hrel := flatten_block_rel (formulaScanKinds formula) hsat
    (macroClauseRow formula i) (macroVarCol formula j)
  rw [formulaScanKinds_scan] at hrel
  split_ifs at hrel with hmixed
  · rw [none_rel_iff] at hrel
    exact hrel.1
  · unfold scanKindAt at hrel
    split_ifs at hrel <;> simp_all [ScanKind.Rel]

theorem flatten_var_top_eq_zero {family : ScanBlockFamily}
    (formula : Formula ℕ)
    {bits : PortAssignment (family.flatten (formulaScanKinds formula))}
    (hsat : (family.flatten (formulaScanKinds formula)).Satisfies bits)
    (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).top =
      if h : 0 < formula.length then
        (flattenBoundaryPorts (formulaScanKinds formula) bits
          (macroClauseRow formula ⟨0, h⟩) (macroVarCol formula j)).top
      else false := by
  have hmain : ∀ n (hn : n < formula.length),
      (flattenBoundaryPorts (formulaScanKinds formula) bits
          (macroClauseRow formula ⟨n, hn⟩) (macroVarCol formula j)).top =
        if h : 0 < formula.length then
          (flattenBoundaryPorts (formulaScanKinds formula) bits
            (macroClauseRow formula ⟨0, h⟩) (macroVarCol formula j)).top
        else false := by
    intro n
    induction n with
    | zero =>
        intro hn
        rw [dif_pos hn]
    | succ n ih =>
        intro hn
        have hn0 : n < formula.length := by omega
        let r : Fin (scanMacroRows formula) := ⟨2 * n, by unfold scanMacroRows; omega⟩
        let r1 : Fin (scanMacroRows formula) := ⟨2 * n + 1, by unfold scanMacroRows; omega⟩
        let r2 : Fin (scanMacroRows formula) :=
          ⟨2 * (n + 1), by unfold scanMacroRows; omega⟩
        have hnone : formulaScanKinds formula r1 (macroVarCol formula j) = .none := by
          apply formulaScanKinds_odd_row
          simp [r1]
        have hbridge := flatten_none_bridge_v (formulaScanKinds formula) hsat
          r r1 r2 (macroVarCol formula j) (by simp [r, r1]) (by simp [r1, r2]; omega) hnone
        have hbottom : (flattenBoundaryPorts (formulaScanKinds formula) bits
            r (macroVarCol formula j)).bottom =
            (flattenBoundaryPorts (formulaScanKinds formula) bits
              r (macroVarCol formula j)).top := by
          simpa [r, macroClauseRow] using
            (flatten_var_bottom_eq_top formula hsat ⟨n, hn0⟩ j)
        have hstep : (flattenBoundaryPorts (formulaScanKinds formula) bits
            (macroClauseRow formula ⟨n + 1, hn⟩) (macroVarCol formula j)).top =
            (flattenBoundaryPorts (formulaScanKinds formula) bits
              (macroClauseRow formula ⟨n, hn0⟩) (macroVarCol formula j)).top := by
          have hr : r = macroClauseRow formula ⟨n, hn0⟩ := by
            apply Fin.ext
            simp [r, macroClauseRow]
          have hr2 : r2 = macroClauseRow formula ⟨n + 1, hn⟩ := by
            apply Fin.ext
            simp [r2, macroClauseRow]
          simpa [hr, hr2] using hbridge.trans hbottom
        rw [hstep, ih hn0]
  exact hmain i.val i.isLt

theorem flatten_left_scan_eq_state {family : ScanBlockFamily}
    (formula : Formula ℕ)
    {bits : PortAssignment (family.flatten (formulaScanKinds formula))}
    (hsat : (family.flatten (formulaScanKinds formula)).Satisfies bits)
    (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) :
    (scanWitnessOfFlattened family formula bits).state i ⟨j.val, by omega⟩ =
      (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula j)).left := by
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hjeq]
    rw [scanWitnessOfFlattened_state_zero]
    let c0 : Fin (scanMacroCols formula) := ⟨0, by unfold scanMacroCols; omega⟩
    let c1 : Fin (scanMacroCols formula) := ⟨1, by unfold scanMacroCols; omega⟩
    let c2 : Fin (scanMacroCols formula) := ⟨2, by unfold scanMacroCols; omega⟩
    have hc0 : macroVarCol formula ⟨0, by omega⟩ = c2 := by apply Fin.ext; simp [c2]
    have hbridge := flatten_none_bridge_h (formulaScanKinds formula) hsat
      (macroClauseRow formula i) c0 c1 c2 (by simp [c0, c1]) (by simp [c1, c2])
      (formulaScanKinds_start_spacer formula i)
    have hrel := flatten_block_rel (formulaScanKinds formula) hsat
      (macroClauseRow formula i) c0
    rw [formulaScanKinds_anchorFalse, anchorFalse_rel_iff] at hrel
    have hleft : (flattenBoundaryPorts (formulaScanKinds formula) bits
        (macroClauseRow formula i) (macroVarCol formula ⟨0, by omega⟩)).left = false := by
      rw [hc0]
      exact hbridge.trans hrel.2
    symm
    exact hleft
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
    let p : Fin (formulaUnarySize formula + 1) := ⟨j.val - 1, by omega⟩
    let c : Fin (scanMacroCols formula) := macroVarCol formula p
    let c1 : Fin (scanMacroCols formula) := ⟨2 * j.val + 1, by unfold scanMacroCols; omega⟩
    let c2 : Fin (scanMacroCols formula) := macroVarCol formula j
    have hcval : c.val = 2 * j.val := by
      simp [c, p, macroVarCol]
      omega
    have hc1 : c.val + 1 = c1.val := by simp [c1, hcval]
    have hc2 : c1.val + 1 = c2.val := by
      simp [c1, c2, macroVarCol]
      omega
    have hnone : formulaScanKinds formula (macroClauseRow formula i) c1 = .none := by
      apply formulaScanKinds_odd_col
      simp [c1, Nat.add_mod]
    have hbridge := flatten_none_bridge_h (formulaScanKinds formula) hsat
      (macroClauseRow formula i) c c1 c2 hc1 hc2 hnone
    have hstate : (scanWitnessOfFlattened family formula bits).state i ⟨j.val, by omega⟩ =
        (flattenBoundaryPorts (formulaScanKinds formula) bits
          (macroClauseRow formula i) c).right := by
      have hs := scanWitnessOfFlattened_state_succ family formula bits i p
      have hpval : p.val + 1 = j.val := by
        simp [p]
        omega
      have hfin : (⟨p.val + 1, by omega⟩ : Fin (formulaUnarySize formula + 2)) =
          ⟨j.val, by omega⟩ := by
        apply Fin.ext
        exact hpval
      rw [hfin] at hs
      exact hs
    rw [hstate]
    simpa [c2] using hbridge.symm

theorem scanWitnessOfFlattened_holds {family : ScanBlockFamily}
    (formula : Formula ℕ)
    {bits : PortAssignment (family.flatten (formulaScanKinds formula))}
    (hsat : (family.flatten (formulaScanKinds formula)).Satisfies bits) :
    (scanWitnessOfFlattened family formula bits).Holds := by
  intro i
  refine ⟨scanWitnessOfFlattened_state_zero family formula bits i, ?_⟩
  by_cases hmixed : hasMixedPolarity (formula.getD i.val []) = true
  · exact Or.inl hmixed
  · apply Or.inr
    constructor
    · let jmax : Fin (formulaUnarySize formula + 1) :=
        ⟨formulaUnarySize formula, by omega⟩
      let c : Fin (scanMacroCols formula) := macroVarCol formula jmax
      let c1 : Fin (scanMacroCols formula) :=
        ⟨2 * (formulaUnarySize formula + 1) + 1, by unfold scanMacroCols; omega⟩
      let c2 : Fin (scanMacroCols formula) := macroLastCol formula
      have hc1 : c.val + 1 = c1.val := by
        simp [c, c1, jmax, macroVarCol]
      have hc2 : c1.val + 1 = c2.val := by
        simp [c1, c2, macroLastCol, scanMacroCols]
      have hnone : formulaScanKinds formula (macroClauseRow formula i) c1 = .none := by
        simpa [c1, jmax] using formulaScanKinds_scan_spacer formula i jmax
      have hbridge := flatten_none_bridge_h (formulaScanKinds formula) hsat
        (macroClauseRow formula i) c c1 c2 hc1 hc2 hnone
      have hrel := flatten_block_rel (formulaScanKinds formula) hsat
        (macroClauseRow formula i) c2
      rw [formulaScanKinds_last] at hrel
      have hfalse : hasMixedPolarity (formula.getD i.val []) = false := by
        cases h : hasMixedPolarity (formula.getD i.val []) <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, anchorTrue_rel_iff] at hrel
      have hstate := scanWitnessOfFlattened_state_succ family formula bits i jmax
      have hfin : (⟨jmax.val + 1, by omega⟩ :
          Fin (formulaUnarySize formula + 2)) =
            ⟨formulaUnarySize formula + 1, by omega⟩ := by
        apply Fin.ext
        simp [jmax]
      rw [hfin] at hstate
      rw [hstate]
      rw [← hbridge]
      exact hrel.1
    · intro j
      let clause := formula.getD i.val []
      have hmixFalse : hasMixedPolarity clause = false := by
        by_cases h : hasMixedPolarity clause = true
        · exact False.elim (hmixed h)
        · cases hv : hasMixedPolarity clause <;> simp_all
      have hposlen : 0 < formula.length := by
        have := i.isLt
        omega
      have htop : (flattenBoundaryPorts (formulaScanKinds formula) bits
          (macroClauseRow formula i) (macroVarCol formula j)).top =
          (scanWitnessOfFlattened family formula bits).assign j.val := by
        rw [flatten_var_top_eq_zero formula hsat i j]
        rw [scanWitnessOfFlattened_assign]
        simp [scanWitnessOfFlattened, hposlen]
      have hleft := flatten_left_scan_eq_state formula hsat i j
      have hrel := flatten_block_rel (formulaScanKinds formula) hsat
        (macroClauseRow formula i) (macroVarCol formula j)
      rw [formulaScanKinds_scan, if_neg hmixed] at hrel
      unfold ScanWitness.UpdateHolds
      rw [scanWitnessOfFlattened_state_succ]
      by_cases hp : hasPositiveAt clause j.val = true
      · have hn : hasNegativeAt clause j.val = false :=
          hasNegativeAt_false_of_not_mixed hmixFalse hp
        have hkind : scanKindAt clause j.val = .positive := by
          simp [scanKindAt, hp]
        rw [hkind, positive_rel_iff] at hrel
        rw [hrel.2, ← hleft, htop]
        rw [columnEval_eq_of_pos_no_neg (a :=
          (scanWitnessOfFlattened family formula bits).assign) hp hn]
      · have hpFalse : hasPositiveAt clause j.val = false := by
          cases h : hasPositiveAt clause j.val <;> simp_all
        by_cases hn : hasNegativeAt clause j.val = true
        · have hp0 : hasPositiveAt clause j.val = false :=
            hasPositiveAt_false_of_not_mixed hmixFalse hn
          have hkind : scanKindAt clause j.val = .negative := by
            simp [scanKindAt, hp, hn]
          rw [hkind, negative_rel_iff] at hrel
          rw [hrel.2, ← hleft, htop]
          rw [columnEval_eq_of_neg_no_pos (a :=
            (scanWitnessOfFlattened family formula bits).assign) hn hp0]
        · have hnFalse : hasNegativeAt clause j.val = false := by
            cases h : hasNegativeAt clause j.val <;> simp_all
          have hkind : scanKindAt clause j.val = .none := by
            simp [scanKindAt, hp, hn]
          rw [hkind, none_rel_iff] at hrel
          rw [hrel.2, ← hleft]
          rw [columnEval_eq_false_of_no_polarity (a :=
            (scanWitnessOfFlattened family formula bits).assign) hpFalse hnFalse]
          simp

def witnessStateAt (formula : Formula ℕ) (w : ScanWitness formula)
    (i : Fin formula.length) (k : Nat) : Bool :=
  if h : k < formulaUnarySize formula + 2 then w.state i ⟨k, h⟩ else false

def witnessVarAt (formula : Formula ℕ) (w : ScanWitness formula) (k : Nat) : Bool :=
  if h : k < formulaUnarySize formula + 1 then w.vars ⟨k, h⟩ else false

def macroX (formula : Formula ℕ) (w : ScanWitness formula)
    (c : Fin (scanMacroCols formula)) : Bool :=
  if h : c.val % 2 = 0 ∧ 2 ≤ c.val ∧
      c.val ≤ 2 * (formulaUnarySize formula + 1) then
    witnessVarAt formula w (c.val / 2 - 1)
  else false

def logicalPorts (formula : Formula ℕ) (w : ScanWitness formula)
    (i : Fin formula.length) (c : Fin (scanMacroCols formula)) : Ports :=
  let mixed := hasMixedPolarity (formula.getD i.val [])
  let x := macroX formula w c
  if c.val = 0 then
    { top := x, right := false, bottom := x, left := false }
  else if c.val = scanMacroCols formula - 1 then
    let s := !mixed
    { top := x, right := s, bottom := x, left := s }
  else if c.val % 2 = 0 then
    if mixed then
      { top := x, right := false, bottom := x, left := false }
    else
      let k := c.val / 2
      let sL := witnessStateAt formula w i (k - 1)
      let sR := witnessStateAt formula w i k
      { top := x, right := sR, bottom := x, left := sL }
  else
    let k := c.val / 2
    let s := if mixed then true else !(witnessStateAt formula w i k)
    { top := x, right := s, bottom := x, left := s }

def macroPortsOfWitness (formula : Formula ℕ) (w : ScanWitness formula)
    (r : Fin (scanMacroRows formula)) (c : Fin (scanMacroCols formula)) : Ports :=
  if r.val % 2 = 0 then
    logicalPorts formula w
      ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩ c
  else
    let x := macroX formula w c
    let s := decide (c.val % 2 = 1)
    { top := !x, right := s, bottom := !x, left := s }

@[simp] theorem logicalPorts_top (formula : Formula ℕ) (w : ScanWitness formula)
    (i : Fin formula.length) (c : Fin (scanMacroCols formula)) :
    (logicalPorts formula w i c).top = macroX formula w c := by
  unfold logicalPorts
  dsimp only
  split_ifs <;> try rfl
  all_goals (split_ifs <;> rfl)

@[simp] theorem logicalPorts_bottom (formula : Formula ℕ) (w : ScanWitness formula)
    (i : Fin formula.length) (c : Fin (scanMacroCols formula)) :
    (logicalPorts formula w i c).bottom = macroX formula w c := by
  unfold logicalPorts
  dsimp only
  split_ifs <;> try rfl
  all_goals (split_ifs <;> rfl)

theorem exactlyOne_bool_not (b : Bool) : ExactlyOne b (!b) := by
  cases b <;> simp [ExactlyOne]

theorem exactlyOne_not_bool (b : Bool) : ExactlyOne (!b) b := by
  cases b <;> simp [ExactlyOne]

theorem macroPortsOfWitness_vgap (formula : Formula ℕ) (w : ScanWitness formula)
    (r r' : Fin (scanMacroRows formula)) (c : Fin (scanMacroCols formula))
    (hr : r.val + 1 = r'.val) :
    ExactlyOne (macroPortsOfWitness formula w r c).bottom
      (macroPortsOfWitness formula w r' c).top := by
  have hmod := Nat.mod_lt r.val (by decide : 0 < 2)
  by_cases hpar : r.val % 2 = 0
  · have hpar' : r'.val % 2 ≠ 0 := by omega
    simp only [macroPortsOfWitness, hpar, hpar', ↓reduceIte, logicalPorts_bottom,
      logicalPorts_top]
    exact exactlyOne_bool_not (macroX formula w c)
  · have hpar' : r'.val % 2 = 0 := by omega
    simp only [macroPortsOfWitness, hpar, hpar', ↓reduceIte, logicalPorts_bottom,
      logicalPorts_top]
    exact exactlyOne_not_bool (macroX formula w c)

theorem half_succ_of_even {n : Nat} (h : n % 2 = 0) :
    (n + 1) / 2 = n / 2 := by
  have h1 := Nat.div_add_mod n 2
  have h2 := Nat.div_add_mod (n + 1) 2
  omega

theorem half_succ_of_odd {n : Nat} (h : n % 2 = 1) :
    (n + 1) / 2 = n / 2 + 1 := by
  have h1 := Nat.div_add_mod n 2
  have h2 := Nat.div_add_mod (n + 1) 2
  omega

theorem half_two_mul_add_one (n : Nat) : (2 * n + 1) / 2 = n := by
  have h := Nat.div_add_mod (2 * n + 1) 2
  omega

theorem witnessStateAt_eq {formula : Formula ℕ} {w : ScanWitness formula}
    {i : Fin formula.length} {k : Nat} (hk : k < formulaUnarySize formula + 2) :
    witnessStateAt formula w i k = w.state i ⟨k, hk⟩ := by
  simp [witnessStateAt, hk]

theorem macroPortsOfWitness_hgap (formula : Formula ℕ) (w : ScanWitness formula)
    (hw : w.Holds) (r : Fin (scanMacroRows formula))
    (c d : Fin (scanMacroCols formula)) (hcd : c.val + 1 = d.val) :
    ExactlyOne (macroPortsOfWitness formula w r c).right
      (macroPortsOfWitness formula w r d).left := by
  have hmod := Nat.mod_lt c.val (by decide : 0 < 2)
  have hstep : d.val = c.val + 1 := hcd.symm
  by_cases hr : r.val % 2 = 0
  · let i : Fin formula.length :=
      ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩
    have hrow := hw i
    have hget : formula.getD i.val [] = formula[i.val] :=
      List.getD_eq_getElem formula [] i.isLt
    rw [hget] at hrow
    have hclt : c.val < 2 * (formulaUnarySize formula + 1) + 3 := by
      simpa [scanMacroCols] using c.isLt
    by_cases hc0 : c.val = 0
    · have hd1 : d.val = 1 := by omega
      have hd0 : d.val ≠ 0 := by omega
      have hdlast : d.val ≠ scanMacroCols formula - 1 := by
        unfold scanMacroCols
        omega
      have hdodd : d.val % 2 ≠ 0 := by omega
      have hddiv : d.val / 2 = 0 := by omega
      have hrc : (logicalPorts formula w i c).right = false := by
        simp [logicalPorts, hc0]
      have hld : (logicalPorts formula w i d).left = true := by
        by_cases hm : hasMixedPolarity formula[i.val] = true
        · simp [logicalPorts, hd0, hdlast, hdodd, hddiv, hm]
        · have hstate0 : witnessStateAt formula w i 0 = false := by
            rw [witnessStateAt_eq (by omega)]
            exact hrow.1
          simp [logicalPorts, hd0, hdlast, hdodd, hddiv, hm, hstate0]
      simp only [macroPortsOfWitness, hr, ↓reduceIte]
      rw [hrc, hld]
      simp [ExactlyOne]
    · by_cases hceven : c.val % 2 = 0
      · have hclast : c.val ≠ scanMacroCols formula - 1 := by
          have := d.isLt
          unfold scanMacroCols at *
          omega
        have hd0 : d.val ≠ 0 := by omega
        have hdlast : d.val ≠ scanMacroCols formula - 1 := by
          have := d.isLt
          unfold scanMacroCols at *
          omega
        have hdodd : d.val % 2 ≠ 0 := by omega
        have hddiv : d.val / 2 = c.val / 2 := by
          simpa [hstep] using half_succ_of_even hceven
        by_cases hm : hasMixedPolarity formula[i.val] = true
        · have hrc : (logicalPorts formula w i c).right = false := by
            simp [logicalPorts, hc0, hclast, hceven, hm]
          have hld : (logicalPorts formula w i d).left = true := by
            simp [logicalPorts, hd0, hdlast, hdodd, hddiv, hm]
          simp only [macroPortsOfWitness, hr, ↓reduceIte]
          rw [hrc, hld]
          simp [ExactlyOne]
        · have hrc : (logicalPorts formula w i c).right =
              witnessStateAt formula w i (c.val / 2) := by
            simp [logicalPorts, hc0, hclast, hceven, hm]
          have hld : (logicalPorts formula w i d).left =
              !(witnessStateAt formula w i (c.val / 2)) := by
            simp [logicalPorts, hd0, hdlast, hdodd, hddiv, hm]
          simp only [macroPortsOfWitness, hr, ↓reduceIte]
          rw [hrc, hld]
          exact exactlyOne_bool_not _
      · have hcodd : c.val % 2 = 1 := by omega
        have hdeven : d.val % 2 = 0 := by omega
        by_cases hdlast : d.val = scanMacroCols formula - 1
        · have hcval : c.val = 2 * (formulaUnarySize formula + 1) + 1 := by
            unfold scanMacroCols at hdlast
            omega
          have hclast : c.val ≠ scanMacroCols formula - 1 := by
            unfold scanMacroCols
            omega
          have hd0 : d.val ≠ 0 := by
            unfold scanMacroCols at hdlast
            omega
          have hcdiv : c.val / 2 = formulaUnarySize formula + 1 := by
            rw [hcval]
            exact half_two_mul_add_one _
          by_cases hm : hasMixedPolarity formula[i.val] = true
          · have hrc : (logicalPorts formula w i c).right = true := by
              simp [logicalPorts, hc0, hclast, hcodd, hcdiv, hm]
            have hld : (logicalPorts formula w i d).left = false := by
              simp [logicalPorts, scanMacroCols, hd0, hdlast, hm]
            simp only [macroPortsOfWitness, hr, ↓reduceIte]
            rw [hrc, hld]
            simp [ExactlyOne]
          · have hfinal : witnessStateAt formula w i (formulaUnarySize formula + 1) =
                true := by
              rcases hrow.2 with hmx | ⟨hfin, hupd⟩
              · exact False.elim (hm hmx)
              · rw [witnessStateAt_eq (by omega)]
                exact hfin
            have hrc : (logicalPorts formula w i c).right = false := by
              have hcdiv' : (2 * (formulaUnarySize formula + 1) + 1) / 2 =
                  formulaUnarySize formula + 1 := by
                rw [← hcval]
                exact hcdiv
              simp [logicalPorts, scanMacroCols, hc0, hcodd, hcval, hcdiv', hm, hfinal]
            have hld : (logicalPorts formula w i d).left = true := by
              have hmFalse : hasMixedPolarity formula[i.val] = false := by
                cases h : hasMixedPolarity formula[i.val] <;> simp_all
              simp [logicalPorts, scanMacroCols, hd0, hdlast, hmFalse]
            simp only [macroPortsOfWitness, hr, ↓reduceIte]
            rw [hrc, hld]
            simp [ExactlyOne]
        · have hcdiv : d.val / 2 - 1 = c.val / 2 := by
            rw [hstep, half_succ_of_odd hcodd]
            omega
          have hclast : c.val ≠ scanMacroCols formula - 1 := by
            have := d.isLt
            unfold scanMacroCols at *
            omega
          have hd0 : d.val ≠ 0 := by
            have := d.isLt
            unfold scanMacroCols at *
            omega
          by_cases hm : hasMixedPolarity formula[i.val] = true
          · have hrc : (logicalPorts formula w i c).right = true := by
              simp [logicalPorts, hc0, hclast, hcodd, hm]
            have hld : (logicalPorts formula w i d).left = false := by
              simp [logicalPorts, scanMacroCols, hd0, hdlast, hdeven, hm]
            simp only [macroPortsOfWitness, hr, ↓reduceIte]
            rw [hrc, hld]
            simp [ExactlyOne]
          · have hrc : (logicalPorts formula w i c).right =
                !(witnessStateAt formula w i (c.val / 2)) := by
              simp [logicalPorts, hc0, hclast, hcodd, hm]
            have hld : (logicalPorts formula w i d).left =
                witnessStateAt formula w i (c.val / 2) := by
              have hdlastv : d.val ≠ 2 * (formulaUnarySize formula + 1) + 2 := by
                unfold scanMacroCols at hdlast
                exact hdlast
              simp [logicalPorts, scanMacroCols, hd0, hdlastv, hdeven, hcdiv, hm]
            simp only [macroPortsOfWitness, hr, ↓reduceIte]
            rw [hrc, hld]
            exact exactlyOne_not_bool _
  · have hrp : r.val % 2 = 1 := by omega
    by_cases hceven : c.val % 2 = 0
    · have hdpar : d.val % 2 = 1 := by
        rw [hstep]
        omega
      simp [macroPortsOfWitness, hr, hceven, hdpar, ExactlyOne]
    · have hcodd : c.val % 2 = 1 := by omega
      have hdpar : d.val % 2 = 0 := by omega
      simp [macroPortsOfWitness, hr, hcodd, hdpar, ExactlyOne]

theorem two_mul_div_two_of_even {n : Nat} (h : n % 2 = 0) :
    2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2
  omega

theorem scanKindAt_rel_of_update {clause : Clause ℕ} {j : Nat}
    {a : Nat → Bool} {x s s' : Bool}
    (hno : hasMixedPolarity clause = false)
    (hupd : s' = (s || columnEval clause j a))
    (hx : x = a j) :
    (scanKindAt clause j).Rel x s x s' := by
  by_cases hp : hasPositiveAt clause j = true
  · have hn := hasNegativeAt_false_of_not_mixed hno hp
    have hkind : scanKindAt clause j = .positive := by simp [scanKindAt, hp]
    rw [hkind, positive_rel_iff]
    refine ⟨rfl, ?_⟩
    rw [hupd, columnEval_eq_of_pos_no_neg (a := a) hp hn, hx]
  · have hp0 : hasPositiveAt clause j = false := by
      cases h : hasPositiveAt clause j <;> simp_all
    by_cases hn : hasNegativeAt clause j = true
    · have hkind : scanKindAt clause j = .negative := by
        simp [scanKindAt, hp, hn]
      rw [hkind, negative_rel_iff]
      refine ⟨rfl, ?_⟩
      rw [hupd, columnEval_eq_of_neg_no_pos (a := a) hn hp0, hx]
    · have hn0 : hasNegativeAt clause j = false := by
        cases h : hasNegativeAt clause j <;> simp_all
      have hkind : scanKindAt clause j = .none := by
        simp [scanKindAt, hp, hn]
      rw [hkind, none_rel_iff]
      refine ⟨rfl, ?_⟩
      rw [hupd, columnEval_eq_false_of_no_polarity (a := a) hp0 hn0]
      simp

theorem macroPortsOfWitness_rel (formula : Formula ℕ) (w : ScanWitness formula)
    (hw : w.Holds) (r : Fin (scanMacroRows formula))
    (c : Fin (scanMacroCols formula)) :
    (formulaScanKinds formula r c).Rel
      (macroPortsOfWitness formula w r c).top
      (macroPortsOfWitness formula w r c).left
      (macroPortsOfWitness formula w r c).bottom
      (macroPortsOfWitness formula w r c).right := by
  by_cases hr : r.val % 2 = 0
  · let i : Fin formula.length :=
      ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩
    have hr_eq : r = macroClauseRow formula i := by
      apply Fin.ext
      simp [i, macroClauseRow, two_mul_div_two_of_even hr]
    have hrow := hw i
    have hget : formula.getD i.val [] = formula[i.val] :=
      List.getD_eq_getElem formula [] i.isLt
    rw [hget] at hrow
    rw [hr_eq]
    by_cases hc0 : c.val = 0
    · have hc0eq : c = ⟨0, by unfold scanMacroCols; omega⟩ := Fin.ext hc0
      rw [hc0eq, formulaScanKinds_anchorFalse formula i, anchorFalse_rel_iff]
      simp [macroPortsOfWitness, logicalPorts]
    · by_cases hclast : c.val = scanMacroCols formula - 1
      · have hclasteq : c = macroLastCol formula := Fin.ext hclast
        rw [hclasteq, formulaScanKinds_last formula i, hget]
        by_cases hm : hasMixedPolarity formula[i.val] = true
        · simp only [hm, ↓reduceIte, none_rel_iff]
          have hlastv : scanMacroCols formula - 1 =
              2 * (formulaUnarySize formula + 1) + 2 := by
            unfold scanMacroCols
            omega
          have hpar : c.val % 2 = 0 := by omega
          have hsc : scanMacroCols formula - 1 ≠ 0 := by
            unfold scanMacroCols
            omega
          simp [macroPortsOfWitness, macroClauseRow, logicalPorts, macroLastCol, hsc, hm, hpar]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, anchorTrue_rel_iff]
          have hsc : scanMacroCols formula - 1 ≠ 0 := by
            unfold scanMacroCols
            omega
          simp [macroPortsOfWitness, macroClauseRow, logicalPorts, macroLastCol, hsc, hm]
      · by_cases hceven : c.val % 2 = 0
        · let j : Fin (formulaUnarySize formula + 1) :=
            ⟨c.val / 2 - 1, by
              have hc_lt : c.val < 2 * (formulaUnarySize formula + 1) + 3 := by
                simpa [scanMacroCols] using c.isLt
              have hc_ne_last : c.val ≠ 2 * (formulaUnarySize formula + 1) + 2 := by
                intro hc
                apply hclast
                unfold scanMacroCols
                omega
              have h2div := two_mul_div_two_of_even hceven
              have hle : c.val / 2 ≤ formulaUnarySize formula + 1 := by omega
              omega⟩
          have hc_eq : c = macroVarCol formula j := by
            apply Fin.ext
            simp only [macroVarCol_val]
            have h2 := two_mul_div_two_of_even hceven
            simp [j]
            omega
          rw [hc_eq, formulaScanKinds_scan, hget]
          by_cases hm : hasMixedPolarity formula[i.val] = true
          · simp only [hm, ↓reduceIte, none_rel_iff]
            have h0 : (macroVarCol formula j).val ≠ 0 := by simp [macroVarCol]
            have hlast : (macroVarCol formula j).val ≠ scanMacroCols formula - 1 := by
              simp [macroVarCol, scanMacroCols]
              omega
            have heven : (macroVarCol formula j).val % 2 = 0 := by simp [macroVarCol]
            simp [macroPortsOfWitness, logicalPorts, h0, hlast, heven, hm]
          · rw [if_neg hm]
            have hmixFalse : hasMixedPolarity formula[i.val] = false := by
              cases h : hasMixedPolarity formula[i.val] <;> simp_all
            have hupdAll : ∀ j : Fin (formulaUnarySize formula + 1),
                w.UpdateHolds i j := by
              rcases hrow.2 with hmx | hrest
              · exact False.elim (hm hmx)
              · exact hrest.2
            have h0 : (macroVarCol formula j).val ≠ 0 := by simp [macroVarCol]
            have hlast : (macroVarCol formula j).val ≠ scanMacroCols formula - 1 := by
              simp [macroVarCol, scanMacroCols]
              omega
            have heven : (macroVarCol formula j).val % 2 = 0 := by simp [macroVarCol]
            have hdiveq : (macroVarCol formula j).val / 2 = j.val + 1 := by
              simp [macroVarCol]
            have hlastj : 2 * (j.val + 1) ≠ scanMacroCols formula - 1 := by
              simpa [macroVarCol] using hlast
            have hjbound : j.val < formulaUnarySize formula + 2 := by omega
            have hjbound1 : j.val + 1 < formulaUnarySize formula + 2 := by omega
            have hleft : (macroPortsOfWitness formula w (macroClauseRow formula i)
                (macroVarCol formula j)).left =
                w.state i ⟨j.val, by omega⟩ := by
              simp [macroPortsOfWitness, macroClauseRow, logicalPorts, hlastj,
                hmixFalse, witnessStateAt, hdiveq, hjbound, hjbound1]
            have hright : (macroPortsOfWitness formula w (macroClauseRow formula i)
                (macroVarCol formula j)).right =
                w.state i ⟨j.val + 1, by omega⟩ := by
              simp [macroPortsOfWitness, macroClauseRow, logicalPorts, hlastj,
                hmixFalse, witnessStateAt, hdiveq, hjbound, hjbound1]
            have hmacX : macroX formula w (macroVarCol formula j) = w.vars j := by
              unfold macroX
              have hcond : (macroVarCol formula j).val % 2 = 0 ∧
                  2 ≤ (macroVarCol formula j).val ∧
                  (macroVarCol formula j).val ≤
                    2 * (formulaUnarySize formula + 1) := by
                simp [macroVarCol]
                omega
              rw [dif_pos hcond]
              simp [witnessVarAt, macroVarCol]
            have htop : (macroPortsOfWitness formula w (macroClauseRow formula i)
                (macroVarCol formula j)).top = w.assign j.val := by
              simp [macroPortsOfWitness, macroClauseRow, logicalPorts_top, hmacX,
                ScanWitness.assign, j.isLt]
            have hbottom : (macroPortsOfWitness formula w (macroClauseRow formula i)
                (macroVarCol formula j)).bottom = w.assign j.val := by
              simp [macroPortsOfWitness, macroClauseRow, logicalPorts_bottom, hmacX,
                ScanWitness.assign, j.isLt]
            rw [hleft, hright]
            rw [htop, hbottom]
            refine scanKindAt_rel_of_update (a := w.assign) hmixFalse ?_ rfl
            simpa [ScanWitness.UpdateHolds, hget] using hupdAll j
        · rw [formulaScanKinds_odd_col formula c (by omega), none_rel_iff]
          simp [macroPortsOfWitness, logicalPorts, hc0, hclast, hceven]
  · rw [formulaScanKinds_odd_row formula (by omega) c, none_rel_iff]
    simp only [macroPortsOfWitness]
    rw [if_neg hr]
    constructor <;> rfl

@[simp] theorem macroRowCell_blockRowOf {rows : ℕ}
    (r : Fin (scanBlockStride * rows)) :
    macroRowCell (ScanBlockFamily.blockRowOf r) (ScanBlockFamily.localRow r) = r := by
  apply Fin.ext
  simp only [macroRowCell, ScanBlockFamily.blockRowOf, ScanBlockFamily.localRow]
  calc
    r.val / scanBlockStride * scanBlockStride + r.val % scanBlockStride =
        scanBlockStride * (r.val / scanBlockStride) + r.val % scanBlockStride := by
      rw [Nat.mul_comm]
    _ = r.val := Nat.div_add_mod r.val scanBlockStride

@[simp] theorem macroColCell_blockColOf {cols : ℕ}
    (c : Fin (scanBlockStride * cols)) :
    macroColCell (ScanBlockFamily.blockColOf c) (ScanBlockFamily.localCol c) = c := by
  apply Fin.ext
  simp only [macroColCell, ScanBlockFamily.blockColOf, ScanBlockFamily.localCol]
  calc
    c.val / scanBlockStride * scanBlockStride + c.val % scanBlockStride =
        scanBlockStride * (c.val / scanBlockStride) + c.val % scanBlockStride := by
      rw [Nat.mul_comm]
    _ = c.val := Nat.div_add_mod c.val scanBlockStride

/-- A primitive-grid assignment chosen for one macro block from a satisfying
scan witness. -/
noncomputable def localBlockBits (family : ScanBlockFamily) (formula : Formula ℕ)
    (w : ScanWitness formula) (hw : w.Holds)
    (br : Fin (scanMacroRows formula)) (bc : Fin (scanMacroCols formula)) :
    PortAssignment (family.block (formulaScanKinds formula br bc)).grid :=
  Classical.choose <|
    ((family.block (formulaScanKinds formula br bc)).boundary_iff
      (macroPortsOfWitness formula w br bc).top
      (macroPortsOfWitness formula w br bc).left
      (macroPortsOfWitness formula w br bc).bottom
      (macroPortsOfWitness formula w br bc).right).mpr <| by
        simpa only [family.kind_eq] using
          macroPortsOfWitness_rel formula w hw br bc

theorem localBlockBits_spec (family : ScanBlockFamily) (formula : Formula ℕ)
    (w : ScanWitness formula) (hw : w.Holds)
    (br : Fin (scanMacroRows formula)) (bc : Fin (scanMacroCols formula)) :
    (family.block (formulaScanKinds formula br bc)).grid.Satisfies
        (localBlockBits family formula w hw br bc) ∧
      BlockBoundaryBits
        (family.block (formulaScanKinds formula br bc)).grid
        (localBlockBits family formula w hw br bc)
        (macroPortsOfWitness formula w br bc).top
        (macroPortsOfWitness formula w br bc).left
        (macroPortsOfWitness formula w br bc).bottom
        (macroPortsOfWitness formula w br bc).right :=
  Classical.choose_spec <|
    ((family.block (formulaScanKinds formula br bc)).boundary_iff
      (macroPortsOfWitness formula w br bc).top
      (macroPortsOfWitness formula w br bc).left
      (macroPortsOfWitness formula w br bc).bottom
      (macroPortsOfWitness formula w br bc).right).mpr <| by
        simpa only [family.kind_eq] using
          macroPortsOfWitness_rel formula w hw br bc

/-- Glue the chosen primitive assignments of all macro blocks into one
assignment of the flattened primitive grid. -/
noncomputable def flattenedBitsOfWitness (family : ScanBlockFamily)
    (formula : Formula ℕ) (w : ScanWitness formula) (hw : w.Holds) :
    PortAssignment (family.flatten (formulaScanKinds formula)) :=
  fun r c =>
    localBlockBits family formula w hw
      (ScanBlockFamily.blockRowOf r) (ScanBlockFamily.blockColOf c)
      (ScanBlockFamily.localRow r) (ScanBlockFamily.localCol c)

theorem flattenedBitsOfWitness_local (family : ScanBlockFamily)
    (formula : Formula ℕ) (w : ScanWitness formula) (hw : w.Holds) :
    (family.flatten (formulaScanKinds formula)).LocalOK
      (flattenedBitsOfWitness family formula w hw) := by
  intro r c
  let bits := flattenedBitsOfWitness family formula w hw
  have hlocal := (localBlockBits_spec family formula w hw
    (ScanBlockFamily.blockRowOf r) (ScanBlockFamily.blockColOf c)).1.1
  rw [← macroRowCell_blockRowOf r, ← macroColCell_blockColOf c, flatten_tile_at]
  simpa [flattenedBitsOfWitness] using
    hlocal (ScanBlockFamily.localRow r) (ScanBlockFamily.localCol c)

theorem flattenedBitsOfWitness_hgap (family : ScanBlockFamily)
    (formula : Formula ℕ) (w : ScanWitness formula) (hw : w.Holds) :
    ∀ (r : Fin (scanBlockStride * scanMacroRows formula))
      (c d : Fin (scanBlockStride * scanMacroCols formula)),
      (family.flatten (formulaScanKinds formula)).HGapOK
        (flattenedBitsOfWitness family formula w hw) r c d := by
  intro r c d hcd
  let br := ScanBlockFamily.blockRowOf r
  let lr := ScanBlockFamily.localRow r
  let bc := ScanBlockFamily.blockColOf c
  let lc := ScanBlockFamily.localCol c
  have hrEq : r = macroRowCell br lr := (macroRowCell_blockRowOf r).symm
  have hcEq : c = macroColCell bc lc := (macroColCell_blockColOf c).symm
  rw [hcEq] at hcd
  rw [hrEq, hcEq] at ⊢
  have hcdv : d.val = bc.val * scanBlockStride + lc.val + 1 := by
    rw [← hcd]
    rfl
  by_cases hcont : lc.val + 1 < scanBlockStride
  · let lc' : Fin scanBlockStride := ⟨lc.val + 1, hcont⟩
    have hdEq : d = macroColCell bc lc' := by
      apply Fin.ext
      simp only [macroColCell, lc']
      omega
    rw [hdEq]
    simp only [flatten_tile_at]
    have hgap := ((localBlockBits_spec family formula w hw br bc).1).2.1
      lr lc lc' (by simp [lc'])
    simpa only [flattenedBitsOfWitness, blockRowOf_macroRowCell,
      localRow_macroRowCell, blockColOf_macroColCell, localCol_macroColCell,
      br, bc, lr, lc, lc'] using hgap
  · have hlast : lc.val = scanBlockLast := by
      have hlclt := lc.isLt
      unfold scanBlockStride at hlclt hcont
      unfold scanBlockLast
      omega
    have hlcLast : lc = blockRightCol := by
      apply Fin.ext
      simpa [blockRightCol, scanBlockLast] using hlast
    have hbclt : bc.val + 1 < scanMacroCols formula := by
      have hdlt := d.isLt
      have hdv : d.val = (bc.val + 1) * scanBlockStride := by
        rw [hcdv, hlast]
        unfold scanBlockStride scanBlockLast
        ring
      rw [hdv] at hdlt
      unfold scanBlockStride at hdlt
      omega
    let bc' : Fin (scanMacroCols formula) := ⟨bc.val + 1, hbclt⟩
    have hdEq : d = macroColCell bc' blockLeftCol := by
      apply Fin.ext
      simp only [macroColCell, bc', blockLeftCol]
      rw [hcdv, hlast]
      unfold scanBlockStride scanBlockLast
      ring
    rw [hlcLast, hdEq]
    simp only [flatten_tile_at]
    let leftBlock := family.block (formulaScanKinds formula br bc)
    let rightBlock := family.block (formulaScanKinds formula br bc')
    let leftBits := localBlockBits family formula w hw br bc
    let rightBits := localBlockBits family formula w hw br bc'
    have hleftEdge := leftBlock.outer_ports_only.2.2.2.2.2.2.2
    have hrightEdge := rightBlock.outer_ports_only.2.2.2.2.2.2.1
    have hLCenter : (leftBlock.grid.tile blockMidRow blockRightCol).active .right = true := by
      rcases leftBlock.outer_ports_only with ⟨_, h, _, _, _, _, _, _⟩
      exact h
    have hRCenter : (rightBlock.grid.tile blockMidRow blockLeftCol).active .left = true := by
      rcases rightBlock.outer_ports_only with ⟨_, _, _, h, _, _, _, _⟩
      exact h
    dsimp only [leftBlock, rightBlock] at hleftEdge hrightEdge hLCenter hRCenter
    refine ⟨?_, ?_⟩
    · rw [hleftEdge lr, hrightEdge lr, hLCenter, hRCenter]
    · intro hactive
      have hlrEq : lr = blockMidRow := by
        have hdec : decide (lr = blockMidRow) = true := by
          simpa [hleftEdge lr, hLCenter] using hactive
        exact of_decide_eq_true hdec
      rw [hlrEq]
      have hleftBoundary :
          (localBlockBits family formula w hw br bc blockMidRow blockRightCol).right =
            (macroPortsOfWitness formula w br bc).right := by
        rcases (localBlockBits_spec family formula w hw br bc).2 with ⟨_, h, _, _⟩
        exact h
      have hrightBoundary :
          (localBlockBits family formula w hw br bc' blockMidRow blockLeftCol).left =
            (macroPortsOfWitness formula w br bc').left := by
        rcases (localBlockBits_spec family formula w hw br bc').2 with ⟨_, _, _, h⟩
        exact h
      have hcoarse := macroPortsOfWitness_hgap formula w hw br bc bc' (by simp [bc'])
      simpa only [flattenedBitsOfWitness,
        blockRowOf_macroRowCell, localRow_macroRowCell,
        blockColOf_macroColCell, localCol_macroColCell,
        hleftBoundary, hrightBoundary] using hcoarse

theorem flattenedBitsOfWitness_vgap (family : ScanBlockFamily)
    (formula : Formula ℕ) (w : ScanWitness formula) (hw : w.Holds) :
    ∀ (r s : Fin (scanBlockStride * scanMacroRows formula))
      (c : Fin (scanBlockStride * scanMacroCols formula)),
      (family.flatten (formulaScanKinds formula)).VGapOK
        (flattenedBitsOfWitness family formula w hw) r s c := by
  intro r s c hrs
  let br := ScanBlockFamily.blockRowOf r
  let lr := ScanBlockFamily.localRow r
  let bc := ScanBlockFamily.blockColOf c
  let lc := ScanBlockFamily.localCol c
  have hrEq : r = macroRowCell br lr := (macroRowCell_blockRowOf r).symm
  have hcEq : c = macroColCell bc lc := (macroColCell_blockColOf c).symm
  rw [hrEq] at hrs
  rw [hrEq, hcEq] at ⊢
  have hrsv : s.val = br.val * scanBlockStride + lr.val + 1 := by
    rw [← hrs]
    rfl
  by_cases hcont : lr.val + 1 < scanBlockStride
  · let lr' : Fin scanBlockStride := ⟨lr.val + 1, hcont⟩
    have hsEq : s = macroRowCell br lr' := by
      apply Fin.ext
      simp only [macroRowCell, lr']
      omega
    rw [hsEq]
    simp only [flatten_tile_at]
    have hgap := ((localBlockBits_spec family formula w hw br bc).1).2.2
      lr lr' lc (by simp [lr'])
    simpa only [flattenedBitsOfWitness, blockRowOf_macroRowCell,
      localRow_macroRowCell, blockColOf_macroColCell, localCol_macroColCell,
      br, bc, lr, lc, lr'] using hgap
  · have hlast : lr.val = scanBlockLast := by
      have hrlt := lr.isLt
      unfold scanBlockStride at hrlt hcont
      unfold scanBlockLast
      omega
    have hlrLast : lr = blockBottomRow := by
      apply Fin.ext
      simpa [blockBottomRow, scanBlockLast] using hlast
    have hbrlt : br.val + 1 < scanMacroRows formula := by
      have hslt := s.isLt
      have hsv : s.val = (br.val + 1) * scanBlockStride := by
        rw [hrsv, hlast]
        unfold scanBlockStride scanBlockLast
        ring
      rw [hsv] at hslt
      unfold scanBlockStride at hslt
      omega
    let br' : Fin (scanMacroRows formula) := ⟨br.val + 1, hbrlt⟩
    have hsEq : s = macroRowCell br' blockTopRow := by
      apply Fin.ext
      simp only [macroRowCell, br', blockTopRow]
      rw [hrsv, hlast]
      unfold scanBlockStride scanBlockLast
      ring
    rw [hlrLast, hsEq]
    simp only [flatten_tile_at]
    let topBlock := family.block (formulaScanKinds formula br bc)
    let bottomBlock := family.block (formulaScanKinds formula br' bc)
    have htopEdge := topBlock.outer_ports_only.2.2.2.2.2.1
    have hbottomEdge := bottomBlock.outer_ports_only.2.2.2.2.1
    have hTCenter : (topBlock.grid.tile blockBottomRow blockMidCol).active .bottom = true := by
      rcases topBlock.outer_ports_only with ⟨_, _, h, _, _, _, _, _⟩
      exact h
    have hBCenter : (bottomBlock.grid.tile blockTopRow blockMidCol).active .top = true := by
      rcases bottomBlock.outer_ports_only with ⟨h, _, _, _, _, _, _, _⟩
      exact h
    dsimp only [topBlock, bottomBlock] at htopEdge hbottomEdge hTCenter hBCenter
    refine ⟨?_, ?_⟩
    · rw [htopEdge lc, hbottomEdge lc, hTCenter, hBCenter]
    · intro hactive
      have hlcEq : lc = blockMidCol := by
        have hdec : decide (lc = blockMidCol) = true := by
          simpa [htopEdge lc, hTCenter] using hactive
        exact of_decide_eq_true hdec
      rw [hlcEq]
      have htopBoundary :
          (localBlockBits family formula w hw br bc blockBottomRow blockMidCol).bottom =
            (macroPortsOfWitness formula w br bc).bottom := by
        rcases (localBlockBits_spec family formula w hw br bc).2 with ⟨_, _, h, _⟩
        exact h
      have hbottomBoundary :
          (localBlockBits family formula w hw br' bc blockTopRow blockMidCol).top =
            (macroPortsOfWitness formula w br' bc).top := by
        rcases (localBlockBits_spec family formula w hw br' bc).2 with ⟨h, _, _, _⟩
        exact h
      have hcoarse := macroPortsOfWitness_vgap formula w br br' bc (by simp [br'])
      simpa only [flattenedBitsOfWitness,
        blockRowOf_macroRowCell, localRow_macroRowCell,
        blockColOf_macroColCell, localCol_macroColCell,
        htopBoundary, hbottomBoundary] using hcoarse

theorem flattenedBitsOfWitness_satisfies (family : ScanBlockFamily)
    (formula : Formula ℕ) (w : ScanWitness formula) (hw : w.Holds) :
    (family.flatten (formulaScanKinds formula)).Satisfies
      (flattenedBitsOfWitness family formula w hw) := by
  refine ⟨flattenedBitsOfWitness_local family formula w hw, ?_⟩
  constructor
  · intro r c d hcd
    exact flattenedBitsOfWitness_hgap family formula w hw r c d hcd
  · intro r s c hrs
    exact flattenedBitsOfWitness_vgap family formula w hw r s c hrs

/-- The flattened primitive grid is satisfiable exactly when the abstract
planar scan layout is satisfiable. -/
theorem flattened_satisfiable_iff (family : ScanBlockFamily)
    (formula : Formula ℕ) :
    (family.flatten (formulaScanKinds formula)).Satisfiable ↔
      FormulaScanSatisfiable formula := by
  constructor
  · rintro ⟨bits, hsat⟩
    exact ⟨scanWitnessOfFlattened family formula bits,
      scanWitnessOfFlattened_holds (family := family) formula hsat⟩
  · rintro ⟨w, hw⟩
    exact ⟨flattenedBitsOfWitness family formula w hw,
      flattenedBitsOfWitness_satisfies family formula w hw⟩

/-- Semantic correctness of flattening a certified block family against the
unary CNF formula itself. -/
theorem flattened_satisfiable_iff_formula (family : ScanBlockFamily)
    (formula : Formula ℕ) :
    (family.flatten (formulaScanKinds formula)).Satisfiable ↔
      formula.Satisfiable :=
  (flattened_satisfiable_iff family formula).trans
    (formulaScanGrid_satisfiable_iff formula)

end MinesweeperGrid
