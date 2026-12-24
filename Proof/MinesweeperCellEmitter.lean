import Proof.MinesweeperReductionMachine

set_option backward.isDefEq.respectTransparency false

/-!
# Peek-conditioned control fragments for the Minesweeper cell emitter

The reduction-machine primitives only provide loops that consume their test
stack.  Clause parsing and mixed-polarity tests need to inspect the top symbol
without removing it.  This small module adds that missing control fragment,
together with an empty-stack conditional, and proves exact run theorems.
-/

namespace MinesweeperReductionMachine

open LeanNPHardness.Routines
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open Turing StateTransition
open MinesweeperGrid
open MinesweeperStatement
open LeanNPHardness.MinesweeperRender

/-- Loop while `pred` holds for the current top symbol of `k`.  The test does
not consume the stack. -/
def peekLoop (k : WorkName) (pred : Option WorkSymbol → Bool)
    (body : RRoutine) : RRoutine where
  Λ := Option body.Λ
  σ := Bool ⊕ body.σ
  entry := none
  init := Sum.inl false
  program
    | none =>
        .peek (.work k) (fun _ o => Sum.inl (pred o))
          (.branch (fun s => match s with | Sum.inl b => b | Sum.inr _ => false)
            (.load (fun _ => Sum.inr body.init) (.goto fun _ => some body.entry))
            .halt)
    | some l =>
        liftStmt some Sum.inr (projRight body.init) (.goto fun _ => none)
          (body.program l)

private theorem peekLoop_run (k : WorkName) (pred : Option WorkSymbol → Bool)
    (body : RRoutine) (m : ℕ) :
    ∀ (S : ℕ → RStacks) (c : ℕ → ℕ),
    (∀ i < m, body.Exits (S i) (c i) (S (i + 1))) →
    (∀ i < m, pred (S i (.work k)).head? = true) →
    pred (S m (.work k)).head? = false →
    ∀ (v₀ : Bool ⊕ body.σ),
      (flip Option.bind (TM2.step (peekLoop k pred body).program))^[loopSteps c m]
        (some ⟨some none, v₀, S 0⟩) =
          some ⟨none, Sum.inl false, S m⟩ := by
  induction m with
  | zero =>
      intro S c _ _ hstop v₀
      simp only [loopSteps, Function.iterate_one]
      change TM2.step (peekLoop k pred body).program ⟨some none, v₀, S 0⟩ = _
      simp [TM2.step, peekLoop, TM2.stepAux, hstop, loopTest]
  | succ m ih =>
      intro S c hbody hcont hstop v₀
      obtain ⟨v₁, hrun⟩ := hbody 0 (by omega)
      have lifted := lift_run some Sum.inr (projRight body.init) (fun _ => rfl)
        (.goto fun _ => none) body.program (peekLoop k pred body).program
        (fun _ => rfl) (c 0) _ _ _ _ _ hrun
      have test : TM2.step (peekLoop k pred body).program ⟨some none, v₀, S 0⟩ =
          some ⟨some (some body.entry), Sum.inr body.init, S 0⟩ := by
        have hp : pred (S 0 (.work k)).head? = true := hcont 0 (by omega)
        simp [TM2.step, peekLoop, TM2.stepAux, hp, loopTest]
      rw [loopSteps, show c 0 + 1 + loopSteps (fun i => c (i + 1)) m =
        loopSteps (fun i => c (i + 1)) m + (c 0 + 1) by omega,
        Function.iterate_add_apply, Function.iterate_succ_apply]
      change (flip Option.bind (TM2.step (peekLoop k pred body).program))^[
          loopSteps (fun i => c (i + 1)) m]
        ((flip Option.bind (TM2.step (peekLoop k pred body).program))^[c 0]
          (TM2.step (peekLoop k pred body).program ⟨some none, v₀, S 0⟩)) = _
      rw [test, lifted]
      simp only [TM2.stepAux]
      exact ih (fun i => S (i + 1)) (fun i => c (i + 1))
        (fun i hi => hbody (i + 1) (by omega))
        (fun i hi => hcont (i + 1) (by omega))
        hstop (Sum.inr v₁)

theorem peekLoop_exits (k : WorkName) (pred : Option WorkSymbol → Bool)
    (body : RRoutine) (m : ℕ) (S : ℕ → RStacks) (c : ℕ → ℕ)
    (hbody : ∀ i < m, body.Exits (S i) (c i) (S (i + 1)))
    (hcont : ∀ i < m, pred (S i (.work k)).head? = true)
    (hstop : pred (S m (.work k)).head? = false) :
    (peekLoop k pred body).Exits (S 0) (loopSteps c m) (S m) :=
  ⟨Sum.inl false, peekLoop_run k pred body m S c hbody hcont hstop (Sum.inl false)⟩

/-- Run one of two fragments according to whether work stack `k` is empty. -/
def emptyBranch (k : WorkName) (emptyRoutine nonemptyRoutine : RRoutine) : RRoutine where
  Λ := Option (emptyRoutine.Λ ⊕ nonemptyRoutine.Λ)
  σ := Option WorkSymbol ⊕ (emptyRoutine.σ ⊕ nonemptyRoutine.σ)
  entry := none
  init := Sum.inl none
  program
    | none =>
        .peek (.work k) (fun _ o => Sum.inl o)
          (.branch
            (fun s => match s with
              | Sum.inl o => decide (o = none)
              | Sum.inr _ => false)
            (.load (fun _ => Sum.inr (Sum.inl emptyRoutine.init))
              (.goto fun _ => some (Sum.inl emptyRoutine.entry)))
            (.load (fun _ => Sum.inr (Sum.inr nonemptyRoutine.init))
              (.goto fun _ => some (Sum.inr nonemptyRoutine.entry))))
    | some (Sum.inl l) =>
        liftStmt (fun l => some (Sum.inl l)) (fun v => Sum.inr (Sum.inl v))
          (fun s => match s with
            | Sum.inr (Sum.inl v) => v
            | _ => emptyRoutine.init) .halt (emptyRoutine.program l)
    | some (Sum.inr l) =>
        liftStmt (fun l => some (Sum.inr l)) (fun v => Sum.inr (Sum.inr v))
          (fun s => match s with
            | Sum.inr (Sum.inr v) => v
            | _ => nonemptyRoutine.init) .halt (nonemptyRoutine.program l)

theorem emptyBranch_exits_empty (k : WorkName)
    (emptyRoutine nonemptyRoutine : RRoutine) (S : RStacks) (n : ℕ) (S' : RStacks)
    (hk : S (.work k) = []) (h : emptyRoutine.Exits S n S') :
    (emptyBranch k emptyRoutine nonemptyRoutine).Exits S (n + 1) S' := by
  obtain ⟨v', hrun⟩ := h
  have lifted := lift_run (fun l => some (Sum.inl l))
    (fun v => Sum.inr (Sum.inl v))
    (fun s => match s with | Sum.inr (Sum.inl v) => v | _ => emptyRoutine.init)
    (fun _ => rfl) .halt
    emptyRoutine.program (emptyBranch k emptyRoutine nonemptyRoutine).program
    (fun _ => rfl) n _ _ _ _ _ hrun
  refine ⟨Sum.inr (Sum.inl v'), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_one]
  have first : TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program
      ⟨some none, Sum.inl none, S⟩ =
        some ⟨some (some (Sum.inl emptyRoutine.entry)),
          Sum.inr (Sum.inl emptyRoutine.init), S⟩ := by
    simp [TM2.step, emptyBranch, TM2.stepAux, hk]
  change (flip Option.bind (TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program))^[n]
    (TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program
      ⟨some none, Sum.inl none, S⟩) = _
  rw [first, lifted]
  rfl

theorem emptyBranch_exits_nonempty (k : WorkName)
    (emptyRoutine nonemptyRoutine : RRoutine) (S : RStacks) (n : ℕ) (S' : RStacks)
    (hk : S (.work k) ≠ []) (h : nonemptyRoutine.Exits S n S') :
    (emptyBranch k emptyRoutine nonemptyRoutine).Exits S (n + 1) S' := by
  obtain ⟨v', hrun⟩ := h
  have lifted := lift_run (fun l => some (Sum.inr l))
    (fun v => Sum.inr (Sum.inr v))
    (fun s => match s with | Sum.inr (Sum.inr v) => v | _ => nonemptyRoutine.init)
    (fun _ => rfl) .halt
    nonemptyRoutine.program (emptyBranch k emptyRoutine nonemptyRoutine).program
    (fun _ => rfl) n _ _ _ _ _ hrun
  refine ⟨Sum.inr (Sum.inr v'), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_one]
  have first : TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program
      ⟨some none, Sum.inl none, S⟩ =
        some ⟨some (some (Sum.inr nonemptyRoutine.entry)),
          Sum.inr (Sum.inr nonemptyRoutine.init), S⟩ := by
    cases hS : S (.work k) with
    | nil => exact False.elim (hk hS)
    | cons x xs => simp [TM2.step, emptyBranch, TM2.stepAux, hS]
  change (flip Option.bind (TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program))^[n]
    (TM2.step (emptyBranch k emptyRoutine nonemptyRoutine).program
      ⟨some none, Sum.inl none, S⟩) = _
  rw [first, lifted]
  rfl

/-! ## Constant rendered row fragments -/

/-- Number of fine rows/columns occupied by one `84 × 84` scan block in the
spaced renderer. -/
def blockFineExtent : ℕ := 671

/-- A gap clue in a macro-block boundary depends only on its coordinate along
the boundary.  All certified scan blocks have the same active outer frame at
the middle of each side. -/
def borderGapClue (i : ℕ) : Fin 9 :=
  let r := i % 8
  let value :=
    if r = 7 ∨ r = 0 ∨ r = 6 then 4
    else if r = 1 ∨ r = 5 then 6
    else if i / 8 = scanBlockMid then 5
    else 6
  ⟨value, by
    dsimp only [value]
    split_ifs <;> decide⟩

def borderGapToken (i : ℕ) : Token :=
  .clue (borderGapClue i)

/-- One rendered row interior of a certified scan block. -/
def blockRowTokens (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) : List Token :=
  List.ofFn fun c : Fin blockFineExtent =>
    tokenOfCell <| fineCell (family.block kind).grid rr.val c.val

/-- One rendered macro-column chunk: the `671` interior cells and, except
after the final macro column, the one-cell vertical boundary gap. -/
def blockRowChunk (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) (withGap : Bool) : List Token :=
  blockRowTokens family kind rr ++
    if withGap then [borderGapToken rr.val] else []

/-- One rendered horizontal macro-gap row chunk, with an optional final
intersection cell. -/
def gapRowChunk (withTrailing : Bool) : List Token :=
  if withTrailing then
    List.ofFn fun c : Fin 672 => borderGapToken c.val
  else
    List.ofFn fun c : Fin blockFineExtent => borderGapToken c.val

def blockRowChunkWork (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) (withGap : Bool) : List WorkSymbol :=
  (workTokens (blockRowChunk family kind rr withGap)).reverse

def gapRowChunkWork (withTrailing : Bool) : List WorkSymbol :=
  (workTokens (gapRowChunk withTrailing)).reverse

/-- Marker list for the `671` rendered rows inside one macro row. -/
def localRowMarkers : List WorkSymbol :=
  List.ofFn fun r : Fin blockFineExtent => WorkSymbol.localRow r

/-! ## Clause incidence bitsets -/

def isFormulaMark : Option WorkSymbol → Bool
  | some .mark => true
  | _ => false

def isBeforeClauseEnd : Option WorkSymbol → Bool
  | some (.sym .endClause) => false
  | none => false
  | _ => true

def resetBit (bit : WorkSymbol) : WorkSymbol :=
  match bit with
  | .bit _ _ => .bit false false
  | _ => .bit false false

/-- Replace the current bitset entry by adding one positive or negative
occurrence. -/
def updateBitHandlers (positive : Bool) : WorkSymbol → RRoutine
  | .bit pos neg =>
      pushWork .bits [.bit (pos || positive) (neg || !positive)]
  | _ => pushWork .bits [.bit false false]

def updateBitRoutine (positive : Bool) : RRoutine :=
  dispatch (.work .bits) (updateBitHandlers positive)

theorem updateBitRoutine_exits (positive pos neg : Bool) (rest : List WorkSymbol)
    (S : RStacks) (hbits : S (.work .bits) = .bit pos neg :: rest) :
    (updateBitRoutine positive).Exits S 2
      (Function.update S (.work .bits)
        (.bit (pos || positive) (neg || !positive) :: rest)) := by
  have hpush := pushList_exits (Γ := MachineAlphabet) (.work .bits)
    [.bit (pos || positive) (neg || !positive)]
    (Function.update S (.work .bits) rest)
  have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .bits)
    (updateBitHandlers positive) S (.bit pos neg) rest
    (by simpa using hbits) hpush
  simpa [updateBitRoutine] using hdisp

def moveBitToTemp : RRoutine :=
  movePop (.work .bits) (.work .bitTemp) id (.bit false false)

theorem moveBitToTemp_exits (bit : WorkSymbol) (rest : List WorkSymbol) (S : RStacks)
    (hbits : S (.work .bits) = bit :: rest) :
    moveBitToTemp.Exits S 1
      (Function.update
        (Function.update S (.work .bits) rest)
        (.work .bitTemp) (bit :: S (.work .bitTemp))) := by
  have hne : MachineStack.work .bits ≠ MachineStack.work .bitTemp :=
    work_ne (by decide)
  simpa [moveBitToTemp] using
    movePop_exits (K := MachineStack) (Γ := MachineAlphabet)
      (.work .bits) (.work .bitTemp) hne id (.bit false false)
      S bit rest hbits

def markStep : RRoutine :=
  seq (popOne (.work .formula)) moveBitToTemp

theorem markStep_exits (bit : WorkSymbol) (bitsRest : List WorkSymbol)
    (S : RStacks)
    (hformula : S (.work .formula) = WorkSymbol.mark :: (S (.work .formula)).tail)
    (hbits : S (.work .bits) = bit :: bitsRest) :
    markStep.Exits S 2
      (Function.update
        (Function.update
          (Function.update S (.work .formula) (S (.work .formula)).tail)
          (.work .bits) bitsRest)
        (.work .bitTemp) (bit :: S (.work .bitTemp))) := by
  have hpop := popOne_exits (Γ := MachineAlphabet) (.work .formula) S
  let S₁ := Function.update S (.work .formula) (S (.work .formula)).tail
  have hpop' : (popOne (.work .formula)).Exits S 1 S₁ := hpop
  have hmove := moveBitToTemp_exits bit bitsRest S₁ (by simpa [S₁] using hbits)
  simpa [markStep, S₁, Function.update_of_ne (work_ne (by decide : (.formula : WorkName) ≠ .bits).symm)] using
    seq_exits (popOne (.work .formula)) moveBitToTemp hpop' hmove

def consumeLiteral (positive : Bool) : RRoutine :=
  seq (peekLoop .formula isFormulaMark markStep)
    (seq (updateBitRoutine positive)
      (moveAll (.work .bitTemp) (.work .bits) id (.bit false false)))

def consumeLiteralHandlers : WorkSymbol → RRoutine
  | .sym .pos => consumeLiteral true
  | .sym .neg => consumeLiteral false
  | _ => skip

def consumeLiteralDispatch : RRoutine :=
  dispatch (.work .formula) consumeLiteralHandlers

def parseClause : RRoutine :=
  peekLoop .formula isBeforeClauseEnd consumeLiteralDispatch

/-! ## Exact unary-literal parsing -/

/-- The bit updated by one positive or negative occurrence. -/
def updatedBit (positive : Bool) : WorkSymbol → WorkSymbol
  | .bit pos neg => .bit (pos || positive) (neg || !positive)
  | _ => .bit false false

private def consumeLiteralStacks (positive : Bool) (S : RStacks)
    (pre bitsRest : List WorkSymbol) (p n : Bool) (restFormula : List WorkSymbol)
    (i : ℕ) : RStacks :=
  fun q =>
    match q with
    | .input => S .input
    | .output => S .output
    | .work w =>
        match w with
        | .formula => List.replicate (pre.length - i) (WorkSymbol.mark) ++ restFormula
        | .bits => pre.drop i ++ (.bit p n :: bitsRest)
        | .bitTemp => (pre.take i).reverse
        | _ => S (.work w)

private theorem loopSteps_two (m : ℕ) : loopSteps (fun _ => 2) m = 3 * m + 1 := by
  rw [loopSteps_eq_sum]
  simp
  omega

theorem consumeLiteral_exits (positive : Bool) (pre bitsRest : List WorkSymbol)
    (p n : Bool) (restFormula : List WorkSymbol) (S : RStacks)
    (hformula : S (.work .formula) =
      List.replicate pre.length WorkSymbol.mark ++ restFormula)
    (hbits : S (.work .bits) = pre ++ .bit p n :: bitsRest)
    (hbitTemp : S (.work .bitTemp) = [])
    (hstop : isFormulaMark restFormula.head? = false) :
    (consumeLiteral positive).Exits S (5 * pre.length + 4)
      (Function.update
        (Function.update
          (Function.update S (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest))
        (.work .bitTemp) []) := by
  let Sseq := consumeLiteralStacks positive S pre bitsRest p n restFormula
  have hS0 : Sseq 0 = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [Sseq, consumeLiteralStacks, hformula, hbits, hbitTemp]
  have hbody : ∀ i < pre.length,
      markStep.Exits (Sseq i) 2 (Sseq (i + 1)) := by
    intro i hi
    let bit := pre[i]'hi
    have hprefix_lt : i < pre.length := hi
    have hf : Sseq i (.work .formula) =
        WorkSymbol.mark :: (Sseq i (.work .formula)).tail := by
      have hsub : pre.length - i = (pre.length - (i + 1)) + 1 := by omega
      rw [show Sseq i (.work .formula) =
        List.replicate (pre.length - i) WorkSymbol.mark ++ restFormula by rfl]
      rw [hsub, List.replicate_succ]
      rfl
    have hb : Sseq i (.work .bits) =
        bit :: (pre.drop (i + 1) ++ (.bit p n :: bitsRest)) := by
      have hdrop' : pre.drop i = bit :: pre.drop (i + 1) := by
        exact List.drop_eq_getElem_cons (l := pre) hprefix_lt
      have hSbits : Sseq i (.work .bits) = pre.drop i ++ .bit p n :: bitsRest := rfl
      rw [hSbits]
      rw [hdrop']
      rfl
    have hstep := markStep_exits bit (pre.drop (i + 1) ++ (.bit p n :: bitsRest))
      (Sseq i) hf hb
    let Snext : RStacks :=
      Function.update
        (Function.update
          (Function.update (Sseq i) (.work .formula) (Sseq i (.work .formula)).tail)
          (.work .bits) (pre.drop (i + 1) ++ .bit p n :: bitsRest))
        (.work .bitTemp) (bit :: (Sseq i (.work .bitTemp)))
    -- Rewrite the concrete stack update to the next indexed state.
    have hSnext : Snext = Sseq (i + 1) := by
      funext q
      cases q with
      | input => simp [Snext, Sseq, consumeLiteralStacks]
      | output => simp [Snext, Sseq, consumeLiteralStacks]
      | work w =>
          cases w with
          | formula =>
              have hsub : pre.length - i = (pre.length - (i + 1)) + 1 := by omega
              change (List.replicate (pre.length - i) WorkSymbol.mark ++ restFormula).tail =
                List.replicate (pre.length - (i + 1)) WorkSymbol.mark ++ restFormula
              rw [hsub, List.replicate_succ]
              rfl
          | bits =>
              rfl
          | bitTemp =>
              have htake : (pre.take (i + 1)).reverse =
                  bit :: (pre.take i).reverse := by
                rw [List.take_add_one, List.getElem?_eq_getElem hi]
                simp [bit]
              change bit :: (pre.take i).reverse = (pre.take (i + 1)).reverse
              exact htake.symm
          | _ => simp [Snext, Sseq, consumeLiteralStacks]
    rw [← hSnext]
    exact hstep
  have hcont : ∀ i < pre.length,
      isFormulaMark (Sseq i (.work .formula)).head? = true := by
    intro i hi
    have hpos : 0 < pre.length - i := by omega
    have hsucc : pre.length - i = (pre.length - i - 1) + 1 := by omega
    rw [show Sseq i (.work .formula) =
      List.replicate (pre.length - i) WorkSymbol.mark ++ restFormula by rfl]
    rw [hsucc, List.replicate_succ]
    simp [isFormulaMark]
  have hstop' : isFormulaMark (Sseq pre.length (.work .formula)).head? = false := by
    simpa [Sseq, consumeLiteralStacks] using hstop
  have hpeek := peekLoop_exits .formula isFormulaMark markStep pre.length
    Sseq (fun _ => 2) hbody hcont hstop'
  rw [loopSteps_two] at hpeek
  have hSv_formula : Sseq pre.length (.work .formula) = restFormula := by
    simp [Sseq, consumeLiteralStacks]
  have hSv_bits : Sseq pre.length (.work .bits) = .bit p n :: bitsRest := by
    simp [Sseq, consumeLiteralStacks]
  have hSv_temp : Sseq pre.length (.work .bitTemp) = pre.reverse := by
    simp [Sseq, consumeLiteralStacks]
  have hupd := updateBitRoutine_exits positive p n bitsRest
    (Sseq pre.length) hSv_bits
  let S1 := Function.update (Sseq pre.length) (.work .bits)
    (updatedBit positive (.bit p n) :: bitsRest)
  have hupd' : (updateBitRoutine positive).Exits (Sseq pre.length) 2 S1 := by
    simpa [S1, updatedBit] using hupd
  have hne : MachineStack.work .bitTemp ≠ MachineStack.work .bits :=
    work_ne (by decide)
  have hmove := moveAll_exits (Γ := MachineAlphabet)
    (.work .bitTemp) (.work .bits) hne id (.bit false false) S1
  have hmove' : (moveAll (.work .bitTemp) (.work .bits) id (.bit false false)).Exits
      S1 (2 * pre.length + 1)
      (Function.update
        (Function.update S1 (.work .bitTemp) [])
        (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest)) := by
    have hsrc : S1 (.work .bitTemp) = pre.reverse := by
      simp [S1, hSv_temp, Function.update_of_ne hne.symm]
    rw [hsrc] at hmove
    have hlen : (pre.reverse).length = pre.length := by simp
    rw [hlen] at hmove
    have hmap : (((pre.reverse).map id).reverse) = pre := by simp
    rw [hmap] at hmove
    have hdst : S1 (.work .bits) = updatedBit positive (.bit p n) :: bitsRest := by
      simp [S1]
    simpa [hdst, Function.update_comm (work_ne (by decide : (.bits : WorkName) ≠ .bitTemp))]
      using hmove
  have hseq := seq_exits (updateBitRoutine positive)
    (moveAll (.work .bitTemp) (.work .bits) id (.bit false false)) hupd' hmove'
  have hcomb := seq_exits (peekLoop .formula isFormulaMark markStep)
    (seq (updateBitRoutine positive)
      (moveAll (.work .bitTemp) (.work .bits) id (.bit false false))) hpeek hseq
  have hSvf : Sseq pre.length =
      Function.update (Function.update (Function.update S (.work .formula) restFormula)
        (.work .bits) (.bit p n :: bitsRest))
        (.work .bitTemp) pre.reverse := by
    funext q
    cases q with
    | input => simp [Sseq, consumeLiteralStacks]
    | output => simp [Sseq, consumeLiteralStacks]
    | work w =>
        cases w with
        | formula => simpa [Function.update_self] using hSv_formula
        | bits => simpa [Function.update_self] using hSv_bits
        | bitTemp => simpa [Function.update_self] using hSv_temp
        | _ => simp [Sseq, consumeLiteralStacks, Function.update_of_ne]
  rw [hS0] at hcomb
  dsimp [S1] at hcomb
  rw [hSvf] at hcomb
  have hsteps : 3 * pre.length + 1 + (2 + (2 * pre.length + 1)) =
      5 * pre.length + 4 := by omega
  have hcanon : Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update S (.work .formula) restFormula)
              (.work .bits) (.bit p n :: bitsRest))
            (.work .bitTemp) pre.reverse)
          (.work .bits) (updatedBit positive (.bit p n) :: bitsRest))
        (.work .bitTemp) [])
      (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest) =
      Function.update
        (Function.update
          (Function.update S (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest))
        (.work .bitTemp) [] := by
    funext q
    cases q with
    | input => simp [Function.update_of_ne]
    | output => simp [Function.update_of_ne]
    | work w =>
        cases w <;> simp [Function.update_of_ne]
  rw [hcanon] at hcomb
  simpa [consumeLiteral, hsteps] using hcomb

private theorem consumeLiteralDispatch_exits_of (positive : Bool)
    (s : LeanNPHardness.CNF.Unary.Sym)
    (hs : consumeLiteralHandlers (.sym s) = consumeLiteral positive)
    (pre bitsRest : List WorkSymbol) (p n : Bool)
    (restFormula : List WorkSymbol) (S : RStacks)
    (hformula : S (.work .formula) =
      .sym s :: (List.replicate pre.length WorkSymbol.mark ++ restFormula))
    (hbits : S (.work .bits) = pre ++ .bit p n :: bitsRest)
    (hbitTemp : S (.work .bitTemp) = [])
    (hstop : isFormulaMark restFormula.head? = false) :
    consumeLiteralDispatch.Exits S (5 * pre.length + 5)
      (Function.update
        (Function.update
          (Function.update S (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest))
        (.work .bitTemp) []) := by
  have hpop : S (.work .formula) =
      .sym s :: (S (.work .formula)).tail := by
    rw [hformula]
    rfl
  have hhandler : (consumeLiteralHandlers (.sym s)).Exits
      (Function.update S (.work .formula) (S (.work .formula)).tail)
      (5 * pre.length + 4)
      (Function.update
        (Function.update
          (Function.update (Function.update S (.work .formula) (S (.work .formula)).tail)
            (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit positive (.bit p n) :: bitsRest))
        (.work .bitTemp) []) := by
    have htail : (S (.work .formula)).tail =
        List.replicate pre.length WorkSymbol.mark ++ restFormula := by
      rw [hformula]
      rfl
    rw [hs]
    apply consumeLiteral_exits positive pre bitsRest p n restFormula
    · simp [htail]
    · simp [hbits]
    · simp [hbitTemp]
    · exact hstop
  have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .formula)
    consumeLiteralHandlers S (.sym s) (S (.work .formula)).tail hpop hhandler
  have hsteps : 1 + (4 + 5 * pre.length) = 5 * pre.length + 5 := by omega
  simpa [consumeLiteralDispatch, consumeLiteralHandlers, hs, hsteps] using hdisp

theorem consumeLiteralDispatch_pos_exits (pre bitsRest : List WorkSymbol)
    (p n : Bool) (restFormula : List WorkSymbol) (S : RStacks)
    (hformula : S (.work .formula) =
      .sym .pos :: (List.replicate pre.length WorkSymbol.mark ++ restFormula))
    (hbits : S (.work .bits) = pre ++ .bit p n :: bitsRest)
    (hbitTemp : S (.work .bitTemp) = [])
    (hstop : isFormulaMark restFormula.head? = false) :
    consumeLiteralDispatch.Exits S (5 * pre.length + 5)
      (Function.update
        (Function.update
          (Function.update S (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit true (.bit p n) :: bitsRest))
        (.work .bitTemp) []) :=
  consumeLiteralDispatch_exits_of true .pos rfl pre bitsRest p n restFormula S
    hformula hbits hbitTemp hstop

theorem consumeLiteralDispatch_neg_exits (pre bitsRest : List WorkSymbol)
    (p n : Bool) (restFormula : List WorkSymbol) (S : RStacks)
    (hformula : S (.work .formula) =
      .sym .neg :: (List.replicate pre.length WorkSymbol.mark ++ restFormula))
    (hbits : S (.work .bits) = pre ++ .bit p n :: bitsRest)
    (hbitTemp : S (.work .bitTemp) = [])
    (hstop : isFormulaMark restFormula.head? = false) :
    consumeLiteralDispatch.Exits S (5 * pre.length + 5)
      (Function.update
        (Function.update
          (Function.update S (.work .formula) restFormula)
          (.work .bits) (pre ++ updatedBit false (.bit p n) :: bitsRest))
        (.work .bitTemp) []) :=
  consumeLiteralDispatch_exits_of false .neg rfl pre bitsRest p n restFormula S
    hformula hbits hbitTemp hstop

/-! ## Whole-clause parsing -/

/-- Polarity of a literal as the Boolean used by `updatedBit`. -/
def literalPositive : Literal ℕ → Bool
  | .positive _ => true
  | .negative _ => false

/-- Update the Boolean occurrence pair at index `v` of a bit list. -/
def updateBitsAt (positive : Bool) (v : Nat) (bits : List WorkSymbol) :
    List WorkSymbol :=
  bits.take v ++
    match bits.drop v with
    | cur :: rest => updatedBit positive cur :: rest
    | [] => []

/-- Every entry of a list is an occurrence bit. -/
def AllBits (bits : List WorkSymbol) : Prop :=
  ∀ b ∈ bits, ∃ p n, b = .bit p n

theorem allBits_nil : AllBits [] := by
  simp [AllBits]

theorem allBits_bit_cons (p n : Bool) (rest : List WorkSymbol) (h : AllBits rest) :
    AllBits (.bit p n :: rest) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hrest
  · exact ⟨p, n, rfl⟩
  · exact h b hrest

theorem allBits_replicate_false (n : Nat) :
    AllBits (List.replicate n (.bit false false)) := by
  induction n with
  | zero => simpa using allBits_nil
  | succ n ih =>
      rw [List.replicate_succ]
      exact allBits_bit_cons false false _ ih

theorem allBits_updateBitsAt (positive : Bool) (v : Nat) (bits : List WorkSymbol)
    (hall : AllBits bits) :
    AllBits (updateBitsAt positive v bits) := by
  intro b hb
  unfold updateBitsAt at hb
  rcases List.mem_append.mp hb with htake | hdrop
  · exact hall b (List.mem_of_mem_take htake)
  · cases hbits : bits.drop v with
    | nil => simp [hbits] at hdrop
    | cons cur rest =>
        rw [hbits] at hdrop
        rcases List.mem_cons.mp hdrop with rfl | hrest
        · have hcurMem : cur ∈ bits := List.mem_of_mem_drop (by
            rw [hbits]
            exact List.mem_cons_self)
          obtain ⟨p, n, rfl⟩ := hall cur hcurMem
          exact ⟨p || positive, n || !positive, rfl⟩
        · exact hall b (List.mem_of_mem_drop (by
            rw [hbits]
            exact List.mem_cons_of_mem _ hrest))

theorem length_updateBitsAt (positive : Bool) (v : Nat) (bits : List WorkSymbol)
    (hv : v < bits.length) :
    (updateBitsAt positive v bits).length = bits.length := by
  unfold updateBitsAt
  rw [List.length_append]
  have htake : (bits.take v).length = v := by simp [Nat.min_eq_left (Nat.le_of_lt hv)]
  have hdrop : (bits.drop v).length = bits.length - v := List.length_drop
  cases hd : bits.drop v with
  | nil =>
      rw [List.drop_eq_nil_iff] at hd
      omega
  | cons cur rest =>
      rw [hd] at hdrop
      simp at hdrop ⊢
      omega

theorem updateBitsAt_of_split (positive : Bool) (pre bitsRest : List WorkSymbol)
    (p n : Bool) :
    updateBitsAt positive pre.length (pre ++ .bit p n :: bitsRest) =
      pre ++ updatedBit positive (.bit p n) :: bitsRest := by
  unfold updateBitsAt
  have htake : (pre ++ .bit p n :: bitsRest).take pre.length = pre := by
    simp
  have hdrop : (pre ++ .bit p n :: bitsRest).drop pre.length =
      .bit p n :: bitsRest := by
    simp
  rw [htake, hdrop]

/-- Parse the occurrence bits of the first `i` literals of a clause. -/
def parseBitsPrefix (clause : Clause ℕ) (bits : List WorkSymbol) (i : Nat) :
    List WorkSymbol :=
  (clause.take i).foldl
    (fun bs literal => updateBitsAt (literalPositive literal) (literalVar literal) bs)
    bits

theorem parseBitsPrefix_zero (clause : Clause ℕ) (bits : List WorkSymbol) :
    parseBitsPrefix clause bits 0 = bits := rfl

theorem parseBitsPrefix_succ (clause : Clause ℕ) (bits : List WorkSymbol)
    (i : Nat) (hi : i < clause.length) :
    parseBitsPrefix clause bits (i + 1) =
      updateBitsAt (literalPositive clause[i]) (literalVar clause[i])
        (parseBitsPrefix clause bits i) := by
  unfold parseBitsPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem allBits_parseBitsPrefix (clause : Clause ℕ) (bits : List WorkSymbol)
    (hall : AllBits bits) (i : Nat) :
    AllBits (parseBitsPrefix clause bits i) := by
  induction i with
  | zero => simpa [parseBitsPrefix_zero] using hall
  | succ i ih =>
      by_cases hi : i < clause.length
      · rw [parseBitsPrefix_succ clause bits i hi]
        exact allBits_updateBitsAt _ _ _ ih
      · have htake : clause.take (i + 1) = clause := by
          apply List.take_of_length_le
          omega
        have htake' : clause.take i = clause := by
          apply List.take_of_length_le
          omega
        have hprefix : parseBitsPrefix clause bits (i + 1) =
            parseBitsPrefix clause bits i := by
          simp only [parseBitsPrefix, htake, htake']
        rw [hprefix]
        exact ih

theorem length_parseBitsPrefix_eq (clause : Clause ℕ) (bits : List WorkSymbol)
    (hbounds : ∀ literal ∈ clause, literalVar literal < bits.length) :
    ∀ i ≤ clause.length, (parseBitsPrefix clause bits i).length = bits.length := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [parseBitsPrefix_zero]
  | succ i ih =>
      intro hi
      have hilt : i < clause.length := by omega
      rw [parseBitsPrefix_succ clause bits i hilt]
      have hprev := ih (by omega)
      have hbound := hbounds clause[i] (List.getElem_mem hilt)
      rw [length_updateBitsAt _ _ _ (by rw [hprev]; exact hbound), hprev]

def parseClauseCost : Clause ℕ → Nat
  | [] => 1
  | literal :: rest => 5 * literalVar literal + 6 + parseClauseCost rest

theorem parseClauseCost_eq_sum (clause : Clause ℕ) :
    parseClauseCost clause =
      1 + (clause.map fun literal => 5 * literalVar literal + 6).sum := by
  induction clause with
  | nil => rfl
  | cons literal rest ih =>
      simp [parseClauseCost, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem loopSteps_parseClauseCost (clause : Clause ℕ) :
    loopSteps (fun i => 5 * literalVar (clause.getD i (.positive 0)) + 5)
      clause.length = parseClauseCost clause := by
  induction clause with
  | nil => rfl
  | cons literal rest ih =>
      rw [List.length_cons, loopSteps, parseClauseCost]
      have hfirst : 5 * literalVar ((literal :: rest).getD 0 (.positive 0)) + 5 = 
          5 * literalVar literal + 5 := rfl
      rw [hfirst]
      have hshift :
          (fun i => 5 * literalVar ((literal :: rest).getD (i + 1) (.positive 0)) + 5) =
            (fun i => 5 * literalVar (rest.getD i (.positive 0)) + 5) := by
        funext i
        rfl
      rw [hshift, ih]

private theorem isFormulaMark_encodeClause_tail (clause : Clause ℕ)
    (restFormula : List WorkSymbol) :
    isFormulaMark
      (((encodeClause clause).map symToWork ++ restFormula).head?) = false := by
  cases clause with
  | nil =>
      simp [encodeClause, isFormulaMark, symToWork]
  | cons literal rest =>
      cases literal <;> simp [encodeClause, encodeLiteral, isFormulaMark, symToWork]

private def parseClauseStacks (clause : Clause ℕ) (bits : List WorkSymbol)
    (restFormula : List WorkSymbol) (S : RStacks) (i : Nat) : RStacks :=
  fun q =>
    match q with
    | .input => S .input
    | .output => S .output
    | .work w =>
        match w with
        | .formula => (encodeClause (clause.drop i)).map symToWork ++ restFormula
        | .bits => parseBitsPrefix clause bits i
        | .bitTemp => []
        | _ => S (.work w)

private theorem encodeClause_drop_eq_lit (clause : Clause ℕ) {i : Nat}
    (hi : i < clause.length) :
    (encodeClause (clause.drop i)).map symToWork =
      match clause[i] with
      | .positive v => .sym .pos :: (List.replicate v WorkSymbol.mark ++
          (encodeClause (clause.drop (i + 1))).map symToWork)
      | .negative v => .sym .neg :: (List.replicate v WorkSymbol.mark ++
          (encodeClause (clause.drop (i + 1))).map symToWork) := by
  rw [List.drop_eq_getElem_cons hi]
  cases hlit : clause[i] <;>
    simp [encodeClause, encodeLiteral, List.flatMap_cons, symToWork, hlit]

theorem parseClause_exits (clause : Clause ℕ) (bits restFormula : List WorkSymbol)
    (S : RStacks)
    (hbounds : ∀ literal ∈ clause, literalVar literal < bits.length)
    (hall : AllBits bits)
    (hbits : S (.work .bits) = bits)
    (hformula : S (.work .formula) = (encodeClause clause).map symToWork ++ restFormula)
    (hbitTemp : S (.work .bitTemp) = []) :
    parseClause.Exits S (parseClauseCost clause)
      (Function.update
        (Function.update
          (Function.update S (.work .formula)
            (((encodeClause ([] : Clause ℕ)).map symToWork) ++ restFormula))
          (.work .bits) (parseBitsPrefix clause bits clause.length))
        (.work .bitTemp) []) := by
  let Sseq := parseClauseStacks clause bits restFormula S
  have hS0 : Sseq 0 = S := by
    have hdrop : clause.drop 0 = clause := by simp
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [Sseq, parseClauseStacks, hdrop, parseBitsPrefix_zero,
          hformula, hbitTemp, hbits]
  have hbody : ∀ i < clause.length,
      consumeLiteralDispatch.Exits (Sseq i)
        (5 * literalVar (clause.getD i (.positive 0)) + 5)
        (Sseq (i + 1)) := by
    intro i hi
    let tail := clause.drop (i + 1)
    let parsed := parseBitsPrefix clause bits i
    let v := literalVar (clause[i]'hi)
    have hallParsed : AllBits parsed := allBits_parseBitsPrefix clause bits hall i
    have hparsedLen : parsed.length = bits.length :=
      length_parseBitsPrefix_eq clause bits hbounds i (by omega)
    have hvlt : v < parsed.length := by
      have hb := hbounds (clause[i]'hi) (List.getElem_mem hi)
      dsimp [v, parsed]
      rw [hparsedLen]
      exact hb
    let bpre := parsed.take v
    let bdrop := parsed.drop v
    have hbdropLen : bdrop.length = parsed.length - v := List.length_drop
    have hbdropPos : 0 < bdrop.length := by omega
    cases hbdrop : bdrop with
    | nil =>
        rw [hbdrop] at hbdropPos
        simp at hbdropPos
    | cons cur bitsRest =>
        have hcurMemDrop : cur ∈ bdrop := by rw [hbdrop]; exact List.mem_cons_self
        have hcurMem : cur ∈ parsed := List.mem_of_mem_drop hcurMemDrop
        obtain ⟨p, n, hcur⟩ := hallParsed cur hcurMem
        subst hcur
        have hbpreLen : bpre.length = v := by simp [bpre, Nat.min_eq_left (Nat.le_of_lt hvlt)]
        have hsplit : parsed = bpre ++ .bit p n :: bitsRest := by
          calc
            parsed = parsed.take v ++ parsed.drop v := (List.take_append_drop v parsed).symm
            _ = bpre ++ (.bit p n :: bitsRest) := by
              rw [show parsed.drop v = .bit p n :: bitsRest by exact hbdrop]
        have hsuccBits : parseBitsPrefix clause bits (i + 1) =
            bpre ++ updatedBit (literalPositive (clause[i]'hi)) (.bit p n) :: bitsRest := by
          rw [parseBitsPrefix_succ clause bits i hi]
          change updateBitsAt (literalPositive (clause[i]'hi)) v parsed = _
          rw [hsplit, ← hbpreLen]
          exact updateBitsAt_of_split (literalPositive (clause[i]'hi)) bpre bitsRest p n
        have hdrop : clause.drop i = (clause[i]'hi) :: tail := by
          exact List.drop_eq_getElem_cons (l := clause) hi
        have hstop := isFormulaMark_encodeClause_tail tail restFormula
        have htailBits : Sseq i (.work .bits) = bpre ++ .bit p n :: bitsRest := by
          change parsed = _
          exact hsplit
        have htailTemp : Sseq i (.work .bitTemp) = [] := rfl
        cases hlit : clause[i]'hi with
        | positive w =>
            have hv : v = w := by simp [v, literalVar, Literal.var, hlit]
            have hbpreW : bpre.length = w := hbpreLen.trans hv
            have hform : Sseq i (.work .formula) =
                .sym .pos :: (List.replicate bpre.length WorkSymbol.mark ++
                  ((encodeClause tail).map symToWork ++ restFormula)) := by
              change (encodeClause (clause.drop i)).map symToWork ++ restFormula = _
              rw [hdrop]
              rw [hlit]
              simp [encodeClause, encodeLiteral, symToWork, List.append_assoc, hbpreW]
            have hdisp := consumeLiteralDispatch_pos_exits bpre bitsRest p n
              ((encodeClause tail).map symToWork ++ restFormula) (Sseq i)
              hform htailBits htailTemp hstop
            have hfinal : Function.update
                (Function.update
                  (Function.update (Sseq i) (.work .formula)
                    ((encodeClause tail).map symToWork ++ restFormula))
                  (.work .bits)
                    (bpre ++ updatedBit true (.bit p n) :: bitsRest))
                (.work .bitTemp) [] = Sseq (i + 1) := by
              funext q
              cases q with
              | input => rfl
              | output => rfl
              | work ww =>
                  cases ww with
                  | formula => simp [Sseq, parseClauseStacks, tail]
                  | bits => simp [Sseq, parseClauseStacks, hsuccBits, literalPositive, hlit]
                  | bitTemp => simp [Sseq, parseClauseStacks]
                  | _ => simp [Sseq, parseClauseStacks, Function.update_of_ne]
            have hcost : 5 * bpre.length + 5 =
                5 * literalVar (clause.getD i (.positive 0)) + 5 := by
              calc
                5 * bpre.length + 5 = 5 * v + 5 := by rw [hbpreLen]
                _ = 5 * literalVar (clause.getD i (.positive 0)) + 5 := by
                  rw [List.getD_eq_getElem clause (.positive 0) hi, hlit]
                  simp [hv, literalVar, Literal.var]
            rw [hcost] at hdisp
            rw [← hfinal]
            simpa [literalPositive] using hdisp
        | negative w =>
            have hv : v = w := by simp [v, literalVar, Literal.var, hlit]
            have hbpreW : bpre.length = w := hbpreLen.trans hv
            have hform : Sseq i (.work .formula) =
                .sym .neg :: (List.replicate bpre.length WorkSymbol.mark ++
                  ((encodeClause tail).map symToWork ++ restFormula)) := by
              change (encodeClause (clause.drop i)).map symToWork ++ restFormula = _
              rw [hdrop]
              rw [hlit]
              simp [encodeClause, encodeLiteral, symToWork, List.append_assoc, hbpreW]
            have hdisp := consumeLiteralDispatch_neg_exits bpre bitsRest p n
              ((encodeClause tail).map symToWork ++ restFormula) (Sseq i)
              hform htailBits htailTemp hstop
            have hfinal : Function.update
                (Function.update
                  (Function.update (Sseq i) (.work .formula)
                    ((encodeClause tail).map symToWork ++ restFormula))
                  (.work .bits)
                    (bpre ++ updatedBit false (.bit p n) :: bitsRest))
                (.work .bitTemp) [] = Sseq (i + 1) := by
              funext q
              cases q with
              | input => rfl
              | output => rfl
              | work ww =>
                  cases ww with
                  | formula => simp [Sseq, parseClauseStacks, tail]
                  | bits => simp [Sseq, parseClauseStacks, hsuccBits, literalPositive, hlit]
                  | bitTemp => simp [Sseq, parseClauseStacks]
                  | _ => simp [Sseq, parseClauseStacks, Function.update_of_ne]
            have hcost : 5 * bpre.length + 5 =
                5 * literalVar (clause.getD i (.positive 0)) + 5 := by
              calc
                5 * bpre.length + 5 = 5 * v + 5 := by rw [hbpreLen]
                _ = 5 * literalVar (clause.getD i (.positive 0)) + 5 := by
                  rw [List.getD_eq_getElem clause (.positive 0) hi, hlit]
                  simp [hv, literalVar, Literal.var]
            rw [hcost] at hdisp
            rw [← hfinal]
            simpa [literalPositive] using hdisp
  have hcont : ∀ i < clause.length,
      isBeforeClauseEnd (Sseq i (.work .formula)).head? = true := by
    intro i hi
    change isBeforeClauseEnd
      (((encodeClause (clause.drop i)).map symToWork ++ restFormula).head?) = true
    rw [List.drop_eq_getElem_cons hi]
    cases hlit : clause[i]'hi <;>
      simp [Sseq, parseClauseStacks, encodeClause,
        encodeLiteral, List.flatMap_cons, symToWork, isBeforeClauseEnd]
  have hstop : isBeforeClauseEnd (Sseq clause.length (.work .formula)).head? = false := by
    simp [Sseq, parseClauseStacks, isBeforeClauseEnd, encodeClause, symToWork]
  have hloop := peekLoop_exits .formula isBeforeClauseEnd consumeLiteralDispatch
    clause.length Sseq
    (fun i => 5 * literalVar (clause.getD i (.positive 0)) + 5)
    hbody hcont hstop
  have hcost : loopSteps
      (fun i => 5 * literalVar (clause.getD i (.positive 0)) + 5) clause.length =
      parseClauseCost clause := by
    exact loopSteps_parseClauseCost clause
  rw [hcost] at hloop
  have hS0' : Sseq 0 = S := hS0
  rw [hS0'] at hloop
  have hfinal : Sseq clause.length =
      Function.update
        (Function.update
          (Function.update S (.work .formula)
            (((encodeClause ([] : Clause ℕ)).map symToWork) ++ restFormula))
          (.work .bits) (parseBitsPrefix clause bits clause.length))
        (.work .bitTemp) [] := by
    funext q
    cases q with
    | input => simp [Sseq, parseClauseStacks]
    | output => simp [Sseq, parseClauseStacks]
    | work w =>
        cases w <;> simp [Sseq, parseClauseStacks, Function.update_of_ne, parseBitsPrefix_zero]
  rw [hfinal] at hloop
  simpa [parseClause] using hloop

/-! ## Meaning of the parsed occurrence bits -/

/-- A width-`width` bit vector recording both polarities at every variable. -/
def bitsOfClause (width : Nat) (clause : Clause ℕ) : List WorkSymbol :=
  List.ofFn fun j : Fin width =>
    .bit (hasPositiveAt clause j.val) (hasNegativeAt clause j.val)

/-- An all-false initial bit vector. -/
def falseBits (width : Nat) : List WorkSymbol :=
  List.ofFn fun _ : Fin width => .bit false false

@[simp] theorem bitsOfClause_length (width : Nat) (clause : Clause ℕ) :
    (bitsOfClause width clause).length = width := by
  simp [bitsOfClause]

@[simp] theorem falseBits_length (width : Nat) : (falseBits width).length = width := by
  simp [falseBits]

theorem bitsOfClause_nil (width : Nat) :
    bitsOfClause width [] = falseBits width := by
  simp [bitsOfClause, falseBits, hasPositiveAt, hasNegativeAt]

theorem hasPositiveAt_cons (literal : Literal ℕ) (rest : Clause ℕ) (j : Nat) :
    hasPositiveAt (literal :: rest) j =
      (decide (literalVar literal = j) && literalPositive literal ||
        hasPositiveAt rest j) := by
  cases literal <;> simp [hasPositiveAt, literalPositive, List.any_cons]

theorem hasNegativeAt_cons (literal : Literal ℕ) (rest : Clause ℕ) (j : Nat) :
    hasNegativeAt (literal :: rest) j =
      (decide (literalVar literal = j) && !literalPositive literal ||
        hasNegativeAt rest j) := by
  cases literal <;> simp [hasNegativeAt, literalPositive, List.any_cons]

theorem hasPositiveAt_reverse (clause : Clause ℕ) (j : Nat) :
    hasPositiveAt clause.reverse j = hasPositiveAt clause j := by
  simp [hasPositiveAt, List.any_reverse]

theorem hasNegativeAt_reverse (clause : Clause ℕ) (j : Nat) :
    hasNegativeAt clause.reverse j = hasNegativeAt clause j := by
  simp [hasNegativeAt, List.any_reverse]

theorem updateBitsAt_eq_split (positive : Bool) (v : Nat) (bits : List WorkSymbol)
    (hv : v < bits.length) :
    updateBitsAt positive v bits =
      bits.take v ++ updatedBit positive (bits[v]'hv) :: bits.drop (v + 1) := by
  unfold updateBitsAt
  rw [List.drop_eq_getElem_cons hv]

theorem updateBitsAt_bitsOfClause (width : Nat) (clause : Clause ℕ)
    (literal : Literal ℕ) (hv : literalVar literal < width) :
    updateBitsAt (literalPositive literal) (literalVar literal)
        (bitsOfClause width clause) =
      bitsOfClause width (literal :: clause) := by
  have hvlen : literalVar literal < (bitsOfClause width clause).length := by
    simpa using hv
  have hlen : (updateBitsAt (literalPositive literal) (literalVar literal)
      (bitsOfClause width clause)).length = width := by
    rw [length_updateBitsAt _ _ _ hvlen, bitsOfClause_length]
  have htakeLen : ((bitsOfClause width clause).take (literalVar literal)).length =
      literalVar literal := by
    simp [Nat.min_eq_left (Nat.le_of_lt hv)]
  apply List.ext_getElem?
  intro i
  have hold {j : Nat} (hj : j < width) :
      (bitsOfClause width clause)[j]? =
        some (.bit (hasPositiveAt clause j) (hasNegativeAt clause j)) := by
    simp [bitsOfClause, List.getElem?_ofFn, hj]
  have hnew {j : Nat} (hj : j < width) :
      (bitsOfClause width (literal :: clause))[j]? =
        some (.bit (hasPositiveAt (literal :: clause) j)
          (hasNegativeAt (literal :: clause) j)) := by
    simp [bitsOfClause, List.getElem?_ofFn, hj]
  have hbitOld : (bitsOfClause width clause)[literalVar literal]'hvlen =
      .bit (hasPositiveAt clause (literalVar literal))
        (hasNegativeAt clause (literalVar literal)) := by
    have hq := hold hv
    rw [List.getElem?_eq_getElem hvlen] at hq
    exact Option.some.inj hq
  by_cases hiv : i < width
  · rw [updateBitsAt_eq_split _ _ _ hvlen]
    rw [List.getElem?_append]
    by_cases hlt : i < literalVar literal
    · rw [if_pos (by simpa [htakeLen] using hlt)]
      rw [List.getElem?_take, if_pos hlt]
      rw [hold hiv, hnew hiv]
      simp [hasPositiveAt_cons, hasNegativeAt_cons, literalPositive, Bool.or_comm,
        decide_eq_false (by omega : literalVar literal ≠ i)]
    · rw [if_neg (by simpa [htakeLen] using hlt)]
      simp only [htakeLen]
      by_cases heq : i = literalVar literal
      · subst i
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [hbitOld, hnew hiv]
        simp [updatedBit, hasPositiveAt_cons, hasNegativeAt_cons, literalPositive,
          Bool.or_comm]
      · have hvlt : literalVar literal < i := by omega
        have hidx : i - literalVar literal =
            (i - (literalVar literal + 1)) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ, List.getElem?_drop]
        have hsum : literalVar literal + 1 + (i - (literalVar literal + 1)) = i := by omega
        rw [hsum, hold hiv, hnew hiv]
        simp [hasPositiveAt_cons, hasNegativeAt_cons, literalPositive, Bool.or_comm,
          decide_eq_false (by omega : literalVar literal ≠ i)]
  · rw [List.getElem?_eq_none (by rw [hlen]; omega)]
    rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp hiv)]

theorem foldl_updateBitsAt_bitsOfClause (width : Nat) (clause base : Clause ℕ)
    (hbounds : ∀ literal ∈ clause, literalVar literal < width) :
    clause.foldl
        (fun bs literal => updateBitsAt (literalPositive literal)
          (literalVar literal) bs)
        (bitsOfClause width base) =
      bitsOfClause width (clause.reverse ++ base) := by
  induction clause generalizing base with
  | nil => simp
  | cons literal rest ih =>
      rw [List.foldl_cons]
      have hlit : literalVar literal < width := hbounds literal (by simp)
      rw [updateBitsAt_bitsOfClause width base literal hlit]
      rw [ih (literal :: base) (fun l hl => hbounds l (by simp [hl]))]
      simp [List.reverse_cons, List.append_assoc]

theorem parseClause_bits_eq (clause : Clause ℕ) (width : Nat)
    (hbounds : ∀ literal ∈ clause, literalVar literal < width) :
    parseBitsPrefix clause (falseBits width) clause.length =
      bitsOfClause width clause := by
  have hlen : ¬ clause.length < clause.length := Nat.lt_irrefl _
  have htake : clause.take clause.length = clause := List.take_length
  unfold parseBitsPrefix
  rw [htake]
  rw [← bitsOfClause_nil width]
  rw [foldl_updateBitsAt_bitsOfClause width clause [] hbounds]
  unfold bitsOfClause
  congr 1
  funext j
  simp [hasPositiveAt_reverse, hasNegativeAt_reverse]

/-! ## Building the macro-kind row from parsed bits -/

/-- The scan kind selected by one `(positive, negative)` occurrence bit. -/
def kindOfBit : WorkSymbol → ScanKind
  | .bit true _ => .positive
  | .bit false true => .negative
  | _ => .none

/-- Work symbols prepended to `.kinds` for one incidence bit. -/
def bitKindPair : WorkSymbol → List WorkSymbol
  | .bit p n => [.kind .none, .kind (kindOfBit (.bit p n))]
  | _ => []

/-- Optional mixed-polarity marker produced by one incidence bit. -/
def bitMixedMarker : WorkSymbol → List WorkSymbol
  | .bit true true => [.flag]
  | _ => []

def bitsToKindsHandler : WorkSymbol → RRoutine
  | .bit p n => seq (pushWork .kinds (bitKindPair (.bit p n)))
      (pushWork .mixedFlag (bitMixedMarker (.bit p n)))
  | _ => skip

def bitsToKindsLoop : RRoutine :=
  loop (.work .bitsRev) (dispatch (.work .bitsRev) bitsToKindsHandler)

theorem flatMap_bitKindPair_length (bs : List WorkSymbol) (hall : AllBits bs) :
    (bs.flatMap bitKindPair).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have hrest : AllBits rest := by
        intro x hx
        exact hall x (by simp [hx])
      obtain ⟨p, n, hb⟩ := hall b (by simp)
      subst hb
      simp [bitKindPair, ih hrest]
      omega

private theorem bitsToKindsHandler_bit_exits (p n : Bool) (S : RStacks) :
    (bitsToKindsHandler (.bit p n)).Exits S 2
      (Function.update
        (Function.update S (.work .kinds) (bitKindPair (.bit p n) ++ S (.work .kinds)))
        (.work .mixedFlag) (bitMixedMarker (.bit p n) ++ S (.work .mixedFlag))) := by
  have h1 := pushWork_exits .kinds (bitKindPair (.bit p n)) S
  let S1 := Function.update S (.work .kinds)
    (bitKindPair (.bit p n) ++ S (.work .kinds))
  have h1' : (pushWork .kinds (bitKindPair (.bit p n))).Exits S 1 S1 := h1
  have h2 := pushWork_exits .mixedFlag (bitMixedMarker (.bit p n)) S1
  have hcomb := seq_exits _ _ h1' h2
  have hfinal : Function.update S1 (.work .mixedFlag)
      (bitMixedMarker (.bit p n) ++ S1 (.work .mixedFlag)) =
      Function.update
        (Function.update S (.work .kinds) (bitKindPair (.bit p n) ++ S (.work .kinds)))
        (.work .mixedFlag) (bitMixedMarker (.bit p n) ++ S (.work .mixedFlag)) := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [S1, Function.update_of_ne]
  rw [hfinal] at hcomb
  simpa [bitsToKindsHandler, Nat.add_assoc] using hcomb

private def bitLoopStacks (S : RStacks) (bs : List WorkSymbol) (i : Nat) : RStacks :=
  Function.update
    (Function.update
      (Function.update S (.work .bitsRev) (bs.drop i))
      (.work .kinds) ((bs.take i).reverse.flatMap bitKindPair ++ S (.work .kinds)))
    (.work .mixedFlag)
    ((bs.take i).reverse.flatMap bitMixedMarker ++ S (.work .mixedFlag))

private theorem bitLoopStacks_succ (S : RStacks) (bs : List WorkSymbol) (i : Nat)
    (hi : i < bs.length) :
    bitLoopStacks S bs (i + 1) =
      Function.update
        (Function.update
          (Function.update (bitLoopStacks S bs i) (.work .bitsRev) (bs.drop (i + 1)))
          (.work .kinds)
            (bitKindPair bs[i] ++ (bitLoopStacks S bs i (.work .kinds))))
        (.work .mixedFlag)
        (bitMixedMarker bs[i] ++ (bitLoopStacks S bs i (.work .mixedFlag))) := by
  funext q
  cases q with
  | input => simp [bitLoopStacks]
  | output => simp [bitLoopStacks]
  | work w =>
      have htake : bs.take (i + 1) = bs.take i ++ [bs[i]'hi] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]
        simp
      cases w with
      | bitsRev => simp [bitLoopStacks]
      | kinds =>
          change (bs.take (i + 1)).reverse.flatMap bitKindPair ++ S (.work .kinds) =
            bitKindPair bs[i] ++ ((bs.take i).reverse.flatMap bitKindPair ++
              S (.work .kinds))
          rw [htake]
          simp only [List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.flatMap_cons, List.flatMap_append,
            List.flatMap_singleton, List.append_assoc]
      | mixedFlag =>
          change (bs.take (i + 1)).reverse.flatMap bitMixedMarker ++
              S (.work .mixedFlag) =
            bitMixedMarker bs[i] ++ ((bs.take i).reverse.flatMap bitMixedMarker ++
              S (.work .mixedFlag))
          rw [htake]
          simp only [List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.flatMap_cons, List.flatMap_append,
            List.flatMap_singleton, List.append_assoc]
      | _ => simp [bitLoopStacks, Function.update_of_ne]

theorem bitsToKindsLoop_exits (bs : List WorkSymbol) (S : RStacks)
    (hall : AllBits bs) (hbitsRev : S (.work .bitsRev) = bs) :
    bitsToKindsLoop.Exits S (4 * bs.length + 1)
      (Function.update
        (Function.update
          (Function.update S (.work .bitsRev) [])
          (.work .kinds) (bs.reverse.flatMap bitKindPair ++ S (.work .kinds)))
        (.work .mixedFlag)
        (bs.reverse.flatMap bitMixedMarker ++ S (.work .mixedFlag))) := by
  have hbody : ∀ i < bs.length,
      (dispatch (.work .bitsRev) bitsToKindsHandler).Exits
        (bitLoopStacks S bs i) 3 (bitLoopStacks S bs (i + 1)) := by
    intro i hi
    have hex : ∃ p n, bs[i]'hi = .bit p n :=
      hall (bs[i]'hi) (List.getElem_mem hi)
    obtain ⟨p, n, hbit⟩ := hex
    have hsplit : bs.drop i = .bit p n :: bs.drop (i + 1) := by
      simpa [hbit] using List.drop_eq_getElem_cons (l := bs) hi
    have hstate : bitLoopStacks S bs i (.work .bitsRev) = .bit p n :: bs.drop (i + 1) := by
      simp [bitLoopStacks, hbitsRev, hsplit]
    let S' := Function.update (bitLoopStacks S bs i) (.work .bitsRev) (bs.drop (i + 1))
    have hhandler := bitsToKindsHandler_bit_exits p n S'
    have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .bitsRev)
      bitsToKindsHandler (bitLoopStacks S bs i) (.bit p n) (bs.drop (i + 1)) hstate hhandler
    have hnext := bitLoopStacks_succ S bs i hi
    have hfinal : Function.update
        (Function.update S' (.work .kinds)
          (bitKindPair (.bit p n) ++ S' (.work .kinds)))
        (.work .mixedFlag)
        (bitMixedMarker (.bit p n) ++ S' (.work .mixedFlag)) =
        bitLoopStacks S bs (i + 1) := by
      rw [hnext]
      funext q
      cases q with
      | input => simp [S']
      | output => simp [S']
      | work w =>
          cases w <;> simp [S', hbit, Function.update_of_ne]
    rw [hfinal] at hdisp
    simpa [bitsToKindsLoop, Nat.add_comm] using hdisp
  have hloop := loop_exits (.work .bitsRev) (dispatch (.work .bitsRev) bitsToKindsHandler)
    bs.length (bitLoopStacks S bs) (fun _ => 3) hbody
    (fun i hi => by
      intro h
      simp [bitLoopStacks, List.drop_eq_nil_iff] at h
      omega)
    (by simp [bitLoopStacks])
  have hstart : bitLoopStacks S bs 0 = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [bitLoopStacks, hbitsRev, Function.update_of_ne]
  have hfinish : bitLoopStacks S bs bs.length =
      Function.update
        (Function.update
          (Function.update S (.work .bitsRev) [])
          (.work .kinds) (bs.reverse.flatMap bitKindPair ++ S (.work .kinds)))
        (.work .mixedFlag)
        (bs.reverse.flatMap bitMixedMarker ++ S (.work .mixedFlag)) := by
    funext q
    cases q with
    | input => simp [bitLoopStacks]
    | output => simp [bitLoopStacks]
    | work w =>
        cases w <;> simp [bitLoopStacks, Function.update_of_ne]
  rw [hstart, hfinish] at hloop
  have hsteps : loopSteps (fun _ => 3) bs.length = 4 * bs.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  simpa [bitsToKindsLoop] using hloop

/-! ## Completing the macro-kind row -/

def buildNoneKinds : RRoutine :=
  seq (copyWork .blockCols .macroCols .scratch)
    (seq (repeatPush .macroCols .kinds
        [WorkSymbol.kind .none, WorkSymbol.kind .none])
      (pushWork .kinds
        [WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none]))

private theorem flatten_replicate_none_pair (width : Nat) :
    (List.replicate width
      ([WorkSymbol.kind .none, WorkSymbol.kind .none] : List WorkSymbol)).flatten =
      List.replicate (2 * width) (WorkSymbol.kind .none) := by
  induction width with
  | zero => rfl
  | succ width ih =>
      rw [List.replicate_succ, List.flatten_cons]
      change ([WorkSymbol.kind .none, WorkSymbol.kind .none] : List WorkSymbol) ++
        (List.replicate width
          ([WorkSymbol.kind .none, WorkSymbol.kind .none] : List WorkSymbol)).flatten = _
      rw [ih]
      have hlen : 2 * (width + 1) = 2 + 2 * width := by omega
      rw [hlen, List.replicate_add]
      rfl

theorem buildNoneKinds_exits (width : Nat) (S : RStacks)
    (hrows : S (.work .blockCols) = marks width)
    (hkinds : S (.work .kinds) = [])
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = []) :
    buildNoneKinds.Exits S (7 * width + 4)
      (Function.update S (.work .kinds)
        ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none] ++
          List.replicate (2 * width) (WorkSymbol.kind .none))) := by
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
    simpa [S2, repeatPushStacks, flatten_replicate_none_pair, hkindsS1, hkinds,
      Function.update_of_ne]
      using h2
  have h3 := pushWork_exits .kinds
    [WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none] S2
  let S3 := Function.update S2 (.work .kinds)
    ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none] ++
      List.replicate (2 * width) (WorkSymbol.kind .none))
  have h3' : (pushWork .kinds
      [WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none]).Exits
      S2 1 S3 := by
    simpa [S3, S2] using h3
  have hcomb := seq_exits _ _ h1' (seq_exits _ _ h2' h3')
  have hfinal : S3 = Function.update S (.work .kinds)
      ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none, WorkSymbol.kind .none] ++
        List.replicate (2 * width) (WorkSymbol.kind .none)) := by
    funext q
    cases q with
    | input => simp [S3, S2, S1]
    | output => simp [S3, S2, S1]
    | work w =>
        cases w <;> simp [S3, S2, S1, hmacro, Function.update_of_ne]
  rw [hfinal] at hcomb
  unfold buildNoneKinds
  convert hcomb using 1
  omega

/-- Turn parsed occurrence bits into the macro-kind row of one even clause row. -/
def prepareEvenKinds : RRoutine :=
  seq (pushWork .kinds
      [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue])
    (seq (moveAll (.work .bits) (.work .bitsRev) id (.bit false false))
      (seq bitsToKindsLoop
        (emptyBranch .mixedFlag
          (pushWork .kinds [WorkSymbol.kind .anchorFalse])
          (seq (drain (.work .mixedFlag))
            (seq (drain (.work .kinds)) buildNoneKinds)))))

theorem prepareEvenKinds_nonmixed_exits (width : Nat) (bs : List WorkSymbol)
    (S : RStacks)
    (hlen : bs.length = width)
    (hall : AllBits bs)
    (hbits : S (.work .bits) = bs)
    (hbitsRev : S (.work .bitsRev) = [])
    (hkinds : S (.work .kinds) = [])
    (hmixed : S (.work .mixedFlag) = [])
    (hbitTemp : S (.work .bitTemp) = [])
    (hblock : S (.work .blockCols) = marks width)
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = [])
    (hnoMixed : bs.flatMap bitMixedMarker = []) :
    prepareEvenKinds.Exits S (6 * width + 5)
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S (.work .bits) [])
                (.work .bitsRev) [])
              (.work .mixedFlag) [])
            (.work .bitTemp) [])
          (.work .kinds)
          ([WorkSymbol.kind .anchorFalse] ++ bs.flatMap bitKindPair ++
            [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]))
        (.work .macroCols) []) := by
  let S0 := S
  let S1 := Function.update S0 (.work .kinds)
    ([WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue])
  have h1 := pushWork_exits .kinds
    [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue] S0
  have h1' : (pushWork .kinds
      [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]).Exits S0 1 S1 := by
    have hkS0 : S0 (.work .kinds) = [] := by simpa [S0] using hkinds
    simpa [S1, hkS0] using h1
  have hne : MachineStack.work .bits ≠ MachineStack.work .bitsRev :=
    work_ne (by decide)
  have h2 := moveAll_exits (Γ := MachineAlphabet) (.work .bits) (.work .bitsRev)
    hne id (.bit false false) S1
  let S2 := Function.update (Function.update S1 (.work .bits) []) (.work .bitsRev) bs.reverse
  have h2' : (moveAll (.work .bits) (.work .bitsRev) id (.bit false false)).Exits
      S1 (2 * width + 1) S2 := by
    have hbitsS1 : S1 (.work .bits) = bs := by
      simpa [S1, S0, Function.update_of_ne] using hbits
    have hrevS1 : S1 (.work .bitsRev) = [] := by
      simp [S1, S0, hbitsRev, Function.update_of_ne]
    rw [hbitsS1, hrevS1] at h2
    simpa [S2, hlen] using h2
  have hallBs : AllBits (bs.reverse) := by
    intro b hb
    exact hall b (List.mem_reverse.mp hb)
  have hbitsRevS2 : S2 (.work .bitsRev) = bs.reverse := by simp [S2]
  have h3 := bitsToKindsLoop_exits bs.reverse S2 hallBs hbitsRevS2
  let K3 : List WorkSymbol :=
    bs.flatMap bitKindPair ++ [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]
  let M3 : List WorkSymbol := bs.flatMap bitMixedMarker
  have h3' : bitsToKindsLoop.Exits S2 (4 * width + 1)
      (Function.update
        (Function.update
          (Function.update S2 (.work .bitsRev) [])
          (.work .kinds) K3)
        (.work .mixedFlag) M3) := by
    simpa [K3, M3, hlen, hnoMixed, List.reverse_reverse, S2, S1, S0, hkinds, hmixed,
      hbitsRev, Function.update_of_ne, Function.update_comm hne] using h3
  let S3 := Function.update
    (Function.update
      (Function.update S2 (.work .bitsRev) [])
      (.work .kinds) K3)
    (.work .mixedFlag) M3
  have hmixedS3 : S3 (.work .mixedFlag) = [] := by simp [S3, M3, hnoMixed]
  have hM3 : M3 = [] := by simpa [M3] using hnoMixed
  have h4 := emptyBranch_exits_empty .mixedFlag
    (pushWork .kinds [WorkSymbol.kind .anchorFalse])
    (seq (drain (.work .mixedFlag)) (seq (drain (.work .kinds)) buildNoneKinds))
    S3 1 _ hmixedS3
    (pushWork_exits .kinds [WorkSymbol.kind .anchorFalse] S3)
  have h4' : (emptyBranch .mixedFlag
      (pushWork .kinds [WorkSymbol.kind .anchorFalse])
      (seq (drain (.work .mixedFlag)) (seq (drain (.work .kinds)) buildNoneKinds))).Exits
      S3 2
      (Function.update S3 (.work .kinds)
        ([WorkSymbol.kind .anchorFalse] ++ S3 (.work .kinds))) := by
    simpa using h4
  have hcomb := seq_exits _ _ h1'
    (seq_exits _ _ h2' (seq_exits _ _ h3' h4'))
  have hfinal : Function.update S3 (.work .kinds)
      ([WorkSymbol.kind .anchorFalse] ++ S3 (.work .kinds)) =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S (.work .bits) [])
                (.work .bitsRev) [])
              (.work .mixedFlag) [])
            (.work .bitTemp) [])
          (.work .kinds)
          ([WorkSymbol.kind .anchorFalse] ++ bs.flatMap bitKindPair ++
            [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]))
        (.work .macroCols) [] := by
    funext q
    cases q with
    | input => simp [S3, S2, S1, S0]
    | output => simp [S3, S2, S1, S0]
    | work w =>
        cases w <;> simp [S3, S2, S1, S0, K3, M3, hM3, hkinds, hmixed, hbitTemp,
          hbitsRev, hmacro, Function.update_of_ne]
  rw [hfinal] at hcomb
  have hsteps : 1 + (2 * width + 1 + (4 * width + 1 + 2)) = 6 * width + 5 := by omega
  unfold prepareEvenKinds
  convert hcomb using 1
  · exact hsteps.symm

set_option maxHeartbeats 1000000 in
theorem prepareEvenKinds_mixed_exits (width : Nat) (bs : List WorkSymbol)
    (S : RStacks)
    (hlen : bs.length = width)
    (hall : AllBits bs)
    (hbits : S (.work .bits) = bs)
    (hbitsRev : S (.work .bitsRev) = [])
    (hkinds : S (.work .kinds) = [])
    (hmixed : S (.work .mixedFlag) = [])
    (hbitTemp : S (.work .bitTemp) = [])
    (hblock : S (.work .blockCols) = marks width)
    (hmacro : S (.work .macroCols) = [])
    (hscratch : S (.work .scratch) = [])
    (hsome : bs.flatMap bitMixedMarker ≠ []) :
    prepareEvenKinds.Exits S (17 * width +
        2 * (bs.flatMap bitMixedMarker).length + 14)
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S (.work .bits) [])
                (.work .bitsRev) [])
              (.work .mixedFlag) [])
            (.work .bitTemp) [])
          (.work .kinds)
          ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none,
              WorkSymbol.kind .none] ++
            List.replicate (2 * width) (WorkSymbol.kind .none)))
        (.work .macroCols) []) := by
  let S0 := S
  let S1 := Function.update S0 (.work .kinds)
    ([WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue])
  have h1 := pushWork_exits .kinds
    [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue] S0
  have h1' : (pushWork .kinds
      [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]).Exits S0 1 S1 := by
    have hkS0 : S0 (.work .kinds) = [] := by simpa [S0] using hkinds
    simpa [S1, hkS0] using h1
  have hne : MachineStack.work .bits ≠ MachineStack.work .bitsRev :=
    work_ne (by decide)
  have h2 := moveAll_exits (Γ := MachineAlphabet) (.work .bits) (.work .bitsRev)
    hne id (.bit false false) S1
  let S2 := Function.update (Function.update S1 (.work .bits) []) (.work .bitsRev) bs.reverse
  have h2' : (moveAll (.work .bits) (.work .bitsRev) id (.bit false false)).Exits
      S1 (2 * width + 1) S2 := by
    have hbitsS1 : S1 (.work .bits) = bs := by
      simpa [S1, S0, Function.update_of_ne] using hbits
    have hrevS1 : S1 (.work .bitsRev) = [] := by
      simp [S1, S0, hbitsRev, Function.update_of_ne]
    rw [hbitsS1, hrevS1] at h2
    simpa [S2, hlen] using h2
  have hallBs : AllBits (bs.reverse) := by
    intro b hb
    exact hall b (List.mem_reverse.mp hb)
  have hbitsRevS2 : S2 (.work .bitsRev) = bs.reverse := by simp [S2]
  have h3 := bitsToKindsLoop_exits bs.reverse S2 hallBs hbitsRevS2
  let K3 : List WorkSymbol :=
    bs.flatMap bitKindPair ++ [WorkSymbol.kind .none, WorkSymbol.kind .anchorTrue]
  let M3 : List WorkSymbol := bs.flatMap bitMixedMarker
  have h3' : bitsToKindsLoop.Exits S2 (4 * width + 1)
      (Function.update
        (Function.update
          (Function.update S2 (.work .bitsRev) [])
          (.work .kinds) K3)
        (.work .mixedFlag) M3) := by
    simpa [K3, M3, hlen, List.reverse_reverse, S2, S1, S0, hkinds, hmixed,
      hbitsRev, Function.update_of_ne, Function.update_comm hne] using h3
  let S3 := Function.update
    (Function.update
      (Function.update S2 (.work .bitsRev) [])
      (.work .kinds) K3)
    (.work .mixedFlag) M3
  have hmixedS3 : S3 (.work .mixedFlag) ≠ [] := by simpa [S3, M3] using hsome
  have hkindLen : (S3 (.work .kinds)).length = 2 * width + 2 := by
    simp only [S3, Function.update_self]
    simp [K3, flatMap_bitKindPair_length bs hall, hlen]
  have hmid := seq_exits (drain (.work .mixedFlag))
    (seq (drain (.work .kinds)) buildNoneKinds)
    (drain_exits (.work .mixedFlag) S3)
    (seq_exits (drain (.work .kinds)) buildNoneKinds
      (drain_exits (.work .kinds) (Function.update S3 (.work .mixedFlag) []))
      (buildNoneKinds_exits width
        (Function.update (Function.update S3 (.work .mixedFlag) []) (.work .kinds) [])
        (by simpa [S3, S2, S1, S0, hblock, Function.update_of_ne] using hblock)
        (by simp)
        (by simp [S3, S2, S1, S0, hmacro, Function.update_of_ne])
        (by simp [S3, S2, S1, S0, hscratch, Function.update_of_ne])))
  have h4 := emptyBranch_exits_nonempty .mixedFlag
    (pushWork .kinds [WorkSymbol.kind .anchorFalse])
    (seq (drain (.work .mixedFlag)) (seq (drain (.work .kinds)) buildNoneKinds))
    S3 _ _ hmixedS3 hmid
  have h4steps : (2 * (S3 (.work .mixedFlag)).length + 1) +
      (2 * (Function.update S3 (.work .mixedFlag) [] (.work .kinds)).length + 1 +
        (7 * width + 4)) + 1 = 11 * width + 2 * M3.length + 11 := by
    have hk : (Function.update S3 (.work .mixedFlag) [] (.work .kinds)).length =
        2 * width + 2 := by simpa using hkindLen
    have hm : (S3 (.work .mixedFlag)).length = M3.length := by simp [S3]
    rw [hk, hm]
    ring
  have h4' : (emptyBranch .mixedFlag
      (pushWork .kinds [WorkSymbol.kind .anchorFalse])
      (seq (drain (.work .mixedFlag)) (seq (drain (.work .kinds)) buildNoneKinds))).Exits
      S3 (11 * width + 2 * M3.length + 11)
      (Function.update
        (Function.update
          (Function.update S3 (.work .mixedFlag) [])
          (.work .kinds) [])
        (.work .kinds)
        ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none,
            WorkSymbol.kind .none] ++
          List.replicate (2 * width) (WorkSymbol.kind .none))) := by
    rw [← h4steps]
    exact h4
  have hcomb := seq_exits _ _ h1'
    (seq_exits _ _ h2' (seq_exits _ _ h3' h4'))
  have hfinal : Function.update
      (Function.update
        (Function.update S3 (.work .mixedFlag) [])
        (.work .kinds) [])
      (.work .kinds)
      ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none,
          WorkSymbol.kind .none] ++
        List.replicate (2 * width) (WorkSymbol.kind .none)) =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update S (.work .bits) [])
                (.work .bitsRev) [])
              (.work .mixedFlag) [])
            (.work .bitTemp) [])
          (.work .kinds)
          ([WorkSymbol.kind .anchorFalse, WorkSymbol.kind .none,
              WorkSymbol.kind .none] ++
            List.replicate (2 * width) (WorkSymbol.kind .none)))
        (.work .macroCols) [] := by
    funext q
    cases q with
    | input => simp [S3, S2, S1, S0]
    | output => simp [S3, S2, S1, S0]
    | work w =>
        cases w <;> simp [S3, S2, S1, S0, K3, M3, hkinds, hmixed, hbitTemp,
          hbitsRev, hmacro, Function.update_of_ne]
  rw [hfinal] at hcomb
  have hsteps : 1 + (2 * width + 1 + (4 * width + 1 +
      (11 * width + 2 * M3.length + 11))) =
      17 * width + 2 * (bs.flatMap bitMixedMarker).length + 14 := by
    simp [M3]
    omega
  unfold prepareEvenKinds
  convert hcomb using 1
  · exact hsteps.symm

/-! ## Emitting rendered macro-block chunks -/

def fineRowChunks (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) : List Token :=
  ks.flatMap fun k => blockRowChunk family k rr true

def fineRowTokens (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) : List Token :=
  (fineRowChunks family ks rr).dropLast

theorem blockRowTokens_length (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) :
    (blockRowTokens family kind rr).length = blockFineExtent := by
  unfold blockRowTokens
  simp only [List.length_ofFn]

theorem blockRowChunk_length (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) (withGap : Bool) :
    (blockRowChunk family kind rr withGap).length =
      blockFineExtent + if withGap then 1 else 0 := by
  by_cases h : withGap = true <;> simp [blockRowChunk, blockRowTokens_length, h, blockFineExtent]

@[simp] theorem fineRowChunks_length (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) :
    (fineRowChunks family ks rr).length = 672 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      simp [fineRowChunks, List.length_flatMap, blockRowChunk_length, blockFineExtent, ih]
      ring

@[simp] theorem fineRowTokens_length (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) :
    (fineRowTokens family ks rr).length = 672 * ks.length - 1 := by
  simp [fineRowTokens, fineRowChunks_length]

def emitKindChunkHandler (family : ScanBlockFamily) (rr : Fin blockFineExtent) :
    WorkSymbol → RRoutine
  | .kind k => pushWork .rev (blockRowChunkWork family k rr true)
  | _ => skip

def emitKindChunks (family : ScanBlockFamily) (rr : Fin blockFineExtent) : RRoutine :=
  loop (.work .rowCopy)
    (dispatch (.work .rowCopy) (emitKindChunkHandler family rr))

private theorem emitKindChunkHandler_exits (family : ScanBlockFamily)
    (rr : Fin blockFineExtent) (k : ScanKind) (S : RStacks) :
    (emitKindChunkHandler family rr (.kind k)).Exits S 1
      (Function.update S (.work .rev)
        (blockRowChunkWork family k rr true ++ S (.work .rev))) := by
  simpa [emitKindChunkHandler, blockRowChunkWork] using
    pushWork_exits .rev (blockRowChunkWork family k rr true) S

private def emitChunksState (family : ScanBlockFamily) (rr : Fin blockFineExtent)
    (S : RStacks) (ks : List ScanKind) (i : Nat) : RStacks :=
  Function.update
    (Function.update S (.work .rowCopy) ((ks.drop i).map WorkSymbol.kind))
    (.work .rev)
    ((workTokens (fineRowChunks family (ks.take i) rr)).reverse ++
      S (.work .rev))

private theorem emitChunksState_succ (family : ScanBlockFamily)
    (rr : Fin blockFineExtent) (S : RStacks) (ks : List ScanKind) (i : Nat)
    (hi : i < ks.length) :
    emitChunksState family rr S ks (i + 1) =
      Function.update
        (Function.update (emitChunksState family rr S ks i) (.work .rowCopy)
          ((ks.drop (i + 1)).map WorkSymbol.kind))
        (.work .rev)
        ((workTokens (blockRowChunk family (ks[i]'hi) rr true)).reverse ++
          emitChunksState family rr S ks i (.work .rev)) := by
  funext q
  cases q with
  | input => simp [emitChunksState]
  | output => simp [emitChunksState]
  | work w =>
      have htake : ks.take (i + 1) = ks.take i ++ [(ks[i]'hi)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]
        simp
      cases w with
      | rowCopy => simp [emitChunksState]
      | rev =>
          have hpref : fineRowChunks family (ks.take (i + 1)) rr =
              fineRowChunks family (ks.take i) rr ++
                blockRowChunk family (ks[i]'hi) rr true := by
            unfold fineRowChunks
            rw [htake, List.flatMap_append]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          simp only [emitChunksState, Function.update_self, Function.update_of_ne]
          rw [hpref]
          simp only [workTokens, List.map_append, List.reverse_append, List.append_assoc]
      | _ => simp [emitChunksState, Function.update_of_ne]

theorem emitKindChunks_exits (family : ScanBlockFamily) (rr : Fin blockFineExtent)
    (ks : List ScanKind) (S : RStacks)
    (hkinds : S (.work .rowCopy) = ks.map WorkSymbol.kind) :
    (emitKindChunks family rr).Exits S (3 * ks.length + 1)
      (Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowChunks family ks rr)).reverse ++ S (.work .rev))) := by
  have hbody : ∀ i < ks.length,
      (dispatch (.work .rowCopy) (emitKindChunkHandler family rr)).Exits
        (emitChunksState family rr S ks i) 2
        (emitChunksState family rr S ks (i + 1)) := by
    intro i hi
    let k := (ks[i]'hi)
    have hsplit : ks.drop i = k :: ks.drop (i + 1) :=
      List.drop_eq_getElem_cons (l := ks) hi
    have hstate : emitChunksState family rr S ks i (.work .rowCopy) =
        WorkSymbol.kind k :: (ks.drop (i + 1)).map WorkSymbol.kind := by
      simp [emitChunksState, hsplit]
    have hhandler := emitKindChunkHandler_exits family rr k
      (Function.update (emitChunksState family rr S ks i) (.work .rowCopy)
        ((ks.drop (i + 1)).map WorkSymbol.kind))
    have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .rowCopy)
      (emitKindChunkHandler family rr) (emitChunksState family rr S ks i)
      (.kind k) ((ks.drop (i + 1)).map WorkSymbol.kind) hstate hhandler
    have hnext := emitChunksState_succ family rr S ks i hi
    have hfinal : Function.update
        (Function.update (emitChunksState family rr S ks i) (.work .rowCopy)
          ((ks.drop (i + 1)).map WorkSymbol.kind))
        (.work .rev)
        (blockRowChunkWork family k rr true ++
          (Function.update (emitChunksState family rr S ks i) (.work .rowCopy)
            ((ks.drop (i + 1)).map WorkSymbol.kind)) (.work .rev)) =
        emitChunksState family rr S ks (i + 1) := by
      rw [hnext]
      funext q
      cases q with
      | input => simp
      | output => simp
      | work w =>
          cases w <;> simp [blockRowChunkWork, Function.update_of_ne, k]
    rw [hfinal] at hdisp
    simpa [Nat.add_comm] using hdisp
  have hloop := loop_exits (.work .rowCopy)
    (dispatch (.work .rowCopy) (emitKindChunkHandler family rr))
    ks.length (emitChunksState family rr S ks) (fun _ => 2) hbody
    (fun i hi => by
      intro h
      have hnil : ks.drop i = [] := by
        simpa [emitChunksState, Function.update_self, Function.update_of_ne,
          List.map_eq_nil_iff] using h
      have hlen := congrArg List.length hnil
      simp at hlen
      omega)
    (by simp [emitChunksState])
  have hstart : emitChunksState family rr S ks 0 = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [emitChunksState, hkinds, fineRowChunks, workTokens, Function.update_of_ne]
  have hfinish : emitChunksState family rr S ks ks.length =
      Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowChunks family ks rr)).reverse ++ S (.work .rev)) := by
    funext q
    cases q with
    | input => simp [emitChunksState]
    | output => simp [emitChunksState]
    | work w =>
        cases w <;> simp [emitChunksState, fineRowChunks, workTokens, Function.update_of_ne]
  rw [hstart, hfinish] at hloop
  have hsteps : loopSteps (fun _ => 2) ks.length = 3 * ks.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  simpa [emitKindChunks] using hloop

theorem reverse_dropLast_eq_tail_reverse (xs : List Token) :
    xs.dropLast.reverse = xs.reverse.tail := by
  have h := List.dropLast_reverse (l := xs.reverse)
  simpa using congrArg List.reverse h

def emitFineRow (family : ScanBlockFamily) (rr : Fin blockFineExtent) : RRoutine :=
  seq (copyWork .kinds .rowCopy .scratch)
    (seq (emitKindChunks family rr) (popOne (.work .rev)))

theorem emitFineRow_exits (family : ScanBlockFamily) (rr : Fin blockFineExtent)
    (ks : List ScanKind) (S : RStacks)
    (hks : ks ≠ [])
    (hkinds : S (.work .kinds) = ks.map WorkSymbol.kind)
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = []) :
    (emitFineRow family rr).Exits S (7 * ks.length + 4)
      (Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (fineRowTokens family ks rr)).reverse ++ S (.work .rev))) := by
  let S1 := Function.update S (.work .rowCopy) ((ks.map WorkSymbol.kind) ++ S (.work .rowCopy))
  have h1 := copyWork_exits .kinds .rowCopy .scratch
    (by decide) (by decide) (by decide) S hscratch
  have h1' : (copyWork .kinds .rowCopy .scratch).Exits S (4 * ks.length + 2) S1 := by
    simpa [S1, hkinds, hrowCopy] using h1
  have h2 := emitKindChunks_exits family rr ks S1 (by simp [S1, hrowCopy])
  let S2 := Function.update
    (Function.update S1 (.work .rowCopy) [])
    (.work .rev)
    ((workTokens (fineRowChunks family ks rr)).reverse ++ S1 (.work .rev))
  have h2' : (emitKindChunks family rr).Exits S1 (3 * ks.length + 1) S2 := by
    simpa [S2, hscratch, Function.update_of_ne] using h2
  have h3 := popOne_exits (Γ := MachineAlphabet) (.work .rev) S2
  let S3 := Function.update S2 (.work .rev) (S2 (.work .rev)).tail
  have h3' : (popOne (.work .rev)).Exits S2 1 S3 := h3
  have hcomb := seq_exits _ _ h1' (seq_exits _ _ h2' h3')
  have hrevS2 : S2 (.work .rev) =
      (workTokens (fineRowChunks family ks rr)).reverse ++ S (.work .rev) := by
    have hrev : S1 (.work .rev) = S (.work .rev) := by
      simp [S1, Function.update_of_ne]
    simp [S2, hscratch, hrev, Function.update_of_ne]
  have hfinal : S3 = Function.update
      (Function.update S (.work .rowCopy) [])
      (.work .rev)
      ((workTokens (fineRowTokens family ks rr)).reverse ++ S (.work .rev)) := by
    funext q
    cases q with
    | input => simp [S3, S2, S1]
    | output => simp [S3, S2, S1]
    | work w =>
        cases w with
        | rev =>
            change (S2 (.work .rev)).tail = (workTokens (fineRowTokens family ks rr)).reverse ++
              S (.work .rev)
            rw [hrevS2, List.tail_append_of_ne_nil]
            · rw [fineRowTokens]
              have htokenDrop : workTokens (fineRowChunks family ks rr).dropLast =
                  (workTokens (fineRowChunks family ks rr)).dropLast := by
                simp [workTokens, List.map_dropLast]
              rw [htokenDrop, List.tail_reverse]
            · intro hnil
              have hkpos : 0 < ks.length := List.length_pos_iff.mpr hks
              have hpos : 0 < (workTokens (fineRowChunks family ks rr)).length := by
                simp [workTokens, fineRowChunks_length]
                omega
              have hlen0 : (workTokens (fineRowChunks family ks rr)).length = 0 := by
                have h := congrArg List.length hnil
                rw [List.length_reverse, List.length_nil] at h
                exact h
              omega
        | _ => simp [S3, S2, S1, hscratch, hrowCopy, Function.update_of_ne]
  rw [hfinal] at hcomb
  unfold emitFineRow
  convert hcomb using 1
  omega

/-! ## Constant gap-row chunks -/

def emitConstantChunkHandler (chunk : List WorkSymbol) : WorkSymbol → RRoutine
  | .kind _ => pushWork .rev chunk
  | _ => skip

def emitConstantChunks (chunk : List WorkSymbol) : RRoutine :=
  loop (.work .rowCopy) (dispatch (.work .rowCopy) (emitConstantChunkHandler chunk))

private theorem emitConstantChunkHandler_exits (chunk : List WorkSymbol)
    (k : ScanKind) (S : RStacks) :
    (emitConstantChunkHandler chunk (.kind k)).Exits S 1
      (Function.update S (.work .rev) (chunk ++ S (.work .rev))) := by
  simpa [emitConstantChunkHandler] using pushWork_exits .rev chunk S

private def emitConstantChunksState (chunk : List WorkSymbol) (S : RStacks)
    (ks : List ScanKind) (i : Nat) : RStacks :=
  Function.update
    (Function.update S (.work .rowCopy) ((ks.drop i).map WorkSymbol.kind))
    (.work .rev)
    (((List.replicate i chunk).flatten) ++ S (.work .rev))

private theorem emitConstantChunksState_succ (chunk : List WorkSymbol)
    (S : RStacks) (ks : List ScanKind) (i : Nat) (hi : i < ks.length) :
    emitConstantChunksState chunk S ks (i + 1) =
      Function.update
        (Function.update (emitConstantChunksState chunk S ks i) (.work .rowCopy)
          ((ks.drop (i + 1)).map WorkSymbol.kind))
        (.work .rev)
        (chunk ++ emitConstantChunksState chunk S ks i (.work .rev)) := by
  funext q
  cases q with
  | input => simp [emitConstantChunksState]
  | output => simp [emitConstantChunksState]
  | work w =>
      cases w with
      | rowCopy => simp [emitConstantChunksState]
      | rev =>
          simp [emitConstantChunksState, List.replicate_succ, List.flatten_cons,
            List.append_assoc]
      | _ => simp [emitConstantChunksState, Function.update_of_ne]

theorem emitConstantChunks_exits (chunk : List WorkSymbol) (ks : List ScanKind)
    (S : RStacks)
    (hkinds : S (.work .rowCopy) = ks.map WorkSymbol.kind) :
    (emitConstantChunks chunk).Exits S (3 * ks.length + 1)
      (Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        (((List.replicate ks.length chunk).flatten) ++ S (.work .rev))) := by
  have hbody : ∀ i < ks.length,
      (dispatch (.work .rowCopy) (emitConstantChunkHandler chunk)).Exits
        (emitConstantChunksState chunk S ks i) 2
        (emitConstantChunksState chunk S ks (i + 1)) := by
    intro i hi
    let k := (ks[i]'hi)
    have hsplit : ks.drop i = k :: ks.drop (i + 1) :=
      List.drop_eq_getElem_cons (l := ks) hi
    have hstate : emitConstantChunksState chunk S ks i (.work .rowCopy) =
        WorkSymbol.kind k :: (ks.drop (i + 1)).map WorkSymbol.kind := by
      simp [emitConstantChunksState, hsplit]
    have hhandler := emitConstantChunkHandler_exits chunk k
      (Function.update (emitConstantChunksState chunk S ks i) (.work .rowCopy)
        ((ks.drop (i + 1)).map WorkSymbol.kind))
    have hdisp := dispatch_exits (Γ := MachineAlphabet) (.work .rowCopy)
      (emitConstantChunkHandler chunk) (emitConstantChunksState chunk S ks i)
      (.kind k) ((ks.drop (i + 1)).map WorkSymbol.kind) hstate hhandler
    have hnext := emitConstantChunksState_succ chunk S ks i hi
    have hfinal : Function.update
        (Function.update (emitConstantChunksState chunk S ks i) (.work .rowCopy)
          ((ks.drop (i + 1)).map WorkSymbol.kind))
        (.work .rev)
        (chunk ++ (Function.update (emitConstantChunksState chunk S ks i) (.work .rowCopy)
          ((ks.drop (i + 1)).map WorkSymbol.kind)) (.work .rev)) =
        emitConstantChunksState chunk S ks (i + 1) := by
      rw [hnext]
      funext q
      cases q with
      | input => simp
      | output => simp
      | work w =>
          cases w <;> simp [Function.update_of_ne, k]
    rw [hfinal] at hdisp
    simpa [Nat.add_comm] using hdisp
  have hloop := loop_exits (.work .rowCopy)
    (dispatch (.work .rowCopy) (emitConstantChunkHandler chunk))
    ks.length (emitConstantChunksState chunk S ks) (fun _ => 2) hbody
    (fun i hi => by
      intro h
      have hnil : ks.drop i = [] := by
        simpa [emitConstantChunksState, Function.update_self, Function.update_of_ne,
          List.map_eq_nil_iff] using h
      have hlen := congrArg List.length hnil
      simp at hlen
      omega)
    (by simp [emitConstantChunksState])
  have hstart : emitConstantChunksState chunk S ks 0 = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w <;> simp [emitConstantChunksState, hkinds, Function.update_of_ne]
  have hfinish : emitConstantChunksState chunk S ks ks.length =
      Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        (((List.replicate ks.length chunk).flatten) ++ S (.work .rev)) := by
    funext q
    cases q with
    | input => simp [emitConstantChunksState]
    | output => simp [emitConstantChunksState]
    | work w =>
        cases w <;> simp [emitConstantChunksState, Function.update_of_ne]
  rw [hstart, hfinish] at hloop
  have hsteps : loopSteps (fun _ => 2) ks.length = 3 * ks.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  simpa [emitConstantChunks] using hloop

@[simp] theorem workTokens_length (xs : List Token) :
    (workTokens xs).length = xs.length := by
  simp [workTokens]

theorem workTokens_append (xs ys : List Token) :
    workTokens (xs ++ ys) = workTokens xs ++ workTokens ys := by
  simp [workTokens]

theorem gapRowChunk_length (withTrailing : Bool) :
    (gapRowChunk withTrailing).length = if withTrailing then 672 else 671 := by
  cases withTrailing
  · unfold gapRowChunk
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_ofFn]
    rfl
  · unfold gapRowChunk
    simp only [↓reduceIte, List.length_ofFn]

def gapRowTokens (count : Nat) : List Token :=
  (List.replicate count (gapRowChunk true)).flatten.dropLast

theorem repeat_gapRowChunk_flatten_length (count : Nat) :
    (List.replicate count (gapRowChunk true)).flatten.length = 672 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.replicate_succ, List.flatten_cons]
      simp [gapRowChunk_length, ih]
      omega

theorem gapRowTokens_length (count : Nat) :
    (gapRowTokens count).length = 672 * count - 1 := by
  rw [gapRowTokens, List.length_dropLast, repeat_gapRowChunk_flatten_length]

theorem repeat_gapRowChunkWork_eq_reverse (count : Nat) :
    (List.replicate count (gapRowChunkWork true)).flatten =
      (workTokens (List.replicate count (gapRowChunk true)).flatten).reverse := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.replicate_succ, List.flatten_cons]
      conv_rhs =>
        rw [List.replicate_succ', List.flatten_append]
        simp only [List.flatten_singleton]
        rw [workTokens_append, List.reverse_append]
      rw [← ih]
      rfl

def emitGapRow (family : ScanBlockFamily) : RRoutine :=
  seq (copyWork .kinds .rowCopy .scratch)
    (seq (emitConstantChunks (gapRowChunkWork true)) (popOne (.work .rev)))

theorem emitGapRow_exits (family : ScanBlockFamily) (ks : List ScanKind) (S : RStacks)
    (hks : ks ≠ [])
    (hkinds : S (.work .kinds) = ks.map WorkSymbol.kind)
    (hrowCopy : S (.work .rowCopy) = [])
    (hscratch : S (.work .scratch) = []) :
    (emitGapRow family).Exits S (7 * ks.length + 4)
      (Function.update
        (Function.update S (.work .rowCopy) [])
        (.work .rev)
        ((workTokens (gapRowTokens ks.length)).reverse ++ S (.work .rev))) := by
  let S1 := Function.update S (.work .rowCopy) ((ks.map WorkSymbol.kind) ++ S (.work .rowCopy))
  have h1 := copyWork_exits .kinds .rowCopy .scratch
    (by decide) (by decide) (by decide) S hscratch
  have h1' : (copyWork .kinds .rowCopy .scratch).Exits S (4 * ks.length + 2) S1 := by
    simpa [S1, hkinds, hrowCopy] using h1
  have h2 := emitConstantChunks_exits (gapRowChunkWork true) ks S1
    (by simp [S1, hrowCopy])
  let S2 := Function.update
    (Function.update S1 (.work .rowCopy) [])
    (.work .rev)
    (((List.replicate ks.length (gapRowChunkWork true)).flatten) ++ S1 (.work .rev))
  have hrev1 : S1 (.work .rev) = S (.work .rev) := by
    simp [S1, Function.update_of_ne]
  have h2' : (emitConstantChunks (gapRowChunkWork true)).Exits
      S1 (3 * ks.length + 1) S2 := by
    simpa [S2] using h2
  have h3 := popOne_exits (Γ := MachineAlphabet) (.work .rev) S2
  let S3 := Function.update S2 (.work .rev) (S2 (.work .rev)).tail
  have h3' : (popOne (.work .rev)).Exits S2 1 S3 := h3
  have hcomb := seq_exits _ _ h1' (seq_exits _ _ h2' h3')
  have hkspos : 0 < ks.length := List.length_pos_iff.mpr hks
  have htoklen : 0 < (workTokens (List.replicate ks.length (gapRowChunk true)).flatten).length := by
    rw [workTokens_length, repeat_gapRowChunk_flatten_length]
    omega
  have hrev2 : S2 (.work .rev) =
      (List.replicate ks.length (gapRowChunkWork true)).flatten ++ S (.work .rev) := by
    simp [S2, hrev1, hscratch, Function.update_of_ne]
  have hfinal : S3 = Function.update
      (Function.update S (.work .rowCopy) [])
      (.work .rev)
      ((workTokens (gapRowTokens ks.length)).reverse ++ S (.work .rev)) := by
    funext q
    cases q with
    | input => simp [S3, S2, S1]
    | output => simp [S3, S2, S1]
    | work w =>
        cases w with
        | rev =>
            change (S2 (.work .rev)).tail = _
            rw [hrev2, repeat_gapRowChunkWork_eq_reverse]
            rw [List.tail_append_of_ne_nil]
            · rw [gapRowTokens]
              have htokDrop : workTokens (List.replicate ks.length (gapRowChunk true)).flatten.dropLast =
                  (workTokens (List.replicate ks.length (gapRowChunk true)).flatten).dropLast := by
                simp [workTokens, List.map_dropLast]
              rw [htokDrop, List.tail_reverse]
              simp only [Function.update_self]
            · intro hnil
              have h := congrArg List.length hnil
              rw [List.length_reverse, List.length_nil] at h
              omega
        | _ => simp [S3, S2, S1, hscratch, hrowCopy, Function.update_of_ne]
  rw [hfinal] at hcomb
  unfold emitGapRow
  convert hcomb using 1
  omega

end MinesweeperReductionMachine
