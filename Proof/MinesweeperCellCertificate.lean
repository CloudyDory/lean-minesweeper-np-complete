import Proof.MinesweeperBoardRows
import Proof.MinesweeperConcreteScanBlocks

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace MinesweeperReductionMachine
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open LeanNPHardness.Routines
open MinesweeperGrid
open LeanNPHardness.MinesweeperRender
open MinesweeperStatement

/-! ## The concrete cell-emitter certificate -/

/-- The concrete cell-emitter routine for the certified scan blocks. -/
def concreteCellEmitterRoutine : RRoutine :=
  seq (formulaCellEmitter concreteScanBlockFamily) formulaCleanup

def concreteCellEmitterSteps (formula : Formula ℕ) : ℕ :=
  loopSteps (fun i : ℕ => if h : i < formula.length then
    clausePanelCost concreteScanBlockFamily formula ⟨i, h⟩ else 0)
    formula.length + formulaCleanupCost formula

private theorem headeredState_fields (formula : Formula ℕ) :
    (headeredState (encode formula)) (.work .kinds) = [] ∧
    (headeredState (encode formula)) (.work .bits) = [] ∧
    (headeredState (encode formula)) (.work .bitsRev) = [] ∧
    (headeredState (encode formula)) (.work .mixedFlag) = [] ∧
    (headeredState (encode formula)) (.work .bitTemp) = [] ∧
    (headeredState (encode formula)) (.work .macroCols) = [] ∧
    (headeredState (encode formula)) (.work .scratch) = [] ∧
    (headeredState (encode formula)) (.work .rowCopy) = [] ∧
    (headeredState (encode formula)) (.work .localRows) = [] ∧
    (headeredState (encode formula)) (.work .blockCols) =
      marks (formulaUnarySize formula + 1) ∧
    (headeredState (encode formula)) (.work .blockRows) = marks formula.length ∧
    (headeredState (encode formula)) (.work .formula) = (encode formula).map symToWork := by
  simp [headeredState, countEnds_encode, formulaUnarySize]

/-- The loop state after the cell emitter, with the emitted chunks on `.rev`. -/
private theorem formulaLoopState_final_rev (formula : Formula ℕ) :
    formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)) (.work .rev) =
      (workTokens (emittedFormulaChunks concreteScanBlockFamily formula)).reverse ++
        (workTokens (encodeUnary (1344 * formula.length - 1) ++
          encodeUnary (1344 * (formulaUnarySize formula + 1) + 2015))).reverse := by
  rw [formulaLoopState_rev]
  have htake : (List.ofFn fun j : Fin formula.length =>
      emittedClausePanel concreteScanBlockFamily formula j).take formula.length =
      List.ofFn fun j : Fin formula.length =>
        emittedClausePanel concreteScanBlockFamily formula j := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_ofFn]; simp
    · intro k h1 h2
      rw [List.getElem_take, List.getElem_ofFn]
  simp only [htake]
  rw [show emittedFormulaChunks concreteScanBlockFamily formula =
      (List.ofFn fun j : Fin formula.length =>
        emittedClausePanel concreteScanBlockFamily formula j).flatten from rfl]
  simp [headeredState, countEnds_encode, formulaUnarySize]

private theorem formulaLoopState_zero_state (formula : Formula ℕ) :
    formulaLoopState concreteScanBlockFamily formula 0 (headeredState (encode formula)) =
      headeredState (encode formula) := by
  unfold formulaLoopState
  simp only [List.take_zero, List.flatten_nil, workTokens, List.map_nil,
    List.reverse_nil, List.nil_append, Nat.sub_zero, List.drop_zero]
  funext q
  cases q with
  | input => simp [setW, Function.update_of_ne]
  | output => simp [setW, Function.update_of_ne]
  | work w =>
      cases w <;> simp [setW, Function.update_of_ne, headeredState, countEnds_encode,
        formulaUnarySize, workTokens] <;> rfl

private theorem loopState_fineRows (formula : Formula ℕ) (k : ℕ) :
    formulaLoopState concreteScanBlockFamily formula k
      (headeredState (encode formula)) (.work .fineRows) =
      marks (1344 * formula.length - 1) := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide)),
    setW_apply_of_ne _ .blockRows _ _ (work_ne (by decide)),
    setW_apply_of_ne _ .formula _ _ (work_ne (by decide))]
  simp [headeredState, countEnds_encode]

private theorem loopState_fineCols (formula : Formula ℕ) (k : ℕ) :
    formulaLoopState concreteScanBlockFamily formula k
      (headeredState (encode formula)) (.work .fineCols) =
      marks (1344 * (formulaUnarySize formula + 1) + 2015) := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide)),
    setW_apply_of_ne _ .blockRows _ _ (work_ne (by decide)),
    setW_apply_of_ne _ .formula _ _ (work_ne (by decide))]
  simp [headeredState, formulaUnarySize]

private theorem loopState_other_fields (formula : Formula ℕ) (k : ℕ)
    (q : MachineStack)
    (hformula : q ≠ .work .formula) (hblockRows : q ≠ .work .blockRows)
    (hrev : q ≠ .work .rev) :
    formulaLoopState concreteScanBlockFamily formula k
      (headeredState (encode formula)) q =
      headeredState (encode formula) q := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ q hrev,
    setW_apply_of_ne _ .blockRows _ q hblockRows,
    setW_apply_of_ne _ .formula _ q hformula]

private theorem loopState_blockCols (formula : Formula ℕ) (k : ℕ) :
    formulaLoopState concreteScanBlockFamily formula k
      (headeredState (encode formula)) (.work .blockCols) =
      marks (formulaUnarySize formula + 1) := by
  rw [loopState_other_fields formula k (.work .blockCols) (by decide) (by decide) (by decide)]
  simp [headeredState, formulaUnarySize]

private theorem loopState_rev_state (formula : Formula ℕ) :
    formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)) (.work .rev) =
      (workTokens (emittedFormulaChunks concreteScanBlockFamily formula)).reverse ++
        (workTokens (encodeUnary (1344 * formula.length - 1) ++
          encodeUnary (1344 * (formulaUnarySize formula + 1) + 2015))).reverse :=
  formulaLoopState_final_rev formula

private theorem loopState_formula_empty (formula : Formula ℕ) :
    formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)) (.work .formula) = [] := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide)),
    setW_apply_of_ne _ .blockRows _ _ (work_ne (by decide)),
    setW_self]
  simp

private theorem loopState_blockRows_empty (formula : Formula ℕ) :
    formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)) (.work .blockRows) = [] := by
  unfold formulaLoopState
  rw [setW_apply_of_ne _ .rev _ _ (work_ne (by decide)), setW_self]
  simp [marks]

private theorem loopState_other_empty (formula : Formula ℕ) (q : MachineStack)
    (hformula : q ≠ .work .formula) (hblockRows : q ≠ .work .blockRows)
    (hrev : q ≠ .work .rev) (hfineRows : q ≠ .work .fineRows)
    (hfineCols : q ≠ .work .fineCols) (hblockCols : q ≠ .work .blockCols) :
    formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)) q = [] := by
  rw [loopState_other_fields formula formula.length q hformula hblockRows hrev]
  cases q with
  | input => rfl
  | output => rfl
  | work w =>
      cases w <;> simp_all [headeredState, countEnds_encode, formulaUnarySize]

/-- Evaluating a nested triple `Function.update` on a work stack. -/
private theorem upd3_apply (S : MachineStack → List WorkSymbol)
    (a b c : WorkName) (va vb vc : List WorkSymbol) (w : WorkName) :
    Function.update (Function.update (Function.update S (.work a) va) (.work b) vb)
      (.work c) vc (.work w) =
      if c = w then vc else if b = w then vb else if a = w then va else
        S (.work w) := by
  by_cases hc : c = w
  · subst hc
    simp
  · by_cases hb : b = w
    · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
      rw [Function.update_of_ne h1, hb, Function.update_self]
      simp [hc]
    · by_cases ha : a = w
      · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
        have h2 : (MachineStack.work w) ≠ .work b := work_ne (Ne.symm hb)
        rw [Function.update_of_ne h1, Function.update_of_ne h2, ha, Function.update_self]
        simp [hc, hb]
      · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
        have h2 : (MachineStack.work w) ≠ .work b := work_ne (Ne.symm hb)
        have h3 : (MachineStack.work w) ≠ .work a := work_ne (Ne.symm ha)
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        simp [hc, hb, ha]

private theorem upd3_apply' (S : RStacks)
    (a b c : WorkName) (va vb vc : List WorkSymbol) (w : WorkName) :
    Function.update (Function.update (Function.update S (.work a) va) (.work b) vb)
      (.work c) vc (.work w) =
      if c = w then vc else if b = w then vb else if a = w then va else
        S (.work w) := by
  by_cases hc : c = w
  · subst hc; simp
  · by_cases hb : b = w
    · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
      rw [Function.update_of_ne h1, hb, Function.update_self]
      simp [hc]
    · by_cases ha : a = w
      · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
        have h2 : (MachineStack.work w) ≠ .work b := work_ne (Ne.symm hb)
        rw [Function.update_of_ne h1, Function.update_of_ne h2, ha, Function.update_self]
        simp [hc, hb]
      · have h1 : (MachineStack.work w) ≠ .work c := work_ne (Ne.symm hc)
        have h2 : (MachineStack.work w) ≠ .work b := work_ne (Ne.symm hb)
        have h3 : (MachineStack.work w) ≠ .work a := work_ne (Ne.symm ha)
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        simp [hc, hb, ha]

private theorem emittedState_of_ne_rev (family : ScanBlockFamily) (formula : Formula ℕ)
    (w : WorkName) (hw : w ≠ .rev) :
    emittedState family formula (.work w) = [] := by
  cases w <;> simp_all [emittedState]

theorem concreteCellEmitterRoutine_exits (formula : Formula ℕ) :
    concreteCellEmitterRoutine.Exits (headeredState (encode formula))
      (concreteCellEmitterSteps formula)
      (emittedState concreteScanBlockFamily formula) := by
  have h0 := formulaLoopState_zero_state formula
  have hfields := headeredState_fields formula
  obtain ⟨hkinds, hbits, hbitsRev, hmixed, hbitTemp, hmacro, hscratch,
    hrowCopy, hlocalRows, hblockCols, hblockRows, hformula⟩ := hfields
  have hloop := formulaCellEmitter_exits concreteScanBlockFamily formula
    (headeredState (encode formula)) hkinds hbits hbitsRev hmixed hbitTemp
    hmacro hscratch hrowCopy hlocalRows hblockCols hblockRows hformula
  have hloop' : (formulaCellEmitter concreteScanBlockFamily).Exits
      (headeredState (encode formula))
      (loopSteps (fun i : ℕ => if h : i < formula.length then
        clausePanelCost concreteScanBlockFamily formula ⟨i, h⟩ else 0) formula.length)
      (formulaLoopState concreteScanBlockFamily formula formula.length
        (headeredState (encode formula))) := by
    rw [h0] at hloop
    exact hloop
  have hclean := formulaCleanup_exits_general formula
    (formulaLoopState concreteScanBlockFamily formula formula.length
      (headeredState (encode formula)))
    (by rw [loopState_fineRows])
    (by rw [loopState_fineCols])
    (by rw [loopState_blockCols])
  have hcomb := seq_exits _ _ hloop' hclean
  have hstate : Function.update
      (Function.update
        (Function.update
          (formulaLoopState concreteScanBlockFamily formula formula.length
            (headeredState (encode formula))) (.work .fineRows) [])
        (.work .fineCols) [])
      (.work .blockCols) [] =
      emittedState concreteScanBlockFamily formula := by
    funext q
    cases q with
    | input =>
        simp [emittedState, loopState_other_empty formula .input (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
    | output =>
        simp [emittedState, loopState_other_empty formula .output (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]

    | work w =>
        rw [upd3_apply' _ .fineRows .fineCols .blockCols [] [] [] w]
        split_ifs with hbc hfc hfr
        · -- w = blockCols
          have hw : w = .blockCols := hbc.symm
          subst hw
          simp [emittedState_of_ne_rev]
        · -- w = fineCols (and w ≠ blockCols)
          have hw : w = .fineCols := hfc.symm
          subst hw
          simp [emittedState_of_ne_rev]
        · -- w = fineRows
          have hw : w = .fineRows := hfr.symm
          subst hw
          simp [emittedState_of_ne_rev]
        · -- w is none of the three
          by_cases hrev : w = .rev
          · subst hrev
            rw [loopState_rev_state, emittedState, formulaToBoard_encode_eq]
            have hrowW : 1344 * (formulaUnarySize formula + 1) + 2015 =
                672 * scanMacroCols formula - 1 := by
              have h := eight_mul_scanMacroCols formula
              rw [show 8 * (scanBlockStride * scanMacroCols formula) =
                672 * scanMacroCols formula by unfold scanBlockStride; ring] at h
              omega
            have hcells := emittedFormulaChunks_eq_ofFn concreteScanBlockFamily formula
            rw [hrowW] at *
            rw [show renderedGrid concreteScanBlockFamily formula =
              concreteScanBlockFamily.flatten (formulaScanKinds formula) from rfl]
            rw [← hcells]
            have hR : (workTokens (encodeUnary (1344 * formula.length - 1) ++
                encodeUnary (672 * scanMacroCols formula - 1) ++
                  emittedFormulaChunks concreteScanBlockFamily formula)).reverse =
                (workTokens (emittedFormulaChunks concreteScanBlockFamily formula)).reverse ++
                  ((workTokens (encodeUnary (672 * scanMacroCols formula - 1))).reverse ++
                    (workTokens (encodeUnary (1344 * formula.length - 1))).reverse) := by
              rw [workTokens_append, workTokens_append, List.reverse_append, List.reverse_append]
            rw [hR]
            rw [show (workTokens (encodeUnary (1344 * formula.length - 1) ++
                encodeUnary (672 * scanMacroCols formula - 1))).reverse =
                (workTokens (encodeUnary (672 * scanMacroCols formula - 1))).reverse ++
                  (workTokens (encodeUnary (1344 * formula.length - 1))).reverse from by
              rw [workTokens_append, List.reverse_append]]
          · by_cases hfor : w = .formula
            · subst hfor
              rw [loopState_formula_empty]
              simp [emittedState_of_ne_rev]
            · by_cases hbr : w = .blockRows
              · subst hbr
                rw [loopState_blockRows_empty]
                simp [emittedState_of_ne_rev]
              · have hrevne : (MachineStack.work w) ≠ .work .rev := work_ne hrev
                have hfrne : (MachineStack.work w) ≠ .work .formula := work_ne hfor
                have hbrne : (MachineStack.work w) ≠ .work .blockRows := work_ne hbr
                have hbc' : (MachineStack.work w) ≠ .work .blockCols :=
                  work_ne (fun h : w = .blockCols => hbc h.symm)
                have hfc' : (MachineStack.work w) ≠ .work .fineCols :=
                  work_ne (fun h : w = .fineCols => hfc h.symm)
                have hfr' : (MachineStack.work w) ≠ .work .fineRows :=
                  work_ne (fun h : w = .fineRows => hfr h.symm)
                rw [loopState_other_empty formula (.work w) hfrne hbrne hrevne hfr' hfc' hbc']
                exact (emittedState_of_ne_rev concreteScanBlockFamily formula w hrev).symm
  rw [hstate] at hcomb
  simpa [concreteCellEmitterRoutine, concreteCellEmitterSteps, Nat.add_assoc] using hcomb

theorem concreteCellEmitterSteps_le (formula : Formula ℕ) :
    concreteCellEmitterSteps formula ≤
      concreteCellEmitterBound.eval (encode formula).length :=
  concreteCellEmitterBound_bound concreteScanBlockFamily formula

/-- The concrete cell-emitter certificate for the certified scan blocks. -/
noncomputable def concreteCellEmitterCertificate :
    CellEmitterCertificate concreteScanBlockFamily where
  routine := concreteCellEmitterRoutine
  bound := concreteCellEmitterBound
  steps := concreteCellEmitterSteps
  exits := concreteCellEmitterRoutine_exits
  steps_le := concreteCellEmitterSteps_le

end MinesweeperReductionMachine
