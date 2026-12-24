import Proof.MinesweeperVerifier

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-time packaging for the Minesweeper verifier

This small module is intentionally separate from the large routine-proof
module.  Keeping the final `TM2OutputsInTime` packaging out of the recursive
routine definitions avoids expensive kernel definitional reduction while
preserving the exact verified routine.
-/

namespace LeanNPHardness.MinesweeperVerifier

open LeanNPHardness.Routines
open MinesweeperStatement

noncomputable def verifiedMachineRoutine : VRoutine := verifyMachineRoutine

theorem verifiedMachineRoutine_eq :
    verifiedMachineRoutine = verifyMachineRoutine := rfl

attribute [irreducible] verifiedMachineRoutine

noncomputable abbrev verifyMachine : Turing.FinTM2 :=
  Routines.toMachine verifiedMachineRoutine Stack.input Stack.output

theorem verifyMachine_eq :
    verifyMachine =
      Routines.toMachine verifyMachineRoutine Stack.input Stack.output := by
  unfold verifyMachine
  rw [verifiedMachineRoutine_eq]

noncomputable def machineInputAlphabet :
    verifyMachine.Γ verifyMachine.k₀ ≃
      (PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding).Γ := by
  change Alphabet Stack.input ≃
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).Γ
  exact verifyInputAlphabet

noncomputable def machineOutputAlphabet :
    verifyMachine.Γ verifyMachine.k₁ ≃ boolEncoding.Γ := by
  change Alphabet Stack.output ≃ boolEncoding.Γ
  exact verifyOutputAlphabet

theorem eval_C_mul_X_pow (coefficient n : Nat) :
    (Polynomial.C coefficient * Polynomial.X ^ 5).eval n =
      coefficient * n ^ 5 := by
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

theorem verifyMachineOutputs_nonempty (b : Board) (mines : List Bool) :
    Nonempty
      (Turing.TM2OutputsInTime
        verifyMachine
        (List.map machineInputAlphabet.invFun
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)))
        (some (List.map machineOutputAlphabet.invFun
          (boolEncoding.encode (MinesweeperSemantic.verify (b, mines)))))
        ((Polynomial.C (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
            Polynomial.X ^ 5).eval
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)).length)) := by
  let input :=
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines)
  let canonicalInput : List (verifyMachine.Γ verifyMachine.k₀) := input
  let answer := MinesweeperSemantic.verify (b, mines)
  let canonicalOutput : List (verifyMachine.Γ verifyMachine.k₁) := [answer]
  let hExists := verifyMachineRoutine_exits_bounded b mines
  let T := Classical.choose hExists
  have hSpec := Classical.choose_spec hExists
  have hExit := hSpec.1
  have hT := hSpec.2
  have hCanonical :
      verifiedMachineRoutine.Exits
        (Turing.initList verifyMachine canonicalInput).stk T
        (Turing.haltList verifyMachine canonicalOutput).stk := by
    unfold verifyMachine
    rw [verifiedMachineRoutine_eq]
    dsimp only [canonicalInput, canonicalOutput, input, answer]
    rw [initList_verifyMachine_eq input, haltList_verifyMachine_eq answer]
    exact hExit
  let hTo := Routines.toMachine_outputsInTime verifiedMachineRoutine
    Stack.input Stack.output canonicalInput canonicalOutput T hCanonical
  have hTpoly :
      T ≤
        (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
          canonicalInput.length ^ 5 := by
    exact hT
  have hin :
      List.map machineInputAlphabet.invFun input = canonicalInput := by
    change List.map id input = input
    exact List.map_id input
  have hout :
      List.map machineOutputAlphabet.invFun (boolEncoding.encode answer) =
        canonicalOutput := by
    change List.map id (boolEncoding.encode answer) = [answer]
    simp [boolEncoding, FinEncoding.ofEncoding,
      boolEncoding, FinEncoding.ofEncoding,
      LeanNPHardness.encodingBoolBool_encode, LeanNPHardness.encodeBool_apply]
  have hEval :
      (flip Option.bind verifyMachine.step)^[T]
          (some (Turing.initList verifyMachine
            (List.map machineInputAlphabet.invFun input))) =
        some (Turing.haltList verifyMachine
          (List.map machineOutputAlphabet.invFun (boolEncoding.encode answer))) := by
    rw [hin, hout]
    exact hTo.evals_in_steps
  have hbound :
      T ≤
        (Polynomial.C (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
            Polynomial.X ^ 5).eval input.length := by
    rw [eval_C_mul_X_pow]
    exact hTpoly
  exact ⟨{ steps := T
           evals_in_steps := hEval
           steps_le_m := hbound }⟩

noncomputable def verifyMachineComputable :
    TM2ComputableInPolyTime
      (PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding)
      boolEncoding
      MinesweeperSemantic.verify where
  tm := verifyMachine
  inputAlphabet := machineInputAlphabet
  outputAlphabet := machineOutputAlphabet
  time :=
    Polynomial.C (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
      Polynomial.X ^ 5
  outputsFun := by
    intro pair
    rcases pair with ⟨b, mines⟩
    exact Classical.choice (verifyMachineOutputs_nonempty b mines)

noncomputable def minesweeperVerifier :
    EncodedLanguage.PolytimeVerifier minesweeperConsistency :=
  MinesweeperSemantic.verifierOfMachine verifyMachineComputable

theorem minesweeperConsistency_inNP :
    minesweeperConsistency.InNP :=
  MinesweeperSemantic.inNP_of_machine verifyMachineComputable

end LeanNPHardness.MinesweeperVerifier
