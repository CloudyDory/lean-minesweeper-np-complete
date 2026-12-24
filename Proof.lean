import Statement.Complexity
import Statement.Minesweeper
import Proof.MinesweeperBasics
import Proof.MinesweeperGadget
import Proof.MinesweeperRoutines
import Proof.MinesweeperVerifierPackage
import Proof.MinesweeperHardnessAssembly
import Proof.MinesweeperCellCertificate
import Proof.LeanNPHardness.CookLevin
import Proof.LeanNPHardness.VerifierTransport

open MinesweeperStatement

theorem minesweeper_np_hard : minesweeperConsistency.NPHard := by
  exact LeanNPHardness.MinesweeperRender.minesweeperConsistency_NPHard_of_certificates
    MinesweeperReductionMachine.concreteCellEmitterCertificate
    LeanNPHardness.MinesweeperRender.concreteScanBlockFamily_flatten_iff

/-- The Minesweeper consistency problem is NP-complete. -/
theorem minesweeper_np_complete : minesweeperConsistency.NPComplete := by
  exact ⟨minesweeper_np_hard,
    LeanNPHardness.MinesweeperVerifier.minesweeperConsistency_inNP⟩
