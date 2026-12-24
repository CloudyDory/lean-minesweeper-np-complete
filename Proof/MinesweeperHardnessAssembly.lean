import Proof.MinesweeperReductionMachine
import Proof.MinesweeperRenderSemantic
import Proof.MinesweeperConcreteScanBlocks
import Proof.MinesweeperFlattenEquiv
import Proof.LeanNPHardness.CookLevinHardness

/-!
# Assembly of the Minesweeper hardness reduction

This module isolates the exact remaining certificate boundary.  Given

* a fixed family of certified `84 × 84` scan blocks;
* a certified polynomial-time cell emitter for that family; and
* the flattened-grid equivalence with CNF satisfiability,

we obtain a checked polynomial-time reduction from unary CNF-SAT to
Minesweeper consistency, and hence NP-hardness by Cook--Levin.
-/

namespace LeanNPHardness.MinesweeperRender

open LeanNPHardness
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open MinesweeperStatement
open MinesweeperGrid

variable {family : MinesweeperGrid.ScanBlockFamily}

/-- If the flattened coarse grid has no tile rows, its rendered board is the
unique empty rectangular board and is consistent. -/
lemma renderGrid_consistent_of_rows_zero
    {cols : ℕ} (grid : MinesweeperGrid.Grid 0 cols) :
    (renderGrid grid).Consistent := by
  have hrows : (renderGrid grid).rows = 0 := by
    simp [renderGrid]
  have hcells : (renderGrid grid).cells = [] := by
    simp [renderGrid]
  refine ⟨?_, [], ?_⟩
  · simp [hrows, hcells]
  · simp [Board.AssignmentConsistent, hcells]

/-- Semantic correctness of `formulaToBoard` from the flattened-grid
equivalence. -/
theorem formulaToBoard_consistent_iff
    (flatten_iff : ∀ formula : Formula ℕ,
      (family.flatten (formulaScanKinds formula)).Satisfiable ↔ Formula.Satisfiable formula) :
    ∀ formula : Formula ℕ,
      Board.Consistent (MinesweeperReductionMachine.formulaToBoard family formula) ↔
        Formula.Satisfiable formula := by
  intro formula
  by_cases hlen : formula.length = 0
  · have hformula : formula = [] := List.eq_nil_of_length_eq_zero hlen
    subst hformula
    constructor
    · intro _
      exact Formula.satisfiable_nil
    · intro _
      exact renderGrid_consistent_of_rows_zero (family.flatten
        (formulaScanKinds ([] : Formula ℕ)))
  · have hpos : 0 < formula.length := Nat.pos_of_ne_zero hlen
    have hrows : 0 < MinesweeperGrid.scanBlockStride * scanMacroRows formula := by
      simp [MinesweeperGrid.scanBlockStride, scanMacroRows]
      omega
    have hcols : 0 < MinesweeperGrid.scanBlockStride * scanMacroCols formula := by
      simp [MinesweeperGrid.scanBlockStride, scanMacroCols]
    have hrender :=
      renderGrid_consistent_iff (family.flatten (formulaScanKinds formula)) hrows hcols
    exact hrender.trans (flatten_iff formula)

/-- Polynomial-time reduction from unary CNF-SAT to Minesweeper consistency,
conditional on a cell-emitter certificate and the flattened-grid semantic
equivalence. -/
noncomputable def unarySATToMinesweeperReduction
    (cellCert : MinesweeperReductionMachine.CellEmitterCertificate family)
    (flatten_iff : ∀ formula : Formula ℕ,
      (family.flatten (formulaScanKinds formula)).Satisfiable ↔ Formula.Satisfiable formula) :
    encodedUnarySAT.PolytimeReducesTo minesweeperConsistency :=
  let machine := MinesweeperReductionMachine.witnessOfCellCertificate family cellCert
  MinesweeperReductionMachine.reductionOfWitness family machine
    (fun formula => (formulaToBoard_consistent_iff flatten_iff formula).symm)

/-- NP-hardness of Minesweeper consistency, conditional only on the same two
target-specific certificates. -/
theorem minesweeperConsistency_NPHard_of_certificates
    (cellCert : MinesweeperReductionMachine.CellEmitterCertificate family)
    (flatten_iff : ∀ formula : Formula ℕ,
      (family.flatten (formulaScanKinds formula)).Satisfiable ↔ Formula.Satisfiable formula) :
    minesweeperConsistency.NPHard :=
  EncodedLanguage.NPHard.of_reduction
    (unarySATToMinesweeperReduction cellCert flatten_iff)
    CookLevin.encodedUnarySAT_NPHard

/-- The concrete certified block family satisfies the full flattened-grid
correctness theorem. -/
theorem concreteScanBlockFamily_flatten_iff :
    ∀ formula : Formula ℕ,
      (MinesweeperGrid.concreteScanBlockFamily.flatten
        (formulaScanKinds formula)).Satisfiable ↔ Formula.Satisfiable formula :=
  MinesweeperGrid.flattened_satisfiable_iff_formula
    MinesweeperGrid.concreteScanBlockFamily

end LeanNPHardness.MinesweeperRender
