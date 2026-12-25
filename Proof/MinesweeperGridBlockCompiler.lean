import Proof.MinesweeperGridBlocks
import Proof.MinesweeperGridCompiler

/-!
# Block substitution interface for the CNF compiler

This file connects the fixed `84 × 84` block certificate interface to the
verified planar scan compiler.  A `FormulaBlockCertificate` packages:

* one certified primitive block family;
* the kind (`none`, `positive`, or `negative`) assigned to every formula scan
  cell;
* the remaining substitution theorem identifying satisfiability of the
  flattened primitive grid with the abstract scan semantics.

Once concrete `ScanBlock` values are supplied, the fields of this certificate
are filled in and the final compiler theorem is obtained from
`FormulaBlockCertificate.satisfiable_iff`.
-/

namespace MinesweeperGrid

open LeanNPHardness.CNF

/-- Preferred scan kind for one clause/variable intersection.  If a clause
contains both polarities at the same variable it is already tautological; the
preferred kind is positive, and the certificate records that the pure-column
hypothesis is therefore unnecessary for soundness but useful for parity-aware
layout proofs. -/
def scanKindAt (clause : Clause ℕ) (j : Nat) : ScanKind :=
  if hasPositiveAt clause j then .positive
  else if hasNegativeAt clause j then .negative
  else .none

/-- The `none`/`positive`/`negative` plan for every cell of the scan grid. -/
def scanMacroRows (formula : Formula ℕ) : Nat :=
  2 * formula.length

/-- Macro columns: start anchor, alternating update/identity spacer blocks, and
acceptance anchor. -/
def scanMacroCols (formula : Formula ℕ) : Nat :=
  2 * (formulaUnarySize formula + 1) + 3

/-- Block kinds for the spaced, anchored scan layout. -/
def formulaScanKinds (formula : Formula ℕ) :
    Fin (scanMacroRows formula) → Fin (scanMacroCols formula) → ScanKind :=
  fun i j =>
    if i.val % 2 = 0 then
      let clause := formula.getD (i.val / 2) []
      if j.val = 0 then
        .anchorFalse
      else if j.val = scanMacroCols formula - 1 then
        if hasMixedPolarity clause then .none else .anchorTrue
      else if j.val % 2 = 0 then
        if hasMixedPolarity clause then .none else scanKindAt clause (j.val / 2 - 1)
      else
        .none
    else
      .none

/-- A formula is mixed-polarity-free if no clause contains both polarities of
the same variable. -/
def MixedPolarityFree (formula : Formula ℕ) : Prop :=
  ∀ clause ∈ formula, ∀ j : Nat,
    ¬(hasPositiveAt clause j = true ∧ hasNegativeAt clause j = true)

/-- Certificate for substituting a certified block family into the formula
scan layout. -/
structure FormulaBlockCertificate (formula : Formula ℕ) where
  family : ScanBlockFamily
  flattened_equiv :
    (family.flatten (formulaScanKinds formula)).Satisfiable ↔
      FormulaScanSatisfiable formula

/-- Final semantic theorem once a `FormulaBlockCertificate` is supplied. -/
theorem FormulaBlockCertificate.satisfiable_iff
    {formula : Formula ℕ} (certificate : FormulaBlockCertificate formula) :
    (certificate.family.flatten (formulaScanKinds formula)).Satisfiable ↔
      formula.Satisfiable :=
  certificate.flattened_equiv.trans (formulaScanGrid_satisfiable_iff formula)

/-- Primitive-grid area of the flattened compiler. -/
theorem flattened_scanGrid_size_le_polynomial (_family : ScanBlockFamily)
    (formula : Formula ℕ) :
    (scanBlockStride * scanMacroRows formula) *
        (scanBlockStride * scanMacroCols formula) ≤
      1500000 * (formulaUnarySize formula + 1) ^ 2 := by
  let D := formulaUnarySize formula + 1
  have hD : 1 ≤ D := by omega
  have hrows : scanMacroRows formula ≤ 2 * D := by
    have hlen := formula_length_le_unarySize formula
    unfold scanMacroRows
    omega
  have hcols : scanMacroCols formula ≤ 7 * D := by
    unfold scanMacroCols
    omega
  have hrows' : scanBlockStride * scanMacroRows formula ≤ 322 * D := by
    unfold scanBlockStride
    nlinarith
  have hcols' : scanBlockStride * scanMacroCols formula ≤ 1127 * D := by
    unfold scanBlockStride
    nlinarith
  have hprod := Nat.mul_le_mul hrows' hcols'
  have hcoef : 322 * 1127 ≤ 1500000 := by decide
  have hmul := Nat.mul_le_mul_right (D * D) hcoef
  calc
    (scanBlockStride * scanMacroRows formula) *
        (scanBlockStride * scanMacroCols formula)
        ≤ (322 * D) * (1127 * D) := hprod
    _ = (322 * 1127) * (D * D) := by ring
    _ ≤ 1500000 * (D * D) := hmul
    _ = 1500000 * D ^ 2 := by ring

end MinesweeperGrid
