import Statement.Minesweeper
import Mathlib.Algebra.Polynomial.Basic

/-!
# Semantic verifier for Minesweeper consistency

This file gives the exact Boolean checker whose result the polynomial-time
machine in `MinesweeperVerifier` computes.  The checker is deliberately
expressed using `List.range` and `List.getD`, so every condition is directly
comparable with the statement-side definition `Board.AssignmentConsistent`.
-/

namespace LeanNPHardness.MinesweeperSemantic

open MinesweeperStatement
open LeanNPHardness

/-- The Boolean outcome of checking one row-major cell by index. -/
def cellChecksOut (b : Board) (mines : List Bool) (idx : ℕ) : Bool :=
  match b.cells[idx]? with
  | none => true
  | some .covered => true
  | some (.clue k) =>
      (!Board.hasMine mines idx) &&
        (b.adjacentMines mines (idx / b.cols) (idx % b.cols) == k.val)

/-- Check every row-major cell of the board. -/
def checkAllCells (b : Board) (mines : List Bool) : Bool :=
  (List.range b.cells.length).all (cellChecksOut b mines)

/-- Total semantic verifier: check rectangularity, certificate length, clue
cells, and all eight-neighbor clue counts. -/
def verify (pair : Board × List Bool) : Bool :=
  let b := pair.1
  let mines := pair.2
  (b.cells.length == b.rows * b.cols) &&
    (mines.length == b.cells.length) &&
    checkAllCells b mines

@[simp]
theorem checkAllCells_eq_true_iff (b : Board) (mines : List Bool) :
    checkAllCells b mines = true ↔
      ∀ idx (_h : idx < b.cells.length), cellChecksOut b mines idx = true := by
  simp [checkAllCells, List.all_eq_true, List.mem_range]

theorem cellChecksOut_eq_true_iff (b : Board) (mines : List Bool) (idx : ℕ)
    (h : idx < b.cells.length) :
    cellChecksOut b mines idx = true ↔
      match b.cells[idx] with
      | .covered => True
      | .clue k =>
          Board.hasMine mines idx = false ∧
            b.adjacentMines mines (idx / b.cols) (idx % b.cols) = k.val := by
  have hget : b.cells[idx]? = some b.cells[idx] := by
    simp
  cases hcell : b.cells[idx] with
  | covered =>
      simp [cellChecksOut, hget, hcell]
  | clue k =>
      cases hb : Board.hasMine mines idx <;>
        simp [cellChecksOut, hget, hcell, hb]

theorem verify_eq_true_iff_assignment (b : Board) (mines : List Bool) :
    verify (b, mines) = true ↔
      b.cells.length = b.rows * b.cols ∧ b.AssignmentConsistent mines := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, checkAllCells_eq_true_iff]
  constructor
  · rintro ⟨⟨hshape, hlen⟩, hcells⟩
    refine ⟨hshape, hlen, ?_⟩
    intro idx hidx
    exact (cellChecksOut_eq_true_iff b mines idx hidx).1 (hcells idx hidx)
  · rintro ⟨hshape, hlen, hcells⟩
    refine ⟨⟨hshape, hlen⟩, ?_⟩
    intro idx hidx
    exact (cellChecksOut_eq_true_iff b mines idx hidx).2 (hcells idx hidx)

theorem verify_sound (b : Board) (mines : List Bool)
    (h : verify (b, mines) = true) : b.Consistent := by
  rcases (verify_eq_true_iff_assignment b mines).1 h with ⟨hshape, hassignment⟩
  exact ⟨hshape, mines, hassignment⟩

theorem verify_complete (b : Board) (mines : List Bool)
    (h : b.Consistent) (hmines : b.AssignmentConsistent mines) :
    verify (b, mines) = true :=
  (verify_eq_true_iff_assignment b mines).2 ⟨h.1, hmines⟩

theorem exists_verify_iff_consistent (b : Board) :
    (∃ mines : List Bool, verify (b, mines) = true) ↔ b.Consistent := by
  constructor
  · rintro ⟨mines, hverify⟩
    exact verify_sound b mines hverify
  · rintro ⟨hshape, mines, hassignment⟩
    exact ⟨mines, verify_complete b mines ⟨hshape, mines, hassignment⟩ hassignment⟩

/-- The certificate component is never longer than the full tagged pair
encoding. -/
theorem certificate_length_le_pair_length (b : Board) (mines : List Bool) :
    mines.length ≤
      ((PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding).encode (b, mines)).length := by
  simp [PairEncoding.finEncoding, Board.finEncoding, EncodedLanguage.certificateEncoding]

/-- For a length-matching certificate, the linear bound `X` evaluated at the
encoded board length bounds the certificate length. -/
theorem certificate_length_le_board_encoding_length (b : Board) (mines : List Bool)
    (hmines : mines.length = b.cells.length) :
    mines.length ≤ (Board.finEncoding.encode b).length := by
  simp [Board.finEncoding, Board.encode, encodeUnary]
  omega

@[simp]
theorem eval_linearPolynomial (n : ℕ) :
    (Polynomial.X : Polynomial ℕ).eval n = n := by
  simp

/-- The linear polynomial `X` bounds every accepted mine certificate. -/
theorem certificate_length_le_linear_bound (b : Board) (mines : List Bool)
    (hverify : verify (b, mines) = true) :
    mines.length ≤
      (Polynomial.X : Polynomial ℕ).eval
        (Board.finEncoding.encode b).length := by
  have hlen : mines.length = b.cells.length := by
    simpa [verify] using (verify_eq_true_iff_assignment b mines).1 hverify |>.2.1
  simpa using certificate_length_le_board_encoding_length b mines hlen

/-- Package the semantic checker as a `PolytimeVerifier` once its machine
implementation is available. -/
noncomputable def verifierOfMachine
    (computer :
      TM2ComputableInPolyTime
        (PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding)
        boolEncoding verify) :
    EncodedLanguage.PolytimeVerifier minesweeperConsistency where
  verify := verify
  certificateBound := Polynomial.X
  sound input witness hverify := verify_sound input witness hverify
  complete input hconsistent := by
    rcases hconsistent with ⟨hshape, mines, hassignment⟩
    have hverify : verify (input, mines) = true :=
      verify_complete input mines ⟨hshape, mines, hassignment⟩ hassignment
    refine ⟨mines, ?_, hverify⟩
    simpa [minesweeperConsistency] using
      certificate_length_le_linear_bound input mines hverify
  polytime := ⟨computer⟩

/-- Membership in NP from a checked polynomial-time machine for `verify`. -/
theorem inNP_of_machine
    (computer :
      TM2ComputableInPolyTime
        (PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding)
        boolEncoding verify) :
    minesweeperConsistency.InNP :=
  ⟨verifierOfMachine computer⟩

end LeanNPHardness.MinesweeperSemantic
