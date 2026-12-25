import Proof.MinesweeperGeometry
import Proof.MinesweeperGridBlockCompiler
import Proof.MinesweeperTileRender
import Proof.LeanNPHardness.UnaryCNF
import Proof.LeanNPHardness.MachineRoutinePrimitives

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-time transducer interface for the Minesweeper reduction

This file starts the machine layer of the CNF-to-Minesweeper reduction.  The
semantic target is fixed once and for all as
`renderGrid (family.flatten (formulaScanKinds formula))`.

The first stage provides:

* the exact output board dimensions and row-major `Board.encode` shape;
* a finite lookup table for the concrete `7 × 7` rendered tiles;
* reusable stack routines for copying counters, emitting `encodeUnary`
  headers, and reversing a work stack into the canonical board output stack;
* a reduction-witness interface isolating the remaining formula-grid cell
  generator and its polynomial time bound.
-/

namespace MinesweeperReductionMachine

open MinesweeperStatement
open MinesweeperGrid
open LeanNPHardness
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open LeanNPHardness.MinesweeperRender
open LeanNPHardness.Routines

/-! ## The semantic target and its encoded shape -/

/-- The board produced by the formula scan compiler for one certified family of
fixed certified scan blocks. -/
def formulaToBoard (family : ScanBlockFamily) (formula : Formula ℕ) : Board :=
  renderGrid (family.flatten (formulaScanKinds formula))

theorem eight_mul_scanBlockStride (n : ℕ) :
    8 * (scanBlockStride * n) = 672 * n := by
  rw [← Nat.mul_assoc, eight_mul_scanBlockStride_eq_fineBlockStride,
    fineBlockStride_mul_eq]

theorem eight_mul_scanMacroRows (formula : Formula ℕ) :
    8 * (scanBlockStride * scanMacroRows formula) = 1344 * formula.length := by
  rw [eight_mul_scanBlockStride]
  unfold scanMacroRows
  ring

theorem eight_mul_scanMacroCols (formula : Formula ℕ) :
    8 * (scanBlockStride * scanMacroCols formula) =
      1344 * (formulaUnarySize formula + 1) + 2016 := by
  rw [eight_mul_scanBlockStride]
  unfold scanMacroCols
  ring

/-- `8 * scanBlockStride * m = fineBlockStride * m` for any macro count `m`. -/
theorem eight_mul_scanBlockStride_mul (m : ℕ) :
    8 * (scanBlockStride * m) = fineBlockStride * m := by
  rw [eight_mul_scanBlockStride, fineBlockStride_mul_eq]

theorem shifted_cols_sub_one (formula : Formula ℕ) :
    1344 * (formulaUnarySize formula + 1) + 2016 - 1 =
      1344 * (formulaUnarySize formula + 1) + 2015 := by
  let A := 1344 * (formulaUnarySize formula + 1)
  calc
    A + 2016 - 1 = (A + 2015) + 1 - 1 := by
      rw [show (2016 : ℕ) = 2015 + 1 by norm_num, Nat.add_assoc]
    _ = A + 2015 := Nat.add_sub_cancel (A + 2015) 1

@[simp] theorem formulaToBoard_rows (family : ScanBlockFamily) (formula : Formula ℕ) :
    (formulaToBoard family formula).rows = 1344 * formula.length - 1 := by
  unfold formulaToBoard renderGrid
  rw [eight_mul_scanMacroRows]

@[simp] theorem formulaToBoard_cols (family : ScanBlockFamily) (formula : Formula ℕ) :
    (formulaToBoard family formula).cols =
      1344 * (formulaUnarySize formula + 1) + 2015 := by
  unfold formulaToBoard renderGrid
  rw [eight_mul_scanMacroCols]
  exact shifted_cols_sub_one formula

/-- Convert a semantic board cell to its canonical encoding token. -/
def tokenOfCell : Cell → Token
  | .covered => .covered
  | .clue k => .clue k

/-- Convert a list of semantic board cells to encoding tokens. -/
def tokensOfCells (cells : List Cell) : List Token :=
  cells.map tokenOfCell

theorem board_encode_eq_tokens (b : Board) :
    b.encode =
      encodeUnary b.rows ++ encodeUnary b.cols ++ tokensOfCells b.cells := by
  rfl

/-- The rendered board shape in terms of the unary input size. -/
def renderedGrid (family : ScanBlockFamily) (formula : Formula ℕ) :
    Grid (scanBlockStride * scanMacroRows formula)
      (scanBlockStride * scanMacroCols formula) :=
  family.flatten (formulaScanKinds formula)

theorem formulaToBoard_encode_eq (family : ScanBlockFamily) (formula : Formula ℕ) :
    (formulaToBoard family formula).encode =
      encodeUnary (1344 * formula.length - 1) ++
        encodeUnary (1344 * (formulaUnarySize formula + 1) + 2015) ++
          List.ofFn (fun i : Fin
              ((1344 * formula.length - 1) *
                (1344 * (formulaUnarySize formula + 1) + 2015)) =>
            tokenOfCell <| fineCell (renderedGrid family formula)
              (i.val / (1344 * (formulaUnarySize formula + 1) + 2015))
              (i.val % (1344 * (formulaUnarySize formula + 1) + 2015))) := by
  rw [board_encode_eq_tokens]
  rw [formulaToBoard_rows, formulaToBoard_cols]
  simp only [formulaToBoard, renderedGrid, renderGrid, tokensOfCells, List.map_ofFn,
    Function.comp_def]
  simp only [eight_mul_scanMacroRows, eight_mul_scanMacroCols,
    shifted_cols_sub_one, Fin.val_cast]

theorem board_encode_length_eq (b : Board) :
    b.encode.length = b.rows + b.cols + b.cells.length + 2 := by
  rw [board_encode_eq_tokens]
  simp [encodeUnary, tokensOfCells, List.length_append]
  omega

theorem formulaToBoard_encode_length_le (family : ScanBlockFamily) (formula : Formula ℕ) :
    (formulaToBoard family formula).encode.length ≤
      50000000 * ((encode formula).length + 1) ^ 2 := by
  let L := (encode formula).length
  let D := L + 1
  have hD : 1 ≤ D := by omega
  have hlen : formula.length ≤ L := formula_length_le_unarySize formula
  have hrows : (formulaToBoard family formula).rows ≤ 1344 * D := by
    rw [formulaToBoard_rows]
    change 1344 * formula.length - 1 ≤ 1344 * (L + 1)
    omega
  have hcols : (formulaToBoard family formula).cols ≤ 3359 * D := by
    rw [formulaToBoard_cols]
    change 1344 * (L + 1) + 2015 ≤ 3359 * (L + 1)
    have hD0 : 0 ≤ L := Nat.zero_le _
    nlinarith
  have hcells : (formulaToBoard family formula).cells.length =
      (formulaToBoard family formula).rows * (formulaToBoard family formula).cols := by
    simp [formulaToBoard]
  have hprod : (formulaToBoard family formula).rows *
      (formulaToBoard family formula).cols ≤ (1344 * D) * (3359 * D) :=
    Nat.mul_le_mul hrows hcols
  have hlin : (formulaToBoard family formula).rows +
      (formulaToBoard family formula).cols +
      (formulaToBoard family formula).rows * (formulaToBoard family formula).cols + 2 ≤
      1344 * D + 3359 * D + (1344 * D) * (3359 * D) + 2 := by
    omega
  have hquad : 1344 * D + 3359 * D + (1344 * D) * (3359 * D) + 2 ≤
      50000000 * D ^ 2 := by
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    nlinarith
  rw [board_encode_length_eq, hcells]
  exact hlin.trans hquad

/-! ## Finite rendered-tile table -/

/-- The canonical `7 × 7` rendering token for tile `t` at local coordinate
`(dr, dc)`. Out-of-range coordinates are `.covered`, exactly as in `get7`. -/
def tileTokenAt (t : Tile) (dr dc : ℕ) : Token :=
  tokenOfCell (get7 (tileBoard t) dr dc)

/-- Every tile has a finite `49`-entry row-major token table. -/
def tileTokenTable (t : Tile) : List Token :=
  List.ofFn fun i : Fin 49 =>
    tileTokenAt t (i.val / 7) (i.val % 7)

@[simp] theorem tileTokenTable_length (t : Tile) :
    (tileTokenTable t).length = 49 := by
  simp [tileTokenTable]

theorem tileTokenAt_eq_table_getD (t : Tile) {dr dc : ℕ}
    (hdr : dr < 7) (hdc : dc < 7) :
    tileTokenAt t dr dc = (tileTokenTable t).getD (dr * 7 + dc) .covered := by
  simp only [tileTokenAt, tileTokenTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hidx : dr * 7 + dc < 49 := by omega
  rw [dite_eq_left hidx]
  have hdiv : (dr * 7 + dc) / 7 = dr := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 7)]
    simp [Nat.div_eq_of_lt hdc]
  have hmod : (dr * 7 + dc) % 7 = dc := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hdc
  simp [hdiv, hmod]

/-- The tile cell read by `fineCell` at a non-gap fine coordinate. -/
theorem fineCell_tile_eq (family : ScanBlockFamily) (formula : Formula ℕ)
    {tr tc dr dc : ℕ}
    (htr : tr < scanBlockStride * scanMacroRows formula)
    (htc : tc < scanBlockStride * scanMacroCols formula)
    (hdr : dr < 7) (hdc : dc < 7) :
    fineCell (renderedGrid family formula) (8 * tr + dr) (8 * tc + dc) =
      get7 (tileBoard ((renderedGrid family formula).tile ⟨tr, htr⟩ ⟨tc, htc⟩)) dr dc := by
  have hdivr : (8 * tr + dr) / 8 = tr := by
    rw [Nat.mul_add_div (by decide : 0 < 8)]
    rw [Nat.div_eq_of_lt (by omega : dr < 8)]
    simp
  have hmodr : (8 * tr + dr) % 8 = dr := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : dr < 8)]
  have hdivc : (8 * tc + dc) / 8 = tc := by
    rw [Nat.mul_add_div (by decide : 0 < 8)]
    rw [Nat.div_eq_of_lt (by omega : dc < 8)]
    simp
  have hmodc : (8 * tc + dc) % 8 = dc := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : dc < 8)]
  unfold fineCell
  rw [coarsePosition, hdivr, hmodr, hdivc, hmodc]
  simp [hdr, hdc, htr, htc]

theorem fineCell_token_tile (family : ScanBlockFamily) (formula : Formula ℕ)
    {tr tc dr dc : ℕ}
    (htr : tr < scanBlockStride * scanMacroRows formula)
    (htc : tc < scanBlockStride * scanMacroCols formula)
    (hdr : dr < 7) (hdc : dc < 7) :
    tokenOfCell (fineCell (renderedGrid family formula) (8 * tr + dr) (8 * tc + dc)) =
      tileTokenAt ((renderedGrid family formula).tile ⟨tr, htr⟩ ⟨tc, htc⟩) dr dc := by
  rw [fineCell_tile_eq family formula htr htc hdr hdc]
  rfl

theorem eight_mul_add_div (a b : ℕ) : (8 * a + b) / 8 = a + b / 8 := by
  rw [Nat.mul_add_div (by decide : 0 < 8)]

theorem eight_mul_add_mod (a b : ℕ) : (8 * a + b) % 8 = b % 8 := by
  rw [Nat.mul_add_mod]

theorem gapClueNat_mod_lt_nine {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) :
    gapClueNat grid r c % 9 < 9 :=
  Nat.mod_lt _ (by decide)

/-- The encoded clue token for a gap at fine coordinate `(r,c)`. -/
def gapToken {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) : Token :=
  Token.clue ⟨gapClueNat grid r c % 9, gapClueNat_mod_lt_nine grid r c⟩

theorem fineCell_gap_eq {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ)
    (hgap : ¬(r % 8 < 7 ∧ c % 8 < 7)) :
    fineCell grid r c = Cell.clue
      ⟨gapClueNat grid r c % 9, gapClueNat_mod_lt_nine grid r c⟩ := by
  unfold fineCell coarsePosition
  simp [hgap]

/-- The clue pair produced by two facing active block ports. -/
def glueToken (a b : Bool) : Token :=
  .clue ⟨gluePairValue a b, by
    unfold gluePairValue
    split_ifs <;> decide⟩

theorem gluePairValue_mod_nine (a b : Bool) :
    gluePairValue a b % 9 = gluePairValue a b := by
  unfold gluePairValue
  split_ifs <;> decide

@[simp] theorem tokenOfCell_gapToken {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) :
    tokenOfCell (Cell.clue
      ⟨gapClueNat grid r c % 9, gapClueNat_mod_lt_nine grid r c⟩) =
      gapToken grid r c := rfl

theorem fineCell_points_eq {rows cols : ℕ} (grid : Grid rows cols) (R C : ℕ) :
    fineCell grid (8 * R + 7) (8 * C + 7) = Cell.clue ⟨4, by decide⟩ := by
  have hgap : ¬((8 * R + 7) % 8 < 7 ∧ (8 * C + 7) % 8 < 7) := by
    rw [eight_mul_add_mod, eight_mul_add_mod]
    simp
  rw [fineCell_gap_eq grid (8 * R + 7) (8 * C + 7) hgap]
  have hr : (8 * R + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  have hc : (8 * C + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  simp [gapClueNat, hr, hc]

theorem fineCell_rowGap_fixed {rows cols : ℕ} (grid : Grid rows cols)
    (R C dc : ℕ) (hdc : dc = 0 ∨ dc = 1 ∨ dc = 5 ∨ dc = 6) :
    fineCell grid (8 * R + 7) (8 * C + dc) =
      if dc = 0 ∨ dc = 6 then Cell.clue ⟨4, by decide⟩
      else Cell.clue ⟨6, by decide⟩ := by
  have hdc7 : dc < 7 := by omega
  have hgap : ¬((8 * R + 7) % 8 < 7 ∧ (8 * C + dc) % 8 < 7) := by
    rw [eight_mul_add_mod, eight_mul_add_mod]
    simp
  rw [fineCell_gap_eq grid (8 * R + 7) (8 * C + dc) hgap]
  have hr : (8 * R + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  have hc : (8 * C + dc) % 8 = dc := by
    rw [eight_mul_add_mod, Nat.mod_eq_of_lt (by omega : dc < 8)]
  have hdiv : (8 * C + dc) / 8 = C := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by omega : dc < 8)]; simp
  rcases hdc with rfl | rfl | rfl | rfl <;> simp [gapClueNat, hr, hc]

theorem fineCell_colGap_fixed {rows cols : ℕ} (grid : Grid rows cols)
    (R C dr : ℕ) (hdr : dr = 0 ∨ dr = 1 ∨ dr = 5 ∨ dr = 6) :
    fineCell grid (8 * R + dr) (8 * C + 7) =
      if dr = 0 ∨ dr = 6 then Cell.clue ⟨4, by decide⟩
      else Cell.clue ⟨6, by decide⟩ := by
  have hdr7 : dr < 7 := by omega
  have hgap : ¬((8 * R + dr) % 8 < 7 ∧ (8 * C + 7) % 8 < 7) := by
    rw [eight_mul_add_mod, eight_mul_add_mod]
    simp
  rw [fineCell_gap_eq grid (8 * R + dr) (8 * C + 7) hgap]
  have hr : (8 * R + dr) % 8 = dr := by
    rw [eight_mul_add_mod, Nat.mod_eq_of_lt (by omega : dr < 8)]
  have hc : (8 * C + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  have hdiv : (8 * R + dr) / 8 = R := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by omega : dr < 8)]; simp
  rcases hdr with rfl | rfl | rfl | rfl <;> simp [gapClueNat, hr, hc]

theorem fineCell_rowGap_active {rows cols : ℕ} (grid : Grid rows cols)
    {R C dc : ℕ} (hdc : dc = 2 ∨ dc = 3 ∨ dc = 4)
    (hR : R + 1 < rows) (hC : C < cols) :
    fineCell grid (8 * R + 7) (8 * C + dc) =
      Cell.clue ⟨gluePairValue
          ((grid.tile ⟨R, by omega⟩ ⟨C, hC⟩).active .bottom)
          ((grid.tile ⟨R + 1, hR⟩ ⟨C, hC⟩).active .top),
        by
          unfold gluePairValue
          split_ifs <;> decide⟩ := by
  have hdc7 : dc < 7 := by omega
  have hdc_ne0 : dc ≠ 0 := by omega
  have hdc_ne6 : dc ≠ 6 := by omega
  have hdc_ne1 : dc ≠ 1 := by omega
  have hdc_ne5 : dc ≠ 5 := by omega
  have hdc_ne7 : dc ≠ 7 := by omega
  have hR0 : R < rows := by omega
  have hgap : ¬((8 * R + 7) % 8 < 7 ∧ (8 * C + dc) % 8 < 7) := by
    rw [eight_mul_add_mod, eight_mul_add_mod]
    simp
  rw [fineCell_gap_eq grid (8 * R + 7) (8 * C + dc) hgap]
  have hr : (8 * R + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  have hc : (8 * C + dc) % 8 = dc := by
    rw [eight_mul_add_mod, Nat.mod_eq_of_lt (by omega : dc < 8)]
  have hdivR : (8 * R + 7) / 8 = R := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by decide : 7 < 8)]; simp
  have hdivC : (8 * C + dc) / 8 = C := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by omega : dc < 8)]; simp
  simp [gapClueNat, hr, hc, hdivR, hdivC, hdc_ne0, hdc_ne6, hdc_ne1, hdc_ne5,
    hdc_ne7, hR, hR0, hC, gluePairValue_mod_nine]

theorem fineCell_colGap_active {rows cols : ℕ} (grid : Grid rows cols)
    {R C dr : ℕ} (hdr : dr = 2 ∨ dr = 3 ∨ dr = 4)
    (hR : R < rows) (hC : C + 1 < cols) :
    fineCell grid (8 * R + dr) (8 * C + 7) =
      Cell.clue ⟨gluePairValue
          ((grid.tile ⟨R, hR⟩ ⟨C, by omega⟩).active .right)
          ((grid.tile ⟨R, hR⟩ ⟨C + 1, hC⟩).active .left),
        by
          unfold gluePairValue
          split_ifs <;> decide⟩ := by
  have hdr7 : dr < 7 := by omega
  have hdr_ne0 : dr ≠ 0 := by omega
  have hdr_ne6 : dr ≠ 6 := by omega
  have hdr_ne1 : dr ≠ 1 := by omega
  have hdr_ne5 : dr ≠ 5 := by omega
  have hdr_ne7 : dr ≠ 7 := by omega
  have hC0 : C < cols := by omega
  have hgap : ¬((8 * R + dr) % 8 < 7 ∧ (8 * C + 7) % 8 < 7) := by
    rw [eight_mul_add_mod, eight_mul_add_mod]
    simp
  rw [fineCell_gap_eq grid (8 * R + dr) (8 * C + 7) hgap]
  have hr : (8 * R + dr) % 8 = dr := by
    rw [eight_mul_add_mod, Nat.mod_eq_of_lt (by omega : dr < 8)]
  have hc : (8 * C + 7) % 8 = 7 := by rw [eight_mul_add_mod]
  have hdivR : (8 * R + dr) / 8 = R := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by omega : dr < 8)]; simp
  have hdivC : (8 * C + 7) / 8 = C := by
    rw [eight_mul_add_div, Nat.div_eq_of_lt (by decide : 7 < 8)]; simp
  simp [gapClueNat, hr, hc, hdivR, hdivC, hdr_ne0, hdr_ne6, hdr_ne1, hdr_ne5,
    hdr_ne7, hR, hC, hC0, gluePairValue_mod_nine]

/-! ## A small stack alphabet for the formula-grid transducer -/

/-- Symbols stored on work stacks. -/
inductive WorkSymbol
  | mark
  | sym (s : Sym)
  | token (t : Token)
  | kind (k : ScanKind)
  | localRow (r : Fin 671)
  | bit (positive negative : Bool)
  | flag
  deriving DecidableEq, Fintype, Repr

/-- Work-stack names used by the reduction machine. -/
inductive WorkName
  | rev
  | counter
  | counterCopy
  | scratch
  | formula
  | formulaRev
  | size
  | clauses
  | blockRows
  | blockCols
  | fineRows
  | fineCols
  | kinds
  | rowCopy
  | macroCols
  | macroColsRaw
  | bits
  | bitsRev
  | bitCopy
  | bitTemp
  | mixedFlag
  | localRows
  | rowCounter
  deriving DecidableEq, Fintype, Repr

/-- All stacks of the reduction machine. -/
inductive MachineStack
  | input
  | output
  | work (w : WorkName)
  deriving DecidableEq, Fintype, Repr

/-- The dependent alphabet family of the reduction machine. -/
abbrev MachineAlphabet : MachineStack → Type
  | .input => Sym
  | .output => Token
  | .work _ => WorkSymbol

instance (k : MachineStack) : Fintype (MachineAlphabet k) := by
  cases k with
  | input => exact inferInstanceAs (Fintype Sym)
  | output => exact inferInstanceAs (Fintype Token)
  | work w => exact inferInstanceAs (Fintype WorkSymbol)

instance (k : MachineStack) : DecidableEq (MachineAlphabet k) := by
  cases k with
  | input => exact inferInstanceAs (DecidableEq Sym)
  | output => exact inferInstanceAs (DecidableEq Token)
  | work w => exact inferInstanceAs (DecidableEq WorkSymbol)

abbrev RStacks := Stacks MachineAlphabet
abbrev RRoutine := Routine MachineAlphabet

/-- A unary counter with `n` marks. -/
def marks (n : ℕ) : List WorkSymbol :=
  List.replicate n .mark

@[simp] theorem marks_length (n : ℕ) : (marks n).length = n := by
  simp [marks]

@[simp] theorem marks_zero : marks 0 = [] := rfl

theorem marks_append (m n : ℕ) : marks (m + n) = marks m ++ marks n := by
  simp [marks]

theorem mark_cons_marks (n : ℕ) :
    WorkSymbol.mark :: marks n = marks (n + 1) := rfl

theorem singleton_mark_append_marks (n : ℕ) :
    [WorkSymbol.mark] ++ marks n = marks (n + 1) := rfl

@[simp] theorem tail_marks (n : ℕ) : (marks n).tail = marks (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => simp [marks]

theorem flatten_replicate_marks (a k : ℕ) :
    (List.replicate k (marks a)).flatten = marks (a * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← marks_append, Nat.mul_succ]
      congr 1
      omega

/-- A work stack holding a rendered token list. -/
def workTokens (xs : List Token) : List WorkSymbol :=
  xs.map WorkSymbol.token

/-- Project a work symbol back to a token, defaulting to `.covered`. -/
def tokenOfWork : WorkSymbol → Token
  | .token t => t
  | _ => .covered

@[simp] theorem tokenOfWork_token (t : Token) :
    tokenOfWork (.token t) = t := rfl

@[simp] theorem map_tokenOfWork_workTokens (xs : List Token) :
    (workTokens xs).map tokenOfWork = xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
      change tokenOfWork (WorkSymbol.token t) :: (workTokens xs).map tokenOfWork = t :: xs
      rw [tokenOfWork_token, ih]

theorem map_tokenOfWork_reverse_workTokens (xs : List Token) :
    ((workTokens xs).reverse.map tokenOfWork).reverse = xs := by
  rw [List.map_reverse, List.reverse_reverse, map_tokenOfWork_workTokens]

/-- Copy one unary work counter onto another through an empty scratch stack. -/
def copyWork (src dst scr : WorkName) : RRoutine :=
  copyAll (.work src) (.work dst) (.work scr) id id id .mark .mark .mark

theorem work_ne {a b : WorkName} (h : a ≠ b) : MachineStack.work a ≠ MachineStack.work b :=
  fun e => h (MachineStack.work.inj e)

theorem copyWork_exits (src dst scr : WorkName) (hsd : src ≠ dst) (hss : src ≠ scr)
    (hds : dst ≠ scr) (S : RStacks) (hscr : S (.work scr) = []) :
    (copyWork src dst scr).Exits S (4 * (S (.work src)).length + 2)
      (Function.update S (.work dst) (S (.work src) ++ S (.work dst))) := by
  have := copyAll_exits (Γ := MachineAlphabet) (.work src) (.work dst) (.work scr)
    id id id .mark .mark .mark (work_ne hsd) (work_ne hss) (work_ne hds)
    (fun _ => rfl) S hscr
  simpa [copyWork] using this

/-- Push an arbitrary constant work list onto a work stack in one counted
step. -/
def pushWork (dst : WorkName) (xs : List WorkSymbol) : RRoutine :=
  pushList (.work dst) xs

theorem pushWork_exits (dst : WorkName) (xs : List WorkSymbol) (S : RStacks) :
    (pushWork dst xs).Exits S 1
      (Function.update S (.work dst) (xs ++ S (.work dst))) :=
  by simpa [pushWork] using pushList_exits (.work dst) xs S

theorem popWork_exits (src : WorkName) (S : RStacks) :
    (popOne (.work src)).Exits S 1
      (Function.update S (.work src) (S (.work src)).tail) :=
  popOne_exits (.work src) S

/-! ## Unary-CNF intake and initial layout counters -/

/-- Number of clause terminators in a unary symbol stream. -/
def countEnds : List Sym → ℕ
  | [] => 0
  | .endClause :: rest => countEnds rest + 1
  | _ :: rest => countEnds rest

@[simp] theorem countEnds_nil : countEnds [] = 0 := rfl

@[simp] theorem countEnds_endClause (rest : List Sym) :
    countEnds (.endClause :: rest) = countEnds rest + 1 := rfl

@[simp] theorem countEnds_pos (rest : List Sym) :
    countEnds (.pos :: rest) = countEnds rest := rfl

@[simp] theorem countEnds_neg (rest : List Sym) :
    countEnds (.neg :: rest) = countEnds rest := rfl

@[simp] theorem countEnds_mark (rest : List Sym) :
    countEnds (.mark :: rest) = countEnds rest := rfl

theorem countEnds_append (left right : List Sym) :
    countEnds (left ++ right) = countEnds left + countEnds right := by
  induction left with
  | nil => simp
  | cons s left ih =>
      cases s <;> simp [ih, Nat.add_assoc, Nat.add_comm]

theorem countEnds_le_length (xs : List Sym) : countEnds xs ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
      cases s <;> simp [countEnds] <;> omega

@[simp] theorem countEnds_replicate_mark (n : ℕ) :
    countEnds (List.replicate n .mark) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem countEnds_encodeLiteral (literal : Literal ℕ) :
    countEnds (encodeLiteral literal) = 0 := by
  cases literal <;> simp [encodeLiteral]

theorem countEnds_flatMap_encodeLiteral (clause : Clause ℕ) :
    countEnds (clause.flatMap encodeLiteral) = 0 := by
  induction clause with
  | nil => rfl
  | cons literal clause ih =>
      simp [countEnds_append, countEnds_encodeLiteral literal, ih]

theorem countEnds_encodeClause (clause : Clause ℕ) :
    countEnds (encodeClause clause) = 1 := by
  simp [encodeClause, countEnds_append, countEnds_flatMap_encodeLiteral]

theorem countEnds_encode (formula : Formula ℕ) :
    countEnds (encode formula) = formula.length := by
  induction formula with
  | nil => rfl
  | cons clause formula ih =>
      rw [encode_cons, countEnds_append, countEnds_encodeClause, ih]
      rw [List.length_cons]
      omega

/-- Embed a unary CNF input symbol into the work alphabet. -/
def symToWork : Sym → WorkSymbol
  | .mark => .mark
  | .pos => .sym .pos
  | .neg => .sym .neg
  | .endClause => .sym .endClause

/-- Initial stacks of the reduction machine: the input word alone. -/
def initialStacks (input : List Sym) : RStacks
  | .input => input
  | .output => []
  | .work _ => []

/-- Stacks after consuming `i` symbols of a unary CNF stream. -/
def intakeState (src : List Sym) (i : ℕ) : RStacks
  | .input => src.drop i
  | .work .formulaRev => ((src.take i).map symToWork).reverse
  | .work .size => marks i
  | .work .clauses => marks (countEnds (src.take i))
  | _ => []

/-- Consume one input symbol, storing it on `formulaRev` and updating the
unary size and clause counters. -/
def intakeHandler (s : Sym) : RRoutine :=
  seq (pushList (.work .formulaRev) [symToWork s])
    (seq (pushList (.work .size) [WorkSymbol.mark])
      (pushList (.work .clauses)
        (if s = .endClause then [WorkSymbol.mark] else [])))

theorem intakeHandler_exits (src : List Sym) (i : ℕ) (hi : i < src.length) :
    (intakeHandler (src[i]'hi)).Exits
      (Function.update (intakeState src i) .input (src.drop (i + 1)))
      3 (intakeState src (i + 1)) := by
  let s := src[i]'hi
  have htake : src.take (i + 1) = src.take i ++ [s] := by
    dsimp [s]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have hformula :
      [symToWork s] ++ (intakeState src i) (.work .formulaRev) =
        (intakeState src (i + 1)) (.work .formulaRev) := by
    simp only [intakeState]
    rw [htake, List.map_append, List.map_singleton, List.reverse_append]
    simp [symToWork]
  have hmarks : [WorkSymbol.mark] ++ (intakeState src i) (.work .size) =
      (intakeState src (i + 1)) (.work .size) := by
    simp only [intakeState]
    exact singleton_mark_append_marks i
  have hclauses :
      (if s = .endClause then [WorkSymbol.mark] else []) ++
          (intakeState src i) (.work .clauses) =
        (intakeState src (i + 1)) (.work .clauses) := by
    simp only [intakeState]
    rw [htake, countEnds_append]
    cases s with
    | endClause => exact singleton_mark_append_marks _
    | pos => rfl
    | neg => rfl
    | mark => rfl
  let S₀ : RStacks :=
    Function.update (intakeState src i) .input (src.drop (i + 1))
  let S₁ : RStacks :=
    Function.update S₀ (.work .formulaRev)
      ([symToWork s] ++ (intakeState src i) (.work .formulaRev))
  let S₂ : RStacks :=
    Function.update S₁ (.work .size)
      ([WorkSymbol.mark] ++ (intakeState src i) (.work .size))
  let S₃ : RStacks :=
    Function.update S₂ (.work .clauses)
      ((if s = .endClause then [WorkSymbol.mark] else []) ++
        (intakeState src i) (.work .clauses))
  have hS₀formula : S₀ (.work .formulaRev) =
      (intakeState src i) (.work .formulaRev) := by
    simp [S₀, intakeState, Function.update_of_ne]
  have hS₀size : S₀ (.work .size) = (intakeState src i) (.work .size) := by
    simp [S₀, intakeState, Function.update_of_ne]
  have hS₀clauses : S₀ (.work .clauses) = (intakeState src i) (.work .clauses) := by
    simp [S₀, intakeState, Function.update_of_ne]
  have hS₁size : S₁ (.work .size) = (intakeState src i) (.work .size) := by
    simp [S₁, intakeState, Function.update_of_ne, hS₀size]
  have hS₁clauses : S₁ (.work .clauses) = (intakeState src i) (.work .clauses) := by
    simp [S₁, intakeState, Function.update_of_ne, hS₀clauses]
  have hS₂clauses : S₂ (.work .clauses) = (intakeState src i) (.work .clauses) := by
    simp [S₂, intakeState, Function.update_of_ne, hS₁clauses]
  have hp1 := pushList_exits (Γ := MachineAlphabet) (.work .formulaRev)
    [symToWork s] S₀
  have hp1' : (pushList (.work .formulaRev) [symToWork s]).Exits S₀ 1 S₁ := by
    simpa [S₁, hS₀formula] using hp1
  have hp2 := pushList_exits (Γ := MachineAlphabet) (.work .size)
    [WorkSymbol.mark] S₁
  have hp2' : (pushList (.work .size) [WorkSymbol.mark]).Exits S₁ 1 S₂ := by
    simpa [S₂, hS₁size] using hp2
  have hp3 := pushList_exits (Γ := MachineAlphabet) (.work .clauses)
    (if s = .endClause then [WorkSymbol.mark] else []) S₂
  have hp3' :
      (pushList (.work .clauses) (if s = .endClause then [WorkSymbol.mark] else [])).Exits
        S₂ 1 S₃ := by
    simpa [S₃, hS₂clauses] using hp3
  have hcomb := seq_exits _ _ hp1' (seq_exits _ _ hp2' hp3')
  have hstack : S₃ = intakeState src (i + 1) := by
    funext q
    cases q with
    | input => simp [S₃, S₂, S₁, S₀, intakeState, Function.update_of_ne]
    | output => rfl
    | work w =>
        cases w with
        | formulaRev =>
            simpa [S₃, S₂, S₁, S₀, Function.update_of_ne, hS₀formula] using hformula
        | size =>
            simpa [S₃, S₂, S₁, S₀, Function.update_of_ne, hS₀size, hS₁size] using hmarks
        | clauses =>
            simpa [S₃, S₂, S₁, S₀, Function.update_of_ne, hS₀clauses, hS₁clauses, hS₂clauses]
              using hclauses
        | _ => simp [S₃, S₂, S₁, S₀, Function.update_of_ne, intakeState]
  rw [hstack] at hcomb
  unfold intakeHandler
  exact hcomb

/-- Consume the entire unary CNF input, counting symbols and clauses. -/
def intake : RRoutine :=
  loop .input (dispatch .input intakeHandler)

theorem intake_exits (src : List Sym) :
    intake.Exits (initialStacks src) (5 * src.length + 1)
      (intakeState src src.length) := by
  have hbody : ∀ i < src.length,
      (dispatch .input intakeHandler).Exits (intakeState src i) 4
        (intakeState src (i + 1)) := by
    intro i hi
    have hsplit : src.drop i = src[i]'hi :: src.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hdisp := dispatch_exits (Γ := MachineAlphabet) .input intakeHandler
      (intakeState src i) (src[i]'hi) (src.drop (i + 1)) hsplit
      (intakeHandler_exits src i hi)
    simpa [Nat.add_comm] using hdisp
  have hloop := loop_exits (Γ := MachineAlphabet) .input
    (dispatch .input intakeHandler) src.length
    (intakeState src) (fun _ => 4) hbody
    (fun i hi => by simp [intakeState, List.drop_eq_nil_iff]; omega)
    (by simp [intakeState])
  have hsteps : loopSteps (fun _ => 4) src.length = 5 * src.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  have hstart : intakeState src 0 = initialStacks src := by
    funext q
    cases q with
    | input => simp [intakeState, initialStacks]
    | output => simp [intakeState, initialStacks]
    | work w => cases w <;> simp [intakeState, initialStacks]
  rw [hstart] at hloop
  simpa [intake] using hloop

/-- Reverse the accumulated formula stream into canonical left-to-right
order. -/
def reverseFormula : RRoutine :=
  moveAll (.work .formulaRev) (.work .formula) id .mark

/-- Stacks after the formula and the two block dimensions are known. -/
def formulaReadyState (src : List Sym) : RStacks
  | .work .formula => src.map symToWork
  | .work .size => marks src.length
  | .work .clauses => marks (countEnds src)
  | _ => []

theorem reverseFormula_exits (src : List Sym) :
    reverseFormula.Exits (intakeState src src.length) (2 * src.length + 1)
      (formulaReadyState src) := by
  have h := moveAll_exits (Γ := MachineAlphabet) (.work .formulaRev) (.work .formula)
    (by decide : MachineStack.work .formulaRev ≠ MachineStack.work .formula) id .mark
    (intakeState src src.length)
  have hrev : (intakeState src src.length) (.work .formulaRev) =
      (src.map symToWork).reverse := by simp [intakeState]
  rw [hrev] at h
  have hlen : ((src.map symToWork).reverse).length = src.length := by simp
  rw [hlen] at h
  have hmap : (((src.map symToWork).reverse).map id).reverse = src.map symToWork := by simp
  rw [hmap] at h
  have hstate :
      Function.update
        (Function.update (intakeState src src.length) (.work .formulaRev) [])
        (.work .formula) (src.map symToWork ++
          intakeState src src.length (.work .formula)) =
        formulaReadyState src := by
    funext q
    cases q with
    | input => simp [formulaReadyState, intakeState]
    | output => rfl
    | work w =>
        cases w <;> simp [formulaReadyState, intakeState, Function.update_of_ne]
  rw [hstate] at h
  simpa [reverseFormula] using h

/-- Repeat a constant push once per mark of a unary source counter. -/
def repeatPush (src dst : WorkName) (xs : List WorkSymbol) : RRoutine :=
  loop (.work src) (seq (popOne (.work src)) (pushList (.work dst) xs))

def repeatPushStacks (S : RStacks) (src dst : WorkName) (xs : List WorkSymbol)
    (done rem : ℕ) : RStacks :=
  Function.update
    (Function.update S (.work src) (marks rem))
    (.work dst) ((List.replicate done xs).flatten ++ S (.work dst))

theorem repeatPushStacks_src (S : RStacks) (src dst : WorkName) (xs : List WorkSymbol)
    (done rem : ℕ) (hne : src ≠ dst) :
    repeatPushStacks S src dst xs done rem (.work src) = marks rem := by
  simp [repeatPushStacks, Function.update_of_ne (work_ne hne)]

theorem repeatPushStacks_dst (S : RStacks) (src dst : WorkName) (xs : List WorkSymbol)
    (done rem : ℕ) :
    repeatPushStacks S src dst xs done rem (.work dst) =
      (List.replicate done xs).flatten ++ S (.work dst) := by
  simp [repeatPushStacks]

theorem repeatPushStacks_of_ne (S : RStacks) (src dst : WorkName) (xs : List WorkSymbol)
    (done rem : ℕ) (_hne : src ≠ dst) (q : WorkName) (hqs : q ≠ src) (hqd : q ≠ dst) :
    repeatPushStacks S src dst xs done rem (.work q) = S (.work q) := by
  simp [repeatPushStacks, Function.update_of_ne (work_ne hqs), Function.update_of_ne (work_ne hqd)]

theorem repeatPush_exits (src dst : WorkName) (hne : src ≠ dst)
    (xs : List WorkSymbol) (S : RStacks) (k : ℕ) (hsrc : S (.work src) = marks k) :
    (repeatPush src dst xs).Exits S (3 * k + 1)
      (repeatPushStacks S src dst xs k 0) := by
  have hbody : ∀ i < k,
      (seq (popOne (.work src)) (pushList (.work dst) xs)).Exits
        (repeatPushStacks S src dst xs i (k - i)) 2
        (repeatPushStacks S src dst xs (i + 1) (k - (i + 1))) := by
    intro i hi
    have hpop := popOne_exits (Γ := MachineAlphabet) (.work src)
      (repeatPushStacks S src dst xs i (k - i))
    have hpop' : Function.update (repeatPushStacks S src dst xs i (k - i)) (.work src)
        (repeatPushStacks S src dst xs i (k - i) (.work src)).tail =
        repeatPushStacks S src dst xs i (k - (i + 1)) := by
      funext q
      cases q with
      | input => rfl
      | output => rfl
      | work q =>
          by_cases hqs : q = src
          · subst q
            have hsub : k - i = (k - (i + 1)) + 1 := by omega
            rw [Function.update_self, repeatPushStacks_src _ _ _ _ _ _ hne,
              repeatPushStacks_src _ _ _ _ _ _ hne]
            simp [marks, hsub]
          · by_cases hqd : q = dst
            · subst q
              rw [Function.update_of_ne (work_ne hne.symm), repeatPushStacks_dst,
                repeatPushStacks_dst]
            · rw [Function.update_of_ne (work_ne hqs),
                repeatPushStacks_of_ne _ _ _ _ _ _ hne q hqs hqd,
                repeatPushStacks_of_ne _ _ _ _ _ _ hne q hqs hqd]
    rw [hpop'] at hpop
    have hpush := pushList_exits (Γ := MachineAlphabet) (.work dst) xs
      (repeatPushStacks S src dst xs i (k - (i + 1)))
    have hpush' : Function.update (repeatPushStacks S src dst xs i (k - (i + 1))) (.work dst)
        (xs ++ repeatPushStacks S src dst xs i (k - (i + 1)) (.work dst)) =
        repeatPushStacks S src dst xs (i + 1) (k - (i + 1)) := by
      funext q
      cases q with
      | input => rfl
      | output => rfl
      | work q =>
          by_cases hqd : q = dst
          · subst q
            rw [Function.update_self, repeatPushStacks_dst, repeatPushStacks_dst]
            simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
          · rw [Function.update_of_ne (work_ne hqd)]
            by_cases hqs : q = src
            · subst q
              rw [repeatPushStacks_src _ _ _ _ _ _ hne,
                repeatPushStacks_src _ _ _ _ _ _ hne]
            · rw [repeatPushStacks_of_ne _ _ _ _ _ _ hne q hqs hqd,
                repeatPushStacks_of_ne _ _ _ _ _ _ hne q hqs hqd]
    rw [hpush'] at hpush
    exact seq_exits _ _ hpop hpush
  have hloop := loop_exits (Γ := MachineAlphabet) (.work src)
    (seq (popOne (.work src)) (pushList (.work dst) xs)) k
    (fun i => repeatPushStacks S src dst xs i (k - i)) (fun _ => 2) hbody
    (fun i hi => by
      intro h
      have hlen := congrArg List.length h
      rw [repeatPushStacks_src _ _ _ _ _ _ hne] at hlen
      simp [marks] at hlen
      omega)
    (by simp [repeatPushStacks_src _ _ _ _ _ _ hne])
  have hsteps : loopSteps (fun _ => 2) k = 3 * k + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  simp only [Nat.sub_zero, Nat.sub_self] at hloop
  have hstart : repeatPushStacks S src dst xs 0 k = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work q =>
        by_cases hqs : q = src
        · subst q
          simp [repeatPushStacks_src _ _ _ _ _ _ hne, hsrc]
        · by_cases hqd : q = dst
          · subst q
            simp [repeatPushStacks_dst]
          · simp [repeatPushStacks_of_ne _ _ _ _ _ _ hne q hqs hqd]
  rw [hstart] at hloop
  simpa [repeatPush] using hloop

/-- Build all unary block and fine-board dimensions from the parsed formula
size and clause counters. -/
def prepareLayout : RRoutine :=
  seq (copyWork .clauses .blockRows .scratch)
    (seq (copyWork .size .blockCols .scratch)
      (seq (pushWork .blockCols [WorkSymbol.mark])
        (seq (repeatPush .clauses .fineRows (marks 1344))
          (seq (popOne (.work .fineRows))
            (seq (repeatPush .size .fineCols (marks 1344))
              (seq (pushWork .fineCols (marks 3360))
                (seq (popOne (.work .fineCols))
                  (seq (copyWork .fineRows .counter .scratch)
                    (copyWork .fineCols .counterCopy .scratch)))))))))

/-- Stacks after formula intake, reverse, and all unary layout counters have
been built. -/
def layoutReadyState (src : List Sym) : RStacks
  | .work .formula => src.map symToWork
  | .work .blockRows => marks (countEnds src)
  | .work .blockCols => marks (src.length + 1)
  | .work .fineRows => marks (1344 * countEnds src - 1)
  | .work .fineCols => marks (1344 * (src.length + 1) + 2015)
  | .work .counter => marks (1344 * countEnds src - 1)
  | .work .counterCopy => marks (1344 * (src.length + 1) + 2015)
  | _ => []

theorem cols_dimension_eq (n : ℕ) :
    1344 * (n + 1) + 2015 = 1344 * n + 3359 := by
  rw [Nat.mul_add, Nat.mul_one]

def layoutCost (n m : ℕ) : ℕ :=
  (4 * m + 2) + (4 * n + 2 + (1 + ((3 * m + 1) + (1 +
    ((3 * n + 1) + (1 + (1 + ((4 * (1344 * m - 1) + 2) +
      (4 * (1344 * (n + 1) + 2015) + 2)))))))))

theorem prepareLayout_exits (src : List Sym) :
    prepareLayout.Exits (formulaReadyState src)
      (layoutCost src.length (countEnds src))
      (layoutReadyState src) := by
  let n := src.length
  let m := countEnds src
  let S0 := formulaReadyState src
  let S1 := Function.update S0 (.work .blockRows) (marks m)
  let S2 := Function.update S1 (.work .blockCols) (marks n)
  let S3 := Function.update S2 (.work .blockCols) (marks (n + 1))
  let S4 := Function.update
    (Function.update S3 (.work .clauses) [])
    (.work .fineRows) (marks (1344 * m))
  let S5 := Function.update S4 (.work .fineRows) (marks (1344 * m - 1))
  let S6 := Function.update
    (Function.update S5 (.work .size) [])
    (.work .fineCols) (marks (1344 * n))
  let S7 := Function.update S6 (.work .fineCols) (marks (1344 * n + 3360))
  let S8 := Function.update S7 (.work .fineCols) (marks (1344 * n + 3359))
  let S9 := Function.update S8 (.work .counter) (marks (1344 * m - 1))
  let S10 := Function.update S9 (.work .counterCopy) (marks (1344 * n + 3359))
  have h1 := copyWork_exits .clauses .blockRows .scratch
    (by decide) (by decide) (by decide) S0 (by simp [S0, formulaReadyState])
  have h1' : (copyWork .clauses .blockRows .scratch).Exits S0 (4 * m + 2) S1 := by
    simpa [S1, S0, formulaReadyState, m] using h1
  have h2 := copyWork_exits .size .blockCols .scratch
    (by decide) (by decide) (by decide) S1
    (by simp [S1, S0, formulaReadyState])
  have h2' : (copyWork .size .blockCols .scratch).Exits S1 (4 * n + 2) S2 := by
    simpa [S2, S1, S0, formulaReadyState, n] using h2
  have h3 := pushWork_exits .blockCols [WorkSymbol.mark] S2
  have h3' : (pushWork .blockCols [WorkSymbol.mark]).Exits S2 1 S3 := by
    simpa [S3, S2, S1, S0, formulaReadyState, mark_cons_marks] using h3
  have h4 := repeatPush_exits .clauses .fineRows (by decide) (marks 1344) S3 m
    (by simp [S3, S2, S1, S0, formulaReadyState, m])
  have h4' : (repeatPush .clauses .fineRows (marks 1344)).Exits S3 (3 * m + 1) S4 := by
    simpa [S4, S3, S2, S1, S0, formulaReadyState, repeatPushStacks,
      flatten_replicate_marks, Function.update_of_ne, m] using h4
  have h5 := popOne_exits (Γ := MachineAlphabet) (.work .fineRows) S4
  have h5' : (popOne (.work .fineRows)).Exits S4 1 S5 := by
    simpa [S5, S4] using h5
  have h6 := repeatPush_exits .size .fineCols (by decide) (marks 1344) S5 n
    (by simp [S5, S4, S3, S2, S1, S0, formulaReadyState, n])
  have h6' : (repeatPush .size .fineCols (marks 1344)).Exits S5 (3 * n + 1) S6 := by
    simpa [S6, S5, S4, S3, S2, S1, S0, formulaReadyState, repeatPushStacks,
      flatten_replicate_marks, Function.update_of_ne, n] using h6
  have h7 := pushWork_exits .fineCols (marks 3360) S6
  have h7' : (pushWork .fineCols (marks 3360)).Exits S6 1 S7 := by
    have hmarks : marks 3360 ++ marks (1344 * n) = marks (1344 * n + 3360) := by
      calc
        marks 3360 ++ marks (1344 * n) = marks (3360 + 1344 * n) :=
          (marks_append 3360 (1344 * n)).symm
        _ = marks (1344 * n + 3360) := by rw [Nat.add_comm]
    simpa [S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState, hmarks] using h7
  have h8 := popOne_exits (Γ := MachineAlphabet) (.work .fineCols) S7
  have h8' : (popOne (.work .fineCols)).Exits S7 1 S8 := by
    simpa [S8, S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState] using h8
  have h9 := copyWork_exits .fineRows .counter .scratch
    (by decide) (by decide) (by decide) S8
    (by simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState])
  have h9' : (copyWork .fineRows .counter .scratch).Exits S8
      (4 * (1344 * m - 1) + 2) S9 := by
    have hlen : (marks (1344 * m - 1)).length = 1344 * m - 1 := marks_length _
    simpa [S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState, hlen]
      using h9
  have h10 := copyWork_exits .fineCols .counterCopy .scratch
    (by decide) (by decide) (by decide) S9
    (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState])
  have h10' : (copyWork .fineCols .counterCopy .scratch).Exits S9
      (4 * (1344 * n + 3359) + 2) S10 := by
    simpa [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, formulaReadyState,
      cols_dimension_eq n] using h10
  have hcomb := seq_exits _ _ h1' (seq_exits _ _ h2' (seq_exits _ _ h3'
    (seq_exits _ _ h4' (seq_exits _ _ h5' (seq_exits _ _ h6'
      (seq_exits _ _ h7' (seq_exits _ _ h8' (seq_exits _ _ h9' h10'))))))))
  have hfinal : S10 = layoutReadyState src := by
    funext q
    cases q with
    | input => simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0,
        formulaReadyState, layoutReadyState]
    | output => simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0,
        formulaReadyState, layoutReadyState]
    | work w =>
        cases w <;> simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0,
          formulaReadyState, layoutReadyState, Function.update_of_ne, m, n,
          cols_dimension_eq]
  rw [hfinal] at hcomb
  unfold prepareLayout
  convert hcomb using 1
  · simp only [layoutCost, n, m, cols_dimension_eq]
/-! ## Copying a counter and emitting a Board header -/

theorem counter_ne_rev : WorkName.counter ≠ WorkName.rev := by decide
theorem counterCopy_ne_rev : WorkName.counterCopy ≠ WorkName.rev := by decide
theorem counter_ne_counterCopy : WorkName.counter ≠ WorkName.counterCopy := by decide

/-- A unary work stack of emitted `Token.mark` symbols. -/
def tokenMarks (n : ℕ) : List WorkSymbol :=
  List.replicate n (WorkSymbol.token .mark)

@[simp] theorem tokenMarks_zero : tokenMarks 0 = [] := rfl

@[simp] theorem tokenMarks_succ (n : ℕ) :
    tokenMarks (n + 1) = WorkSymbol.token .mark :: tokenMarks n := rfl

theorem tokenMarks_append (m n : ℕ) :
    tokenMarks (m + n) = tokenMarks m ++ tokenMarks n := by
  simp [tokenMarks]

/-- Stacks after emitting `done` marks while `rem` source marks remain. -/
def emitMarkStacks (S : RStacks) (src : WorkName) (done rem : ℕ) : RStacks :=
  Function.update
    (Function.update S (.work .rev) (tokenMarks done ++ S (.work .rev)))
    (.work src) (marks rem)

theorem emitMarkStacks_rev (S : RStacks) (src : WorkName) (done rem : ℕ) (hsrc : src ≠ .rev) :
    emitMarkStacks S src done rem (.work .rev) = tokenMarks done ++ S (.work .rev) := by
  simp [emitMarkStacks, Function.update_of_ne (work_ne hsrc.symm)]

theorem emitMarkStacks_src (S : RStacks) (src : WorkName) (done rem : ℕ) :
    emitMarkStacks S src done rem (.work src) = marks rem := by
  simp [emitMarkStacks]

theorem emitMarkStacks_of_ne (S : RStacks) (src : WorkName) (done rem : ℕ)
    (_hsrc : src ≠ .rev) (q : WorkName) (hqr : q ≠ .rev) (hqs : q ≠ src) :
    emitMarkStacks S src done rem (.work q) = S (.work q) := by
  simp [emitMarkStacks, Function.update_of_ne (work_ne hqs), Function.update_of_ne (work_ne hqr)]

/-- Emit one `.mark` token (wrapped in `WorkSymbol.token`) for every mark of
the source unary counter, consuming the counter. -/
def emitMarkLoop (src : WorkName) : RRoutine :=
  loop (.work src) (seq (popOne (.work src))
    (pushList (.work .rev) [WorkSymbol.token .mark]))

theorem emitMarkLoop_exits (src : WorkName) (hsrc : src ≠ .rev) (S : RStacks) (k : ℕ)
    (hS : S (.work src) = marks k) :
    (emitMarkLoop src).Exits S (3 * k + 1)
      (emitMarkStacks S src k 0) := by
  have hbody : ∀ i < k,
      (seq (popOne (.work src))
        (pushList (.work .rev) [WorkSymbol.token .mark])).Exits
        (emitMarkStacks S src i (k - i)) 2 (emitMarkStacks S src (i + 1) (k - (i + 1))) := by
    intro i hi
    have hpop := popOne_exits (Γ := MachineAlphabet) (.work src)
      (emitMarkStacks S src i (k - i))
    have hpop' : Function.update (emitMarkStacks S src i (k - i)) (.work src)
        (emitMarkStacks S src i (k - i) (.work src)).tail =
        emitMarkStacks S src i (k - (i + 1)) := by
      funext q
      cases q with
      | input => rfl
      | output => rfl
      | work q =>
          by_cases hqs : q = src
          · subst hqs
            have hsub : k - i = (k - (i + 1)) + 1 := by omega
            rw [Function.update_self, emitMarkStacks_src, emitMarkStacks_src]
            simp [marks, hsub]
          · by_cases hqr : q = .rev
            · subst hqr
              rw [Function.update_of_ne (work_ne hqs), emitMarkStacks_rev _ _ _ _ hsrc,
                emitMarkStacks_rev _ _ _ _ hsrc]
            · rw [Function.update_of_ne (work_ne hqs),
                emitMarkStacks_of_ne _ _ _ _ hsrc q hqr hqs,
                emitMarkStacks_of_ne _ _ _ _ hsrc q hqr hqs]
    rw [hpop'] at hpop
    have hpush := pushList_exits (Γ := MachineAlphabet) (.work .rev)
      [WorkSymbol.token .mark] (emitMarkStacks S src i (k - (i + 1)))
    have hpush' : Function.update (emitMarkStacks S src i (k - (i + 1))) (.work .rev)
        ([WorkSymbol.token .mark] ++
          emitMarkStacks S src i (k - (i + 1)) (.work .rev)) =
        emitMarkStacks S src (i + 1) (k - (i + 1)) := by
      funext q
      cases q with
      | input => rfl
      | output => rfl
      | work q =>
          by_cases hqr : q = .rev
          · subst hqr
            rw [Function.update_self, emitMarkStacks_rev _ _ _ _ hsrc,
              emitMarkStacks_rev _ _ _ _ hsrc]
            rw [tokenMarks_succ, List.cons_append]
            rfl
          · by_cases hqs : q = src
            · subst hqs
              rw [Function.update_of_ne (work_ne hqr), emitMarkStacks_src,
                emitMarkStacks_src]
            · rw [Function.update_of_ne (work_ne hqr),
                emitMarkStacks_of_ne _ _ _ _ hsrc q hqr hqs,
                emitMarkStacks_of_ne _ _ _ _ hsrc q hqr hqs]
    rw [hpush'] at hpush
    exact seq_exits _ _ hpop hpush
  have hloop := loop_exits (Γ := MachineAlphabet) (.work src)
    (seq (popOne (.work src)) (pushList (.work .rev) [WorkSymbol.token .mark]))
    k (fun i => emitMarkStacks S src i (k - i)) (fun _ => 2) hbody
    (fun i hi => by
      intro h
      have hlen := congrArg List.length h
      rw [emitMarkStacks_src] at hlen
      simp [marks] at hlen
      omega)
    (by simp [emitMarkStacks_src])
  have hsteps : loopSteps (fun _ => 2) k = 3 * k + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at hloop
  simp only [Nat.sub_zero, Nat.sub_self] at hloop
  have hstart : emitMarkStacks S src 0 k = S := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work q =>
        by_cases hqr : q = .rev
        · subst hqr
          simp [emitMarkStacks_rev _ _ _ _ hsrc]
        · by_cases hqs : q = src
          · subst hqs
            simp [emitMarkStacks_src, hS]
          · simp [emitMarkStacks_of_ne _ _ _ _ hsrc q hqr hqs]
  rw [hstart] at hloop
  simpa [emitMarkLoop] using hloop

/-- Emit the two unary fields at the head of `Board.encode`, in reverse on
the `.rev` work stack. The source counters are consumed. -/
def emitBoardHeader : RRoutine :=
  seq (emitMarkLoop .counter)
    (seq (pushList (.work .rev) [WorkSymbol.token .separator])
      (seq (emitMarkLoop .counterCopy)
        (pushList (.work .rev) [WorkSymbol.token .separator])))

theorem emitBoardHeader_exits (S : RStacks) (rows cols : ℕ)
    (hrows : S (.work .counter) = marks rows)
    (hcols : S (.work .counterCopy) = marks cols) :
    emitBoardHeader.Exits S (3 * rows + 3 * cols + 4)
      (Function.update
        (Function.update
          (Function.update S (.work .rev)
            ((workTokens (encodeUnary rows ++ encodeUnary cols)).reverse ++ S (.work .rev)))
          (.work .counter) [])
        (.work .counterCopy) []) := by
  have hfirst := emitMarkLoop_exits .counter counter_ne_rev S rows hrows
  let S₁ : RStacks :=
    Function.update
      (Function.update S (.work .rev) (tokenMarks rows ++ S (.work .rev)))
      (.work .counter) []
  have hfirst' : (emitMarkLoop .counter).Exits S (3 * rows + 1) S₁ := by
    simpa [S₁, emitMarkStacks, marks] using hfirst
  let S₂ : RStacks :=
    Function.update S₁ (.work .rev)
      ([WorkSymbol.token .separator] ++ S₁ (.work .rev))
  have hsep1 : (pushList (.work .rev) [WorkSymbol.token .separator]).Exits S₁ 1 S₂ := by
    simpa [S₂] using pushList_exits (Γ := MachineAlphabet) (.work .rev)
      [WorkSymbol.token .separator] S₁
  have hS₂cc : S₂ (.work .counterCopy) = marks cols := by
    simp [S₂, S₁, hcols, 
      ]
  have hsecond := emitMarkLoop_exits .counterCopy counterCopy_ne_rev S₂ cols hS₂cc
  let S₃ : RStacks :=
    Function.update
      (Function.update S₂ (.work .rev) (tokenMarks cols ++ S₂ (.work .rev)))
      (.work .counterCopy) []
  have hsecond' : (emitMarkLoop .counterCopy).Exits S₂ (3 * cols + 1) S₃ := by
    simpa [S₃, emitMarkStacks, marks] using hsecond
  let S₄ : RStacks :=
    Function.update S₃ (.work .rev)
      ([WorkSymbol.token .separator] ++ S₃ (.work .rev))
  have hsep2 : (pushList (.work .rev) [WorkSymbol.token .separator]).Exits S₃ 1 S₄ := by
    simpa [S₄] using pushList_exits (Γ := MachineAlphabet) (.work .rev)
      [WorkSymbol.token .separator] S₃
  have hcomb := seq_exits _ _ hfirst' (seq_exits _ _ hsep1 (seq_exits _ _ hsecond' hsep2))
  have hS₄rev : S₄ (.work .rev) =
      (workTokens (encodeUnary rows ++ encodeUnary cols)).reverse ++ S (.work .rev) := by
    simp [S₄, S₃, S₂, S₁, Function.update_of_ne, workTokens, encodeUnary, tokenMarks,
      List.reverse_append, List.append_assoc, List.map_replicate]
  have hfinal : S₄ =
      Function.update
        (Function.update
          (Function.update S (.work .rev)
            ((workTokens (encodeUnary rows ++ encodeUnary cols)).reverse ++ S (.work .rev)))
          (.work .counter) [])
        (.work .counterCopy) [] := by
    funext q
    cases q with
    | input => rfl
    | output => rfl
    | work w =>
        cases w with
        | rev => exact hS₄rev
        | _ => simp [S₄, S₃, S₂, S₁, Function.update_of_ne]
  unfold emitBoardHeader
  rw [← hfinal]
  convert hcomb using 1
  · omega

/-! ## Assembled intake, layout, and Board-header machine stage -/

/-- Stacks after the formula has been parsed, all unary layout dimensions
built, and the `Board.encode` row/column header emitted in reverse on `.rev`. -/
def headeredState (src : List Sym) : RStacks
  | .work .formula => src.map symToWork
  | .work .blockRows => marks (countEnds src)
  | .work .blockCols => marks (src.length + 1)
  | .work .fineRows => marks (1344 * countEnds src - 1)
  | .work .fineCols => marks (1344 * (src.length + 1) + 2015)
  | .work .rev =>
      (workTokens
        (encodeUnary (1344 * countEnds src - 1) ++
          encodeUnary (1344 * (src.length + 1) + 2015))).reverse
  | _ => []

/-- Intake, reverse, layout construction, and Board-header emission. -/
def formulaHeader : RRoutine :=
  seq (seq intake reverseFormula) (seq prepareLayout emitBoardHeader)

def formulaHeaderCost (n m : ℕ) : ℕ :=
  (5 * n + 1) + (2 * n + 1) + layoutCost n m +
    (3 * (1344 * m - 1) + 3 * (1344 * (n + 1) + 2015) + 4)

theorem formulaHeader_exits (src : List Sym) :
    formulaHeader.Exits (initialStacks src)
      (formulaHeaderCost src.length (countEnds src))
      (headeredState src) := by
  have h1 := intake_exits src
  have h2 := reverseFormula_exits src
  have h3 := prepareLayout_exits src
  let rows := 1344 * countEnds src - 1
  let cols := 1344 * (src.length + 1) + 2015
  have h4 := emitBoardHeader_exits (layoutReadyState src) rows cols
    (by simp [layoutReadyState, rows])
    (by simp [layoutReadyState, cols])
  have h12 := seq_exits _ _ h1 h2
  have h34 := seq_exits _ _ h3 h4
  have hcomb := seq_exits _ _ h12 h34
  have hstate :
      Function.update
        (Function.update
          (Function.update (layoutReadyState src) (.work .rev)
            ((workTokens (encodeUnary rows ++ encodeUnary cols)).reverse ++
              layoutReadyState src (.work .rev)))
          (.work .counter) [])
        (.work .counterCopy) [] =
        headeredState src := by
    funext q
    cases q with
    | input =>
        simp [layoutReadyState, headeredState, rows, cols, Function.update_of_ne]
    | output =>
        simp [layoutReadyState, headeredState, rows, cols, Function.update_of_ne]
    | work w =>
        cases w <;> simp [layoutReadyState, headeredState, rows, cols,
          Function.update_of_ne]
  rw [hstate] at hcomb
  simpa [formulaHeader, formulaHeaderCost, rows, cols, Nat.add_assoc] using hcomb

theorem formulaHeaderCost_le (src : List Sym) :
    formulaHeaderCost src.length (countEnds src) ≤
      100000 * (src.length + 1) ^ 2 := by
  have hm : countEnds src ≤ src.length := countEnds_le_length src
  have hlin : formulaHeaderCost src.length (countEnds src) ≤
      100000 * (src.length + 1) := by
    unfold formulaHeaderCost layoutCost
    omega
  have hsq : src.length + 1 ≤ (src.length + 1) ^ 2 := by
    nlinarith [Nat.zero_le src.length]
  exact hlin.trans (Nat.mul_le_mul_left 100000 hsq)

/-! ## Final output transfer -/

/-- Move the reverse-encoded output from `.rev` to the canonical `.output`
stack, reversing it to its final order. -/
def finalizeOutput : RRoutine :=
  moveAll (.work .rev) .output tokenOfWork .covered

theorem finalizeOutput_exits (S : RStacks) (tokens : List Token)
    (hrev : S (.work .rev) = (workTokens tokens).reverse) :
    finalizeOutput.Exits S (2 * tokens.length + 1)
      (Function.update
        (Function.update S (.work .rev) [])
        .output (tokens ++ S .output)) := by
  have h := moveAll_exits (Γ := MachineAlphabet) (.work .rev) .output
    (by decide : MachineStack.work .rev ≠ .output) tokenOfWork .covered S
  rw [hrev] at h
  have hmap : (((workTokens tokens).reverse).map tokenOfWork).reverse = tokens :=
    map_tokenOfWork_reverse_workTokens tokens
  rw [hmap] at h
  have hlen : ((workTokens tokens).reverse).length = tokens.length := by
    simp [workTokens]
  rw [hlen] at h
  exact h

/-! ## Cell-stage certificate and full routine assembly -/

/-- The state immediately after the cell emitter: the encoded board is on
`.rev` in reverse order, and every other stack is empty. -/
def emittedState (family : ScanBlockFamily) (formula : Formula ℕ) : RStacks
  | .work .rev => (workTokens (formulaToBoard family formula).encode).reverse
  | _ => []

/-- The canonical halting state holding an encoded token list on `.output`. -/
def outputTokensState (tokens : List Token) : RStacks
  | .output => tokens
  | _ => []

/-- The canonical halting state holding only the encoded board on `.output`. -/
def outputBoardState (board : Board) : RStacks :=
  outputTokensState board.encode

/-- The remaining cell-emission stage, packaged as an exact-run certificate
with a polynomial time bound. Instantiating this structure is the sole
remaining transducer obligation. -/
structure CellEmitterCertificate (family : ScanBlockFamily) where
  routine : RRoutine
  bound : Polynomial ℕ
  steps : Formula ℕ → ℕ
  exits : ∀ formula : Formula ℕ,
    routine.Exits (headeredState (encode formula)) (steps formula)
      (emittedState family formula)
  steps_le : ∀ formula : Formula ℕ,
    steps formula ≤ bound.eval (encode formula).length

/-- Compose intake, header emission, a certified cell emitter, and the final
output transfer. -/
def formulaTransducer (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) : RRoutine :=
  seq formulaHeader (seq certificate.routine finalizeOutput)

theorem formulaTransducer_exits (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) (formula : Formula ℕ) :
    (formulaTransducer family certificate).Exits (initialStacks (encode formula))
      (formulaHeaderCost (encode formula).length (countEnds (encode formula)) +
        (certificate.steps formula +
          (2 * (formulaToBoard family formula).encode.length + 1)))
      (outputBoardState (formulaToBoard family formula)) := by
  have h1 := formulaHeader_exits (encode formula)
  have h2 := certificate.exits formula
  have h3 := finalizeOutput_exits (emittedState family formula)
    (formulaToBoard family formula).encode (by rfl)
  have h23 := seq_exits _ _ h2 h3
  have h123 := seq_exits _ _ h1 h23
  have hfinal :
      Function.update
        (Function.update (emittedState family formula) (.work .rev) [])
        .output ((formulaToBoard family formula).encode ++
          emittedState family formula .output) =
        outputBoardState (formulaToBoard family formula) := by
    funext q
    cases q with
    | input => simp [outputBoardState, outputTokensState, emittedState]
    | output => simp [outputBoardState, outputTokensState, emittedState]
    | work w =>
        cases w <;> simp [outputBoardState, outputTokensState, emittedState, Function.update_of_ne]
  rw [hfinal] at h123
  simpa [formulaTransducer, Nat.add_assoc] using h123

noncomputable def formulaTransducerMachine (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) : Turing.FinTM2 :=
  Routines.toMachine (formulaTransducer family certificate) .input .output

noncomputable def formulaTransducerInputAlphabet (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) :
    (formulaTransducerMachine family certificate).Γ
        (formulaTransducerMachine family certificate).k₀ ≃
      encodedUnarySAT.encoding.Γ :=
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def formulaTransducerOutputAlphabet (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) :
    (formulaTransducerMachine family certificate).Γ
        (formulaTransducerMachine family certificate).k₁ ≃
      Board.finEncoding.Γ :=
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem initList_formulaTransducerMachine_stk (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) (input : List Sym) :
    (Turing.initList (formulaTransducerMachine family certificate) input).stk =
      initialStacks input := by
  funext k
  cases k with
  | input =>
      simp [Turing.initList, formulaTransducerMachine, Routines.toMachine, initialStacks]
  | output =>
      simp [Turing.initList, formulaTransducerMachine, Routines.toMachine, initialStacks]
  | work w =>
      simp [Turing.initList, formulaTransducerMachine, Routines.toMachine, initialStacks]

theorem haltList_formulaTransducerMachine_stk (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) (output : List Token) :
    (Turing.haltList (formulaTransducerMachine family certificate) output).stk =
      outputTokensState output := by
  funext k
  cases k with
  | input =>
      simp [Turing.haltList, formulaTransducerMachine, Routines.toMachine,
        outputTokensState]
  | output =>
      simp [Turing.haltList, formulaTransducerMachine, Routines.toMachine,
        outputTokensState]
  | work w =>
      simp [Turing.haltList, formulaTransducerMachine, Routines.toMachine,
        outputTokensState]

noncomputable def formulaTransducerComputable (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) :
    TM2ComputableInPolyTime encodedUnarySAT.encoding Board.finEncoding
      (formulaToBoard family) where
  tm := formulaTransducerMachine family certificate
  inputAlphabet := formulaTransducerInputAlphabet family certificate
  outputAlphabet := formulaTransducerOutputAlphabet family certificate
  time := Polynomial.C 200000000 * (Polynomial.X + 1) ^ 2 + certificate.bound
  outputsFun := by
    intro formula
    let src := encode formula
    let board := formulaToBoard family formula
    let L := src.length
    let D := L + 1
    let T := formulaHeaderCost L (countEnds src) +
      (certificate.steps formula + (2 * board.encode.length + 1))
    have hexit := formulaTransducer_exits family certificate formula
    have hCanonical :
        (formulaTransducer family certificate).Exits
          (Turing.initList (formulaTransducerMachine family certificate) src).stk T
          (Turing.haltList (formulaTransducerMachine family certificate)
            board.encode).stk := by
      rw [initList_formulaTransducerMachine_stk,
        haltList_formulaTransducerMachine_stk]
      simpa [src, board, L, T, outputBoardState] using hexit
    have hTo := Routines.toMachine_outputsInTime (formulaTransducer family certificate)
      .input .output src board.encode T (by
        simpa [formulaTransducerMachine] using hCanonical)
    have hRun :
        Turing.TM2OutputsInTime (formulaTransducerMachine family certificate)
          src (some board.encode) T := by
      simpa [formulaTransducerMachine] using hTo
    have hRunMapped :
        Turing.TM2OutputsInTime (formulaTransducerMachine family certificate)
          (List.map (formulaTransducerInputAlphabet family certificate).invFun
            (encodedUnarySAT.encoding.encode formula))
          (some (List.map (formulaTransducerOutputAlphabet family certificate).invFun
            (Board.finEncoding.encode board))) T := by
      simpa [src, board, formulaTransducerInputAlphabet, formulaTransducerOutputAlphabet,
        encodedUnarySAT, Board.finEncoding, CNF.Unary.finEncoding, List.map_id] using hRun
    have hh : formulaHeaderCost L (countEnds src) ≤ 100000 * D ^ 2 := by
      simpa [src, L, D] using formulaHeaderCost_le src
    have hs : certificate.steps formula ≤ certificate.bound.eval L := by
      simpa [src, L] using certificate.steps_le formula
    have hl : board.encode.length ≤ 50000000 * D ^ 2 := by
      simpa [board, src, L, D] using formulaToBoard_encode_length_le family formula
    have h2l : 2 * board.encode.length + 1 ≤ 100000001 * D ^ 2 := by
      have hD1 : 1 ≤ D := by omega
      have hD2 : 1 ≤ D ^ 2 := by nlinarith
      nlinarith
    have hT : T ≤ 200000000 * D ^ 2 + certificate.bound.eval L := by
      dsimp [T]
      nlinarith
    have hEval :
        Polynomial.eval (encodedUnarySAT.encoding.encode formula).length
          (Polynomial.C 200000000 * (Polynomial.X + 1) ^ 2 +
            certificate.bound) =
          200000000 * D ^ 2 + certificate.bound.eval L := by
      change Polynomial.eval (encode formula).length
        (Polynomial.C 200000000 * (Polynomial.X + 1) ^ 2 + certificate.bound) =
          200000000 * D ^ 2 + certificate.bound.eval L
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, D, L, src]
    rw [hEval]
    exact ⟨hRunMapped.toEvalsTo, hRunMapped.steps_le_m.trans hT⟩

/-! ## Reduction interface and exact remaining obligation -/

/-- A machine computing the concrete formula-to-board map for a fixed
certified scan-block family. -/
structure ReductionMachineWitness (family : ScanBlockFamily) where
  computable :
    TM2ComputableInPolyTime encodedUnarySAT.encoding Board.finEncoding
      (formulaToBoard family)

/-- A certificate for the cell stage gives a full reduction-machine witness
for the fixed scan-block family. -/
noncomputable def witnessOfCellCertificate (family : ScanBlockFamily)
    (certificate : CellEmitterCertificate family) :
    ReductionMachineWitness family :=
  { computable := formulaTransducerComputable family certificate }

/-- A poly-time machine witness plus semantic correctness yields the required
polynomial-time many-one reduction to Minesweeper consistency. -/
noncomputable def reductionOfWitness (family : ScanBlockFamily)
    (witness : ReductionMachineWitness family)
    (correct : ∀ formula : Formula ℕ,
      SAT formula ↔ (formulaToBoard family formula).Consistent) :
    encodedUnarySAT.PolytimeReducesTo minesweeperConsistency :=
  { map := formulaToBoard family
    correct := correct
    polytime := ⟨witness.computable⟩ }

end MinesweeperReductionMachine
