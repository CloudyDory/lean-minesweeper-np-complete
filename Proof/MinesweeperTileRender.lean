import Proof.MinesweeperGrid
import Proof.MinesweeperReduction

/-!
# Rendering a coarse Minesweeper grid as a concrete board

Every coarse tile is expanded to its `7 × 7` vanilla Minesweeper block, and
neighbouring blocks are separated by one row or column of revealed gap clues.
This file supplies the purely combinatorial renderer.  The semantic theorem
that consistency of the rendered board is equivalent to satisfiability of the
coarse port constraints is proved separately.
-/

namespace LeanNPHardness.MinesweeperRender

open MinesweeperStatement
open MinesweeperGrid

/-- Read a `7 × 7` board at `(r,c)`, defaulting to covered out of range. -/
def get7 (b : Board) (r c : ℕ) : Cell :=
  b.cells.getD (r * 7 + c) .covered

/-- Clockwise rotation of a `7 × 7` tile: output `(r,c)` is input `(6-c,r)`. -/
def rotateCW (b : Board) : Board :=
  { rows := 7
    cols := 7
    cells := List.ofFn fun i : Fin 49 =>
      get7 b (6 - i.val % 7) (i.val / 7) }

def rotateCW2 (b : Board) : Board := rotateCW (rotateCW b)

def rotateCW3 (b : Board) : Board := rotateCW (rotateCW2 b)

/-- Rotate a row-major Boolean mine assignment clockwise in tandem with
`rotateCW`. -/
def rotateMinesCW (mines : List Bool) : List Bool :=
  List.ofFn fun i : Fin 49 =>
    mines.getD ((6 - i.val % 7) * 7 + i.val / 7) false

@[simp] theorem rotateMinesCW_length (mines : List Bool) :
    (rotateMinesCW mines).length = 49 := by
  simp [rotateMinesCW]

/-- A deliberately inconsistent `7 × 7` board: the top-left corner has clue
4 but only three neighbours.  It is used for the non-existent diagonal turn
orientations `.turn d d`. -/
def impossible7 : Board :=
  { rows := 7, cols := 7,
    cells := Cell.clue ⟨4, by decide⟩ :: List.replicate 48 Cell.covered }

theorem impossible7_inconsistent (mines : List Bool) :
    ¬ impossible7.AssignmentConsistent mines := by
  intro h
  have hc := h.2 0 (by decide)
  simp [impossible7, Board.hasMine, Board.adjacentMines,
    Finset.sum_product, Finset.sum_range_succ] at hc
  have b1 : (if mines[1]?.getD false = true then (1 : ℕ) else 0) ≤ 1 := by
    split_ifs <;> decide
  have b7 : (if mines[7]?.getD false = true then (1 : ℕ) else 0) ≤ 1 := by
    split_ifs <;> decide
  have b8 : (if mines[8]?.getD false = true then (1 : ℕ) else 0) ≤ 1 := by
    split_ifs <;> decide
  omega

/-- The concrete orientation of an abstract tile used by the grid compiler. -/
def tileBoard : Tile → Board
  | .empty => emptyTile
  | .terminal .right => terminalTile
  | .terminal .bottom => rotateCW terminalTile
  | .terminal .left => rotateCW2 terminalTile
  | .terminal .top => rotateCW3 terminalTile
  | .straight .horizontal => straightTile
  | .straight .vertical => rotateCW straightTile
  | .turn .top .left => turnTile
  | .turn .top .right => rotateCW turnTile
  | .turn .left .top => turnTile
  | .turn .right .top => rotateCW turnTile
  | .turn .right .bottom => rotateCW2 turnTile
  | .turn .bottom .right => rotateCW2 turnTile
  | .turn .bottom .left => rotateCW3 turnTile
  | .turn .left .bottom => rotateCW3 turnTile
  | .turn .top .bottom => rotateCW straightTile
  | .turn .bottom .top => rotateCW straightTile
  | .turn .left .right => straightTile
  | .turn .right .left => straightTile
  | .turn _ _ => impossible7
  | .split => splitTile
  | .clause .bottom => clauseTile
  | .clause .left => rotateCW clauseTile
  | .clause .top => rotateCW2 clauseTile
  | .clause .right => rotateCW3 clauseTile

/-- Coarse position of a fine coordinate, if it lies inside a tile. -/
def coarsePosition (r c : ℕ) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if _hr : r % 8 < 7 ∧ c % 8 < 7 then
    some ((r / 8, c / 8), (r % 8, c % 8))
  else none

/-- Direction of a position on the boundary of a `7 × 7` tile. -/
def boundaryDir? (dr dc : ℕ) : Option Dir :=
  if dr = 3 ∧ dc = 0 then some .left
  else if dr = 3 ∧ dc = 6 then some .right
  else if dc = 3 ∧ dr = 0 then some .top
  else if dc = 3 ∧ dr = 6 then some .bottom
  else none

/-- Whether a local `(dr,dc)` within a tile is on its outer frame. -/
def isBoundaryCell (dr dc : ℕ) : Bool :=
  decide (dr = 0 ∨ dr = 6 ∨ dc = 0 ∨ dc = 6)

/-- Neighbour offsets in the king-move neighborhood, including the center. -/
def neighborOffsets : List (Int × Int) :=
  [(-1, -1), (-1, 0), (-1, 1),
   (0, -1), (0, 1),
   (1, -1), (1, 0), (1, 1)]

def addOffset (r c : ℕ) (off : Int × Int) : Option (ℕ × ℕ) :=
  let rr := Int.ofNat r + off.1
  let cc := Int.ofNat c + off.2
  if _h : 0 ≤ rr ∧ 0 ≤ cc then
    some (rr.toNat, cc.toNat)
  else none

/-- Information about a neighbouring coarse tile cell seen from a gap:
`none` if the neighbour is itself a gap or outside the board, `some
(isFixedMine, isActivePort)` otherwise. -/
def neighborTileInfo {rows cols : ℕ} (grid : Grid rows cols) (nr nc : ℕ) :
    Option (Bool × Bool) :=
  match coarsePosition nr nc with
  | none => none
  | some ((tr, tc), (dr, dc)) =>
      if ht : tr < rows ∧ tc < cols then
        let t := grid.tile ⟨tr, ht.1⟩ ⟨tc, ht.2⟩
        if _hb : isBoundaryCell dr dc = true then
          match boundaryDir? dr dc with
          | none => some (true, false)
          | some dir =>
              let active := t.active dir = true
              some (!active, active)
        else none
      else none

/-- For a gap cell `(r,c)`, count adjacent inactive boundary mines and active
ports of the neighbouring coarse tiles. -/
def gapCounts {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) :
    (ℕ × ℕ) :=
  neighborOffsets.foldl
    (fun acc off =>
      match addOffset r c off with
      | none => acc
      | some (nr, nc) =>
          match neighborTileInfo grid nr nc with
          | none => acc
          | some (fixed, active) =>
              (acc.1 + (if fixed then 1 else 0),
               acc.2 + (if active then 1 else 0)))
    (0, 0)

def gluePairValue (a b : Bool) : ℕ :=
  if a && b then 5
  else if a || b then 7
  else 6

/-- The raw clue value assigned to a gap cell.  Away from the two-cell active
band it is a fixed count of four or six adjacent frame mines.  In the active
band it is `5` for two active complementary ports, `6` when both ports are
inactive (hence fixed mines), and the impossible count `7` for a mismatched
interface.  Intersections of a gap row and gap column have value `4`. -/
def gapClueNat {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) : ℕ :=
  let lr := r % 8
  let lc := c % 8
  if lr = 7 ∧ lc = 7 then 4
  else if lr = 7 then
    if lc = 0 ∨ lc = 6 then 4
    else if lc = 1 ∨ lc = 5 then 6
    else
      let i := r / 8
      let j := c / 8
      if h : i < rows ∧ i + 1 < rows ∧ j < cols then
        gluePairValue
          ((grid.tile ⟨i, h.1⟩ ⟨j, h.2.2⟩).active Dir.bottom)
          ((grid.tile ⟨i + 1, h.2.1⟩ ⟨j, h.2.2⟩).active Dir.top)
      else 0
  else if lc = 7 then
    if lr = 0 ∨ lr = 6 then 4
    else if lr = 1 ∨ lr = 5 then 6
    else
      let i := r / 8
      let j := c / 8
      if h : i < rows ∧ j < cols ∧ j + 1 < cols then
        gluePairValue
          ((grid.tile ⟨i, h.1⟩ ⟨j, h.2.1⟩).active Dir.right)
          ((grid.tile ⟨i, h.1⟩ ⟨j + 1, h.2.2⟩).active Dir.left)
      else 0
  else 0

/-- A fine cell of the rendered board. -/
def fineCell {rows cols : ℕ} (grid : Grid rows cols) (r c : ℕ) : Cell :=
  match coarsePosition r c with
  | some ((tr, tc), (dr, dc)) =>
      if ht : tr < rows ∧ tc < cols then
        let t := tileBoard (grid.tile ⟨tr, ht.1⟩ ⟨tc, ht.2⟩)
        get7 t dr dc
      else .covered
  | none =>
      .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩

/-- The concrete fine board for a coarse grid.  For positive dimensions it has
`8 * rows - 1` rows and `8 * cols - 1` columns, with stride `8` between tile
origins. -/
def renderGrid {rows cols : ℕ} (grid : Grid rows cols) : Board :=
  { rows := 8 * rows - 1
    cols := 8 * cols - 1
    cells :=
      List.ofFn fun i : Fin ((8 * rows - 1) * (8 * cols - 1)) =>
        fineCell grid (i.val / (8 * cols - 1)) (i.val % (8 * cols - 1)) }

@[simp] theorem renderGrid_cells_length {rows cols : ℕ} (grid : Grid rows cols) :
    (renderGrid grid).cells.length = (renderGrid grid).rows * (renderGrid grid).cols := by
  simp [renderGrid]

@[simp] theorem renderGrid_cells_getD {rows cols : ℕ} (grid : Grid rows cols)
    {idx : ℕ} (hidx : idx < (renderGrid grid).cells.length) :
    (renderGrid grid).cells.getD idx .covered =
      fineCell grid (idx / (8 * cols - 1)) (idx % (8 * cols - 1)) := by
  have hidx' : idx < (8 * rows - 1) * (8 * cols - 1) := by
    simpa [renderGrid] using hidx
  rw [List.getD_eq_getElem?_getD]
  simp only [renderGrid, List.getElem?_ofFn, dite_eq_left hidx']
  rfl

end LeanNPHardness.MinesweeperRender
