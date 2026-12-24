import Statement.Complexity

/-!
# Minesweeper consistency

A finite rectangular partial board consists of `rows` rows and `cols` columns.
Each cell is either covered (and may contain a mine) or revealed with a clue
in `{0, …, 8}`.  A board is consistent if some assignment of mines to covered
cells makes every revealed clue equal to the number of adjacent mines,
including diagonal adjacency.
-/

namespace MinesweeperStatement

open LeanNPHardness

/-- State of one cell of a partial Minesweeper board. -/
inductive Cell
  | covered
  | clue (number : Fin 9)
  deriving DecidableEq, Repr

/-- A rectangular partial board stored row-major. -/
structure Board where
  rows : ℕ
  cols : ℕ
  cells : List Cell
  deriving DecidableEq, Repr

namespace Board

/-- The cell at zero-based coordinates `(row, col)`; out-of-range access is
treated as covered. -/
def getCell (b : Board) (row col : ℕ) : Cell :=
  if row < b.rows ∧ col < b.cols then
    b.cells.getD (row * b.cols + col) .covered
  else
    .covered

/-- Whether two board coordinates are adjacent in the king-move sense
(orthogonally or diagonally). -/
def Adjacent (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧
    (a.2 = b.2 ∨ a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧
    a ≠ b

/-- The color of the cell at zero-based index `idx` under a mine list. -/
def hasMine (mines : List Bool) (idx : ℕ) : Bool :=
  mines.getD idx false

/-- Number of adjacent cells containing a mine. -/
def adjacentMines (b : Board) (mines : List Bool) (row col : ℕ) : ℕ :=
  let neighborCoord (x offset : ℕ) : Option ℕ :=
    if offset = 0 then
      if x = 0 then none else some (x - 1)
    else if offset = 1 then
      some x
    else
      some (x + 1)
  ((Finset.range 3).product (Finset.range 3)).sum fun offset =>
    match neighborCoord row offset.1, neighborCoord col offset.2 with
    | some nr, some nc =>
        if offset ≠ (1, 1) ∧ nr < b.rows ∧ nc < b.cols ∧
            hasMine mines (nr * b.cols + nc) then 1 else 0
    | _, _ => 0

/-- A mine assignment is consistent when clue cells are not mines and every
revealed clue matches its adjacent mine count. -/
def AssignmentConsistent (b : Board) (mines : List Bool) : Prop :=
  mines.length = b.cells.length ∧
    ∀ idx (h : idx < b.cells.length),
      match b.cells[idx] with
      | .covered => True
      | .clue k =>
          hasMine mines idx = false ∧
            adjacentMines b mines (idx / b.cols) (idx % b.cols) = k.val

/-- The Minesweeper consistency predicate. -/
def Consistent (b : Board) : Prop :=
  b.cells.length = b.rows * b.cols ∧
    ∃ mines : List Bool, b.AssignmentConsistent mines

end Board

/-- Token alphabet for canonical finite encodings of boards. -/
inductive Token
  | mark
  | separator
  | covered
  | clue (number : Fin 9)
  deriving DecidableEq, Fintype, Repr

/-- Unary natural-number prefix terminated by a separator. -/
def encodeUnary (n : ℕ) : List Token :=
  List.replicate n .mark ++ [.separator]

/-- Canonical encoding: unary row count, unary column count, then the
row-major cell list. -/
def Board.encode (b : Board) : List Token :=
  encodeUnary b.rows ++ encodeUnary b.cols ++
    b.cells.map fun
      | .covered => Token.covered
      | .clue k => Token.clue k

/-- Drop the non-separator prefix of a unary field, returning its length and
the remaining tokens. -/
def takeUnary : List Token → Option (ℕ × List Token)
  | [] => none
  | .separator :: rest => some (0, rest)
  | .mark :: rest =>
      match takeUnary rest with
      | none => none
      | some (n, tail) => some (n + 1, tail)
  | _ :: _ => none

/-- Decode row and column fields and a full row-major cell list. -/
def decodeBoard (tokens : List Token) : Option Board :=
  match takeUnary tokens with
  | none => none
  | some (rows, rest) =>
      match takeUnary rest with
      | none => none
      | some (cols, cellTokens) =>
          let cells? := cellTokens.mapM fun
            | .covered => some Cell.covered
            | .clue k => some (Cell.clue k)
            | _ => none
          match cells? with
          | none => none
          | some cells => some { rows := rows, cols := cols, cells := cells }

@[simp] theorem takeUnary_encodeUnary (n : ℕ) (rest : List Token) :
    takeUnary (encodeUnary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [encodeUnary, takeUnary]
  | succ n ih =>
      have h : encodeUnary (n + 1) ++ rest = Token.mark :: (encodeUnary n ++ rest) := by
        simp [encodeUnary, List.replicate_succ, List.append_assoc]
      rw [h, takeUnary, ih]

theorem mapM_cellTokens (cells : List Cell) :
    (cells.map (fun c =>
      match c with
      | .covered => Token.covered
      | .clue k => Token.clue k)).mapM (fun
        | .covered => some Cell.covered
        | .clue k => some (Cell.clue k)
        | _ => none) = some cells := by
  induction cells with
  | nil => rfl
  | cons c cells ih => cases c <;> simp [ih]

@[simp] theorem decodeBoard_encode (b : Board) :
    decodeBoard b.encode = some b := by
  cases b with
  | mk rows cols cells =>
      simp only [Board.encode, List.append_assoc, takeUnary_encodeUnary, decodeBoard]
      rw [mapM_cellTokens]

/-- Canonical finite encoding of partial boards. -/
def Board.finEncoding : FinEncoding Board where
  Γ := Token
  encode := Board.encode
  decode := decodeBoard
  decode_encode := decodeBoard_encode
  ΓFin := inferInstance

/-- The Minesweeper consistency decision problem. -/
def minesweeperConsistency : EncodedLanguage Board where
  encoding := Board.finEncoding
  accepts := Board.Consistent

end MinesweeperStatement
