import Statement.Minesweeper

namespace MinesweeperStatement

open Board

private theorem adjacentMines_one_by_one_zero (b : Board) (mines : List Bool)
    (hrows : b.rows = 1) (hcols : b.cols = 1) :
    b.adjacentMines mines 0 0 = 0 := by
  simp [Board.adjacentMines, Board.hasMine, hrows, hcols, Finset.sum_product,
    Finset.sum_range_succ]

/-- The empty `0 × 0` board is consistent. -/
theorem empty_board_consistent :
    Board.Consistent { rows := 0, cols := 0, cells := [] } := by
  refine ⟨by simp, [], by simp [Board.AssignmentConsistent]⟩

/-- A `1 × 1` board with a single covered cell is consistent. -/
theorem single_covered_consistent :
    Board.Consistent { rows := 1, cols := 1, cells := [.covered] } := by
  refine ⟨by simp, [false], ?_⟩
  simp [Board.AssignmentConsistent]

/-- A `1 × 1` revealed zero is consistent. -/
theorem single_zero_consistent :
    Board.Consistent { rows := 1, cols := 1, cells := [.clue 0] } := by
  refine ⟨by simp, [false], ?_⟩
  refine ⟨by simp, ?_⟩
  intro idx hidx
  have hidx0 : idx = 0 := by simp at hidx; omega
  subst hidx0
  refine ⟨by simp [Board.hasMine], ?_⟩
  exact adjacentMines_one_by_one_zero _ _ rfl rfl

/-- A `1 × 1` revealed one is inconsistent because it has no neighbors. -/
theorem single_one_inconsistent :
    ¬ Board.Consistent { rows := 1, cols := 1, cells := [.clue 1] } := by
  rintro ⟨hform, mines, hassignment⟩
  have hlen : mines.length = 1 := by
    simpa using hassignment.1
  have hclue := hassignment.2 0 (by simp)
  have hzero : ({ rows := 1, cols := 1, cells := [.clue 1] } : Board).adjacentMines mines 0 0 = 0 := by
    exact adjacentMines_one_by_one_zero _ _ rfl rfl
  simp [Board.hasMine] at hclue
  omega

end MinesweeperStatement
