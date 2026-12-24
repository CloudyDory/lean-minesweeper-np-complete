import Proof.MinesweeperTileRender
import Mathlib.Tactic.IntervalCases

/-!
# Rotational symmetry of `7 × 7` Minesweeper tiles

The renderer uses clockwise rotations of the six base `7 × 7` tiles.  Every
base tile has all clues in interior rows and columns `1..5`.  This file proves
that rotating board cells and row-major mines together preserves
`Board.adjacentMines` and `Board.AssignmentConsistent` for such boards.
-/

namespace LeanNPHardness.MinesweeperRender

open MinesweeperStatement
open MinesweeperGrid

private lemma div7_mul_add (a r : ℕ) (hr : r < 7) : (a * 7 + r) / 7 = a := by
  rw [show a * 7 + r = 7 * a + r by omega]
  rw [Nat.mul_add_div (m := 7) (by decide) a r,
    Nat.div_eq_of_lt hr, Nat.add_zero]

private lemma mod7_mul_add (a r : ℕ) (hr : r < 7) : (a * 7 + r) % 7 = r :=
  Nat.mul_add_mod_of_lt hr

lemma rotIndex_lt {idx : ℕ} (hidx : idx < 49) :
    (6 - idx % 7) * 7 + idx / 7 < 49 := by
  have hdiv : idx / 7 < 7 := by
    have := Nat.div_lt_iff_lt_mul (k := 7) (x := idx) (y := 7) (by decide)
    exact this.2 (by omega)
  have hmod : idx % 7 < 7 := Nat.mod_lt idx (by decide)
  omega

private lemma idx_div_lt {idx : ℕ} (hidx : idx < 49) : idx / 7 < 7 := by
  have := Nat.div_lt_iff_lt_mul (k := 7) (x := idx) (y := 7) (by decide)
  exact this.2 (by omega)

private lemma idx_mod_lt (idx : ℕ) : idx % 7 < 7 :=
  Nat.mod_lt idx (by decide)

@[simp] theorem rotateMinesCW_getD_general (mines : List Bool) {idx : ℕ}
    (hidx : idx < 49) :
    (rotateMinesCW mines).getD idx false =
      mines.getD ((6 - idx % 7) * 7 + idx / 7) false := by
  rw [List.getD_eq_getElem?_getD]
  simp only [rotateMinesCW, List.getElem?_ofFn, dite_eq_left hidx]
  rfl

theorem rotateMinesCW_getD (mines : List Bool) {r c : ℕ}
    (hr : r < 7) (hc : c < 7) :
    (rotateMinesCW mines).getD (r * 7 + c) false =
      mines.getD ((6 - c) * 7 + r) false := by
  have hidx : r * 7 + c < 49 := by omega
  rw [rotateMinesCW_getD_general mines hidx, mod7_mul_add r c hc, div7_mul_add r c hc]

@[simp] theorem rotateCW_cells_getD_general (b : Board) {idx : ℕ}
    (hidx : idx < 49) :
    (rotateCW b).cells.getD idx .covered =
      b.cells.getD ((6 - idx % 7) * 7 + idx / 7) .covered := by
  rw [List.getD_eq_getElem?_getD]
  simp only [rotateCW, List.getElem?_ofFn, dite_eq_left hidx, get7]
  rfl

theorem rotateCW_cells_getD (b : Board) {r c : ℕ}
    (hr : r < 7) (hc : c < 7) :
    (rotateCW b).cells.getD (r * 7 + c) .covered =
      b.cells.getD ((6 - c) * 7 + r) .covered := by
  have hidx : r * 7 + c < 49 := by omega
  rw [rotateCW_cells_getD_general b hidx, mod7_mul_add r c hc, div7_mul_add r c hc]

private lemma bit_rotateMinesCW (mines : List Bool) {idx : ℕ} (hidx : idx < 49) :
    bit (rotateMinesCW mines) idx =
      bit mines ((6 - idx % 7) * 7 + idx / 7) := by
  unfold bit
  rw [rotateMinesCW_getD_general mines hidx]

private lemma localCount_rotateCW_interior (mines : List Bool) {r c : ℕ}
    (hr0 : 0 < r) (hr : r < 6) (hc0 : 0 < c) (hc : c < 6) :
    localCount (rotateMinesCW mines) r c = localCount mines (6 - c) r := by
  have hr0' : 0 < 6 - c := by omega
  have hr' : 6 - c < 6 := by omega
  rw [localCount_interior_bits (rotateMinesCW mines) hr0 hr hc0 hc]
  rw [localCount_interior_bits mines hr0' hr' hr0 hr]
  have h1 : bit (rotateMinesCW mines) ((r - 1) * 7 + (c - 1)) =
      bit mines ((7 - c) * 7 + (r - 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r - 1) (c - 1) (by omega), mod7_mul_add (r - 1) (c - 1) (by omega)]
    omega
  have h2 : bit (rotateMinesCW mines) ((r - 1) * 7 + c) =
      bit mines ((6 - c) * 7 + (r - 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r - 1) c (by omega), mod7_mul_add (r - 1) c (by omega)]
  have h3 : bit (rotateMinesCW mines) ((r - 1) * 7 + (c + 1)) =
      bit mines ((6 - c - 1) * 7 + (r - 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r - 1) (c + 1) (by omega),
      mod7_mul_add (r - 1) (c + 1) (by omega)]
    omega
  have h4 : bit (rotateMinesCW mines) (r * 7 + (c - 1)) =
      bit mines ((7 - c) * 7 + r) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add r (c - 1) (by omega), mod7_mul_add r (c - 1) (by omega)]
    omega
  have h5 : bit (rotateMinesCW mines) (r * 7 + (c + 1)) =
      bit mines ((6 - c - 1) * 7 + r) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add r (c + 1) (by omega), mod7_mul_add r (c + 1) (by omega)]
    omega
  have h6 : bit (rotateMinesCW mines) ((r + 1) * 7 + (c - 1)) =
      bit mines ((7 - c) * 7 + (r + 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r + 1) (c - 1) (by omega),
      mod7_mul_add (r + 1) (c - 1) (by omega)]
    omega
  have h7 : bit (rotateMinesCW mines) ((r + 1) * 7 + c) =
      bit mines ((6 - c) * 7 + (r + 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r + 1) c (by omega), mod7_mul_add (r + 1) c (by omega)]
  have h8 : bit (rotateMinesCW mines) ((r + 1) * 7 + (c + 1)) =
      bit mines ((6 - c - 1) * 7 + (r + 1)) := by
    rw [bit_rotateMinesCW mines (by omega)]
    congr 1
    rw [div7_mul_add (r + 1) (c + 1) (by omega),
      mod7_mul_add (r + 1) (c + 1) (by omega)]
    omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have h7c : 7 - c = 1 + (6 - c) := by omega
  rw [h7c]
  ac_rfl

theorem adjacentMines_rotateCW (b : Board) (mines : List Bool)
    (hrows : b.rows = 7) (hcols : b.cols = 7) {r c : ℕ}
    (hr0 : 0 < r) (hr : r < 6) (hc0 : 0 < c) (hc : c < 6) :
    (rotateCW b).adjacentMines (rotateMinesCW mines) r c =
      b.adjacentMines mines (6 - c) r := by
  rw [MinesweeperStatement.adjacentMines_eq_localCount (rotateCW b) _ rfl rfl]
  rw [MinesweeperStatement.adjacentMines_eq_localCount b _ hrows hcols]
  exact localCount_rotateCW_interior mines hr0 hr hc0 hc

/-- All revealed clues of a `7 × 7` board lie in interior rows and columns. -/
def cluesInteriorBool (b : Board) : Bool :=
  (List.range 49).all fun i =>
    match b.cells.getD i .covered with
    | .covered => true
    | .clue _ => decide (1 ≤ i / 7 ∧ i / 7 < 6 ∧ 1 ≤ i % 7 ∧ i % 7 < 6)

def CluesInterior (b : Board) : Prop :=
  cluesInteriorBool b = true

lemma clue_interior_of_cluesInterior {b : Board}
    (h : CluesInterior b) {idx : ℕ} (hidx : idx < 49) {k : Fin 9}
    (hclue : b.cells.getD idx .covered = .clue k) :
    1 ≤ idx / 7 ∧ idx / 7 < 6 ∧ 1 ≤ idx % 7 ∧ idx % 7 < 6 := by
  unfold CluesInterior cluesInteriorBool at h
  have hall := (List.all_eq_true.mp h) idx (List.mem_range.mpr hidx)
  simp only [hclue, decide_eq_true_eq] at hall
  exact hall

theorem cluesInterior_rotateCW {b : Board} (hb : b.cells.length = 49)
    (h : CluesInterior b) : CluesInterior (rotateCW b) := by
  unfold CluesInterior cluesInteriorBool at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hi49 : i < 49 := List.mem_range.mp hi
  let j := (6 - i % 7) * 7 + i / 7
  have hj49 : j < 49 := rotIndex_lt hi49
  have hget : (rotateCW b).cells.getD i .covered = b.cells.getD j .covered :=
    rotateCW_cells_getD_general b hi49
  have hj := h j (List.mem_range.mpr hj49)
  rw [hget]
  cases hcell : b.cells.getD j .covered with
  | covered => simp
  | clue k =>
      simp only [hcell, decide_eq_true_eq] at hj ⊢
      have hdiv : j / 7 = 6 - i % 7 := by
        dsimp [j]
        exact div7_mul_add (6 - i % 7) (i / 7) (idx_div_lt hi49)
      have hmod : j % 7 = i / 7 := by
        dsimp [j]
        exact mod7_mul_add (6 - i % 7) (i / 7) (idx_div_lt hi49)
      rw [hdiv, hmod] at hj
      have himod : i % 7 < 7 := Nat.mod_lt i (by decide)
      omega

theorem rotateCW_assignmentConsistent_iff (b : Board) (mines : List Bool)
    (hrows : b.rows = 7) (hcols : b.cols = 7)
    (hb : b.cells.length = 49) (hm : mines.length = 49)
    (hint : CluesInterior b) :
    (rotateCW b).AssignmentConsistent (rotateMinesCW mines) ↔
      b.AssignmentConsistent mines := by
  have hrotlen : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hmrotlen : (rotateMinesCW mines).length = 49 := rotateMinesCW_length mines
  have hdivlt : ∀ idx, idx < 49 → idx / 7 < 7 := by
    intro idx hidx
    have := Nat.div_lt_iff_lt_mul (k := 7) (x := idx) (y := 7) (by decide)
    exact this.2 (by omega)
  have hmodlt : ∀ idx, idx % 7 < 7 := fun idx => Nat.mod_lt idx (by decide)
  constructor
  · intro hrot
    refine ⟨by simpa [hb] using hm, ?_⟩
    intro j hj
    have hj49 : j < 49 := by omega
    let i := (j % 7) * 7 + (6 - j / 7)
    have hdivj : j / 7 < 7 := hdivlt j hj49
    have hmodj : j % 7 < 7 := hmodlt j
    have hi : i < 49 := by dsimp [i]; omega
    have hirot : i < (rotateCW b).cells.length := by omega
    have hisix : 6 - j / 7 < 7 := by omega
    have hidiv : i / 7 = j % 7 := by
      dsimp [i]
      exact div7_mul_add (j % 7) (6 - j / 7) hisix
    have himod : i % 7 = 6 - j / 7 := by
      dsimp [i]
      exact mod7_mul_add (j % 7) (6 - j / 7) hisix
    have hrotij : (6 - i % 7) * 7 + i / 7 = j := by
      rw [himod, hidiv]
      have hsub : 6 - (6 - j / 7) = j / 7 := by omega
      rw [hsub]
      have hdecomp : j = (j / 7) * 7 + j % 7 := by
        have := Nat.div_add_mod j 7
        omega
      rw [hdecomp]
      omega
    have hmatch := hrot.2 i hirot
    have hcellD : (rotateCW b).cells.getD i .covered = b.cells.getD j .covered := by
      rw [rotateCW_cells_getD_general b hi, hrotij]
    have hcell : (rotateCW b).cells[i]'hirot = b.cells[j]'hj := by
      rw [List.getElem_eq_getD (h := hirot) Cell.covered, hcellD,
        ← List.getElem_eq_getD (h := hj) Cell.covered]
    rw [← hcell]
    cases hcrot : (rotateCW b).cells[i]'hirot with
    | covered => simp
    | clue k =>
        have hmatch' := hmatch
        simp only [hcrot, Board.hasMine] at hmatch'
        have hbclue_getD : b.cells.getD j .covered = .clue k := by
          rw [← hcellD, ← List.getElem_eq_getD (h := hirot) Cell.covered, hcrot]
        have hcoords := clue_interior_of_cluesInterior hint hj49 hbclue_getD
        have hr0 : 0 < i / 7 := by rw [hidiv]; omega
        have hrc0 : i / 7 < 6 := by rw [hidiv]; omega
        have hc0 : 0 < i % 7 := by rw [himod]; omega
        have hcc0 : i % 7 < 6 := by rw [himod]; omega
        have hadj := adjacentMines_rotateCW b mines hrows hcols hr0 hrc0 hc0 hcc0
        have hmine : (rotateMinesCW mines).getD i false = mines.getD j false := by
          rw [rotateMinesCW_getD_general mines hi, hrotij]
        simp only
        constructor
        · simp only [Board.hasMine] at hmatch' ⊢
          rw [← hmine]
          exact hmatch'.1
        · have hcount := hmatch'.2
          have hcolsRot : (rotateCW b).cols = 7 := rfl
          rw [hcolsRot] at hcount
          rw [hadj] at hcount
          rw [himod, hidiv] at hcount
          have hsub : 6 - (6 - j / 7) = j / 7 := by omega
          rw [hsub] at hcount
          rw [hcols]
          exact hcount
  · intro h
    refine ⟨by simpa [hm, hrotlen], ?_⟩
    intro idx hidxrot
    have hidx49 : idx < 49 := by omega
    let idx' := (6 - idx % 7) * 7 + idx / 7
    have hidx' : idx' < 49 := rotIndex_lt hidx49
    have hidx : idx' < b.cells.length := by omega
    have hmatch := h.2 idx' hidx
    have hcellD : (rotateCW b).cells.getD idx .covered = b.cells.getD idx' .covered :=
      rotateCW_cells_getD_general b hidx49
    have hcell : (rotateCW b).cells[idx]'hidxrot = b.cells[idx']'hidx := by
      rw [List.getElem_eq_getD (h := hidxrot) Cell.covered, hcellD,
        ← List.getElem_eq_getD (h := hidx) Cell.covered]
    rw [hcell]
    cases hbcell : b.cells[idx']'hidx with
    | covered => simp
    | clue k =>
        have hmatch' := hmatch
        simp only [hbcell, Board.hasMine] at hmatch'
        have hbclue_getD : b.cells.getD idx' .covered = .clue k := by
          rw [← List.getElem_eq_getD (h := hidx) Cell.covered, hbcell]
        have hcoords := clue_interior_of_cluesInterior hint hidx' hbclue_getD
        have hdiv' : idx' / 7 = 6 - idx % 7 := by
          dsimp [idx']
          exact div7_mul_add (6 - idx % 7) (idx / 7) (hdivlt idx hidx49)
        have hmod' : idx' % 7 = idx / 7 := by
          dsimp [idx']
          exact mod7_mul_add (6 - idx % 7) (idx / 7) (hdivlt idx hidx49)
        rw [hdiv', hmod'] at hcoords
        have hidxmod : idx % 7 < 7 := hmodlt idx
        have hr0 : 0 < idx / 7 := by omega
        have hrc0 : idx / 7 < 6 := by omega
        have hc0 : 0 < idx % 7 := by omega
        have hcc0 : idx % 7 < 6 := by omega
        have hadj := adjacentMines_rotateCW b mines hrows hcols hr0 hrc0 hc0 hcc0
        have hmine := rotateMinesCW_getD_general mines hidx49
        simp only
        constructor
        · simp only [Board.hasMine] at hmatch' ⊢
          rw [hmine]
          exact hmatch'.1
        · have hcount := hmatch'.2
          rw [hcols, hdiv', hmod'] at hcount
          have hcolsRot : (rotateCW b).cols = 7 := rfl
          rw [hcolsRot]
          rw [hadj]
          exact hcount

theorem rotateCW2_assignmentConsistent_iff (b : Board) (mines : List Bool)
    (hrows : b.rows = 7) (hcols : b.cols = 7)
    (hb : b.cells.length = 49) (hm : mines.length = 49)
    (hint : CluesInterior b) :
    (rotateCW2 b).AssignmentConsistent (rotateMinesCW (rotateMinesCW mines)) ↔
      b.AssignmentConsistent mines := by
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hm1 : (rotateMinesCW mines).length = 49 := rotateMinesCW_length mines
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  rw [rotateCW2, rotateCW_assignmentConsistent_iff _ _ rfl rfl hb1 hm1 hint1,
    rotateCW_assignmentConsistent_iff _ _ hrows hcols hb hm hint]

theorem rotateCW3_assignmentConsistent_iff (b : Board) (mines : List Bool)
    (hrows : b.rows = 7) (hcols : b.cols = 7)
    (hb : b.cells.length = 49) (hm : mines.length = 49)
    (hint : CluesInterior b) :
    (rotateCW3 b).AssignmentConsistent
        (rotateMinesCW (rotateMinesCW (rotateMinesCW mines))) ↔
      b.AssignmentConsistent mines := by
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hb2 : (rotateCW2 b).cells.length = 49 := by simp [rotateCW2, rotateCW]
  have hm1 : (rotateMinesCW mines).length = 49 := rotateMinesCW_length mines
  have hm2 : (rotateMinesCW (rotateMinesCW mines)).length = 49 :=
    rotateMinesCW_length _
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hint2 : CluesInterior (rotateCW2 b) := cluesInterior_rotateCW hb1 hint1
  rw [rotateCW3, rotateCW_assignmentConsistent_iff _ _ rfl rfl hb2 hm2 hint2,
    rotateCW2_assignmentConsistent_iff _ _ hrows hcols hb hm hint]

/-- Normalized clockwise coordinate map on a row-major `7 × 7` index. -/
def rotIndex (idx : ℕ) : ℕ :=
  (6 - idx % 7) * 7 + idx / 7

private lemma rotIndex_mul_add (r c : ℕ) (hc : c < 7) :
    rotIndex (r * 7 + c) = (6 - c) * 7 + r := by
  unfold rotIndex
  rw [mod7_mul_add r c hc, div7_mul_add r c hc]

private lemma rotIndex4 {idx : ℕ} (hidx : idx < 49) :
    rotIndex (rotIndex (rotIndex (rotIndex idx))) = idx := by
  let r := idx / 7
  let c := idx % 7
  have hr : r < 7 := idx_div_lt hidx
  have hc : c < 7 := idx_mod_lt idx
  have hdecomp : idx = r * 7 + c := by
    dsimp [r, c]
    have := Nat.div_add_mod idx 7
    omega
  rw [hdecomp]
  rw [rotIndex_mul_add r c hc]
  rw [rotIndex_mul_add (6 - c) r (by omega)]
  rw [rotIndex_mul_add (6 - r) (6 - c) (by omega)]
  have hsub : 6 - (6 - c) = c := by omega
  rw [hsub]
  rw [rotIndex_mul_add c (6 - r) (by omega)]
  omega

theorem rotateMinesCW4_getD (mines : List Bool) {idx : ℕ} (hidx : idx < 49) :
    (rotateMinesCW (rotateMinesCW (rotateMinesCW (rotateMinesCW mines)))).getD
        idx false = mines.getD idx false := by
  have h1 : rotIndex idx < 49 := rotIndex_lt hidx
  have h2 : rotIndex (rotIndex idx) < 49 := rotIndex_lt h1
  have h3 : rotIndex (rotIndex (rotIndex idx)) < 49 := rotIndex_lt h2
  rw [rotateMinesCW_getD_general _ hidx]
  change (rotateMinesCW (rotateMinesCW (rotateMinesCW mines))).getD
    (rotIndex idx) false = mines.getD idx false
  rw [rotateMinesCW_getD_general _ h1]
  change (rotateMinesCW (rotateMinesCW mines)).getD
    (rotIndex (rotIndex idx)) false = mines.getD idx false
  rw [rotateMinesCW_getD_general _ h2]
  change (rotateMinesCW mines).getD
    (rotIndex (rotIndex (rotIndex idx))) false = mines.getD idx false
  rw [rotateMinesCW_getD_general _ h3]
  change mines.getD (rotIndex (rotIndex (rotIndex (rotIndex idx)))) false =
    mines.getD idx false
  rw [rotIndex4 hidx]

theorem rotateMinesCW4_eq (mines : List Bool) (hm : mines.length = 49) :
    rotateMinesCW (rotateMinesCW (rotateMinesCW (rotateMinesCW mines))) = mines := by
  apply List.ext_getElem
  · simp [rotateMinesCW_length, hm]
  · intro i h1 h2
    rw [List.getElem_eq_getD (h := h1) false, List.getElem_eq_getD (h := h2) false]
    exact rotateMinesCW4_getD mines (by omega)

theorem rotateCW4_cells_getD (b : Board) {idx : ℕ} (hidx : idx < 49) :
    (rotateCW (rotateCW (rotateCW (rotateCW b)))).cells.getD idx .covered =
      b.cells.getD idx .covered := by
  have h1 : rotIndex idx < 49 := rotIndex_lt hidx
  have h2 : rotIndex (rotIndex idx) < 49 := rotIndex_lt h1
  have h3 : rotIndex (rotIndex (rotIndex idx)) < 49 := rotIndex_lt h2
  rw [rotateCW_cells_getD_general _ hidx]
  change (rotateCW (rotateCW (rotateCW b))).cells.getD
    (rotIndex idx) .covered = b.cells.getD idx .covered
  rw [rotateCW_cells_getD_general _ h1]
  change (rotateCW (rotateCW b)).cells.getD
    (rotIndex (rotIndex idx)) .covered = b.cells.getD idx .covered
  rw [rotateCW_cells_getD_general _ h2]
  change (rotateCW b).cells.getD
    (rotIndex (rotIndex (rotIndex idx))) .covered = b.cells.getD idx .covered
  rw [rotateCW_cells_getD_general _ h3]
  change b.cells.getD (rotIndex (rotIndex (rotIndex (rotIndex idx)))) .covered =
    b.cells.getD idx .covered
  rw [rotIndex4 hidx]

private lemma board_eq_of_fields {b₁ b₂ : Board}
    (hrows : b₁.rows = b₂.rows) (hcols : b₁.cols = b₂.cols)
    (hcells : b₁.cells = b₂.cells) : b₁ = b₂ := by
  rcases b₁ with ⟨r₁, c₁, cells₁⟩
  rcases b₂ with ⟨r₂, c₂, cells₂⟩
  simp only at hrows hcols hcells
  subst hrows
  subst hcols
  subst hcells
  rfl

theorem rotateCW4_eq (b : Board) (hrows : b.rows = 7) (hcols : b.cols = 7)
    (hb : b.cells.length = 49) :
    rotateCW (rotateCW (rotateCW (rotateCW b))) = b := by
  have hlen : (rotateCW (rotateCW (rotateCW (rotateCW b)))).cells.length = 49 := by
    simp [rotateCW]
  apply board_eq_of_fields
  · simp [rotateCW, hrows]
  · simp [rotateCW, hcols]
  · apply List.ext_getElem
    · simpa [hlen, hb]
    · intro i h1 h2
      rw [List.getElem_eq_getD (h := h1) Cell.covered,
        List.getElem_eq_getD (h := h2) Cell.covered]
      exact rotateCW4_cells_getD b (by omega)

end LeanNPHardness.MinesweeperRender
