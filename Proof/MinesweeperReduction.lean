import Proof.MinesweeperGadget
import Proof.MinesweeperGrid
import Proof.MinesweeperSemantic

/-!
# Concrete local Minesweeper tiles and formula reductions

This file starts the finite-tile layer used for the CNF-to-Minesweeper
reduction.  Every macro tile is a `7 × 7` vanilla Minesweeper block copied
from the checked `v-*` gadgets.  Ports are the middle cells of a side, and
adjacent tiles are separated by one row/column of revealed clues which
force matched ports to be complementary.
-/

namespace MinesweeperStatement

open Board
open MinesweeperGrid

abbrev f0 : Fin 9 := ⟨0, by omega⟩
abbrev f1 : Fin 9 := ⟨1, by omega⟩
abbrev f2 : Fin 9 := ⟨2, by omega⟩
abbrev f3 : Fin 9 := ⟨3, by omega⟩
abbrev f4 : Fin 9 := ⟨4, by omega⟩
abbrev f5 : Fin 9 := ⟨5, by omega⟩
abbrev f6 : Fin 9 := ⟨6, by omega⟩
abbrev f7 : Fin 9 := ⟨7, by omega⟩
abbrev f8 : Fin 9 := ⟨8, by omega⟩

abbrev cv : Cell := .covered
abbrev c0 : Cell := .clue f0
abbrev c1 : Cell := .clue f1
abbrev c2 : Cell := .clue f2
abbrev c3 : Cell := .clue f3
abbrev c4 : Cell := .clue f4
abbrev c5 : Cell := .clue f5
abbrev c6 : Cell := .clue f6
abbrev c7 : Cell := .clue f7
abbrev c8 : Cell := .clue f8

def row7 (a b c d e f g : Cell) : List Cell := [a, b, c, d, e, f, g]

def block7 (r0 r1 r2 r3 r4 r5 r6 : List Cell) : Board where
  rows := 7
  cols := 7
  cells := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6

def mineAt (mines : List Bool) (r c : Nat) : Nat :=
  if r < 7 ∧ c < 7 then
    if mines.getD (r * 7 + c) false then 1 else 0
  else 0

def empty7 : Board := { rows := 7, cols := 7, cells := [] }

/-- The canonical adjacent-mine sum inside a `7 × 7` tile. -/
def localCount (mines : List Bool) (r c : Nat) : Nat :=
  empty7.adjacentMines mines r c

lemma adjacentMines_eq_localCount (b : Board) (mines : List Bool)
    (hrows : b.rows = 7) (hcols : b.cols = 7) (r c : Nat) :
    b.adjacentMines mines r c = localCount mines r c := by
  rcases b with ⟨rows, cols, cells⟩
  dsimp only at hrows hcols
  subst hrows
  subst hcols
  rfl

/-- For an interior cell, the canonical sum is the eight explicit neighbours. -/
lemma localCount_interior (mines : List Bool) {r c : Nat}
    (hr0 : 0 < r) (hr : r < 6) (hc0 : 0 < c) (hc : c < 6) :
    localCount mines r c =
      mineAt mines (r - 1) (c - 1) + mineAt mines (r - 1) c +
      mineAt mines (r - 1) (c + 1) + mineAt mines r (c - 1) +
      mineAt mines r (c + 1) + mineAt mines (r + 1) (c - 1) +
      mineAt mines (r + 1) c + mineAt mines (r + 1) (c + 1) := by
  have hr0' : r ≠ 0 := Nat.ne_of_gt hr0
  have hc0' : c ≠ 0 := Nat.ne_of_gt hc0
  have hr1 : r - 1 < 7 := by omega
  have hc1 : c - 1 < 7 := by omega
  have hr7 : r < 7 := by omega
  have hc7 : c < 7 := by omega
  have hrp1 : r + 1 < 7 := by omega
  have hcp1 : c + 1 < 7 := by omega
  unfold localCount empty7 Board.adjacentMines Board.hasMine mineAt
  simp [Finset.sum_product, Finset.sum_range_succ, hr0', hc0', hr1, hc1, hr7, hc7, hrp1, hcp1]
  ac_rfl

/-- Test equation for the left half of the straight wire tile. -/
example (mines : List Bool) :
    localCount mines 3 1 =
      (if mines.getD 14 false then 1 else 0) +
      (if mines.getD 15 false then 1 else 0) +
      (if mines.getD 16 false then 1 else 0) +
      (if mines.getD 21 false then 1 else 0) +
      (if mines.getD 23 false then 1 else 0) +
      (if mines.getD 28 false then 1 else 0) +
      (if mines.getD 29 false then 1 else 0) +
      (if mines.getD 30 false then 1 else 0) := by
  rw [localCount_interior mines (by omega) (by omega) (by omega) (by omega)]
  simp [mineAt]

def terminalTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c7 cv c8 cv c7 cv)
    (row7 cv c5 cv cv cv c5 cv)
    (row7 cv c5 c5 cv cv c5 cv)
    (row7 cv c5 cv cv cv c5 cv)
    (row7 cv c7 cv c8 cv c7 cv)
    (row7 cv cv cv cv cv cv cv)

def straightTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c7 cv c7 cv c7 cv)
    (row7 cv c5 cv c5 cv c5 cv)
    (row7 cv c5 cv c5 cv c5 cv)
    (row7 cv c5 cv c5 cv c5 cv)
    (row7 cv c7 cv c7 cv c7 cv)
    (row7 cv cv cv cv cv cv cv)

def emptyTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c7 cv c7 cv c7 cv)
    (row7 cv c6 cv c6 cv c6 cv)
    (row7 cv c6 cv c6 cv c6 cv)
    (row7 cv c6 cv c6 cv c6 cv)
    (row7 cv c7 cv c7 cv c7 cv)
    (row7 cv cv cv cv cv cv cv)

def splitTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c7 cv c5 cv c7 cv)
    (row7 cv cv c3 cv c3 cv cv)
    (row7 cv c5 cv c2 cv c5 cv)
    (row7 cv cv c3 cv c3 cv cv)
    (row7 cv c7 cv c5 cv c7 cv)
    (row7 cv cv cv cv cv cv cv)

def clauseTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c7 c5 c5 c5 c7 cv)
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c6 cv c7 cv c6 cv)
    (row7 cv c4 cv cv cv c4 cv)
    (row7 cv c6 c6 cv c6 c6 cv)
    (row7 cv cv cv cv cv cv cv)

def turnTile : Board :=
  block7
    (row7 cv cv cv cv cv cv cv)
    (row7 cv c8 cv c6 c4 c6 cv)
    (row7 cv cv cv cv cv c6 cv)
    (row7 cv c6 cv c7 cv cv cv)
    (row7 cv c4 cv cv cv c6 cv)
    (row7 cv c6 c6 cv c6 c6 cv)
    (row7 cv cv cv cv cv cv cv)

/-- Boundary port bits read from a concrete `7 × 7` tile assignment. -/
def portBits (mines : List Bool) : Ports where
  top := mines.getD 3 false
  right := mines.getD 27 false
  bottom := mines.getD 45 false
  left := mines.getD 21 false

def emptyModel : List Bool :=
  [
    true, true, true, true, true, true, true,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    true, true, true, true, true, true, true
  ]

def terminalModel (a : Bool) : List Bool :=
  [
    true, true, true, true, true, true, true,
    true, false, true, false, true, false, true,
    true, false, true, true, true, false, true,
    true, false, false, true, !a, false, a,
    true, false, true, true, true, false, true,
    true, false, true, false, true, false, true,
    true, true, true, true, true, true, true
  ]

def straightModel (a : Bool) : List Bool :=
  [
    true, true, true, true, true, true, true,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    !a, false, a, false, !a, false, a,
    true, false, true, false, true, false, true,
    true, false, true, false, true, false, true,
    true, true, true, true, true, true, true
  ]

def splitModel (a : Bool) : List Bool :=
  [
    true, true, true, a, true, true, true,
    true, false, true, false, true, false, true,
    true, true, false, !a, false, true, true,
    !a, false, a, false, a, false, !a,
    true, true, false, !a, false, true, true,
    true, false, true, false, true, false, true,
    true, true, true, a, true, true, true
  ]

def clauseModel (l t r : Bool) : List Bool :=
  [
    true, true, true, t, true, true, true,
    true, false, false, false, false, false, true,
    true, true, true, !t, true, true, true,
    l, false, !l, false, !r, false, r,
    true, false, true, true, true, false, true,
    true, false, false, true, false, false, true,
    true, true, true, true, true, true, true
  ]

def turnModel (a : Bool) : List Bool :=
  [
    true, true, true, a, true, true, true,
    true, false, true, false, false, false, true,
    true, true, true, !a, true, false, true,
    !a, false, a, false, true, true, true,
    true, false, true, true, true, false, true,
    true, false, false, true, false, false, true,
    true, true, true, true, true, true, true
  ]

private lemma assignment_consistent_of_verify (b : Board) (mines : List Bool)
    (h : LeanNPHardness.MinesweeperSemantic.verify (b, mines) = true) :
    b.AssignmentConsistent mines :=
  ((LeanNPHardness.MinesweeperSemantic.verify_eq_true_iff_assignment b mines).1 h).2

private lemma emptyModel_consistent :
    emptyTile.AssignmentConsistent emptyModel :=
  assignment_consistent_of_verify emptyTile emptyModel (by decide)

private lemma terminalModel_consistent (a : Bool) :
    terminalTile.AssignmentConsistent (terminalModel a) := by
  cases a <;> exact assignment_consistent_of_verify terminalTile _ (by decide)

private lemma straightModel_consistent (a : Bool) :
    straightTile.AssignmentConsistent (straightModel a) := by
  cases a <;> exact assignment_consistent_of_verify straightTile _ (by decide)

private lemma splitModel_consistent (a : Bool) :
    splitTile.AssignmentConsistent (splitModel a) := by
  cases a <;> exact assignment_consistent_of_verify splitTile _ (by decide)

private lemma turnModel_consistent (a : Bool) :
    turnTile.AssignmentConsistent (turnModel a) := by
  cases a <;> exact assignment_consistent_of_verify turnTile _ (by decide)

private lemma clauseModel_consistent {l t r : Bool}
    (h : l.toNat + t.toNat + r.toNat = 1) :
    clauseTile.AssignmentConsistent (clauseModel l t r) := by
  cases l <;> cases t <;> cases r <;> simp_all <;>
    exact assignment_consistent_of_verify clauseTile _ (by decide)

lemma portBits_emptyModel :
    portBits emptyModel = { top := true, right := true, bottom := true, left := true } := by
  decide

lemma portBits_terminalModel (a : Bool) :
    portBits (terminalModel a) = { top := true, right := a, bottom := true, left := true } := by
  cases a <;> decide

lemma portBits_straightModel (a : Bool) :
    portBits (straightModel a) =
      { top := true, right := a, bottom := true, left := !a } := by
  cases a <;> decide

lemma portBits_splitModel (a : Bool) :
    portBits (splitModel a) =
      { top := a, right := !a, bottom := a, left := !a } := by
  cases a <;> decide

lemma portBits_clauseModel (l t r : Bool) :
    portBits (clauseModel l t r) =
      { top := t, right := r, bottom := true, left := l } := by
  cases l <;> cases t <;> cases r <;> decide

lemma portBits_turnModel (a : Bool) :
    portBits (turnModel a) =
      { top := a, right := true, bottom := true, left := !a } := by
  cases a <;> decide

lemma clue_eq_localCount {b : Board} {mines : List Bool}
    (h : b.AssignmentConsistent mines) (hrows : b.rows = 7) (hcols : b.cols = 7)
    {idx : Nat} (hidx : idx < b.cells.length) {k : Fin 9}
    (hcell : b.cells[idx] = .clue k) :
    localCount mines (idx / 7) (idx % 7) = k.val := by
  have hk := h.2 idx hidx
  rw [hcell] at hk
  simp only at hk
  have hcount := hk.2
  rw [hcols] at hcount
  rw [adjacentMines_eq_localCount b mines hrows hcols] at hcount
  exact hcount

/-- A numeric indicator for the mine bit at a row-major tile index. -/
def bit (mines : List Bool) (idx : Nat) : Nat :=
  if mines.getD idx false then 1 else 0

lemma bit_eq_one_iff (mines : List Bool) (idx : Nat) :
    bit mines idx = 1 ↔ mines.getD idx false = true := by
  unfold bit
  by_cases h : mines.getD idx false = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun h1 => by omega, fun h2 => by contradiction⟩

lemma bit_le_one (mines : List Bool) (idx : Nat) : bit mines idx ≤ 1 := by
  unfold bit
  split_ifs <;> decide

lemma seven_le_one_sum_eq_seven {a b c d e f g : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (h : a + b + c + d + e + f + g = 7) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 := by
  omega

lemma seven_terms_force (mines : List Bool) (i0 i1 i2 i3 i4 i5 i6 : Nat)
    (h : bit mines i0 + bit mines i1 + bit mines i2 + bit mines i3 +
      bit mines i4 + bit mines i5 + bit mines i6 = 7) :
    ∀ i, i ∈ [i0, i1, i2, i3, i4, i5, i6] → bit mines i = 1 := by
  have h' := seven_le_one_sum_eq_seven
    (bit_le_one mines i0) (bit_le_one mines i1) (bit_le_one mines i2)
    (bit_le_one mines i3) (bit_le_one mines i4) (bit_le_one mines i5)
    (bit_le_one mines i6) h
  rcases h' with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma list_sum_le_length (xs : List Nat) (hx : ∀ x ∈ xs, x ≤ 1) :
    xs.sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ha : a ≤ 1 := hx a (by simp)
      have has : ∀ x ∈ as, x ≤ 1 := fun x hx' => hx x (by simp [hx'])
      have := ih has
      simp only [List.sum_cons, List.length_cons]
      omega

lemma list_sum_eq_length_force (xs : List Nat)
    (hx : ∀ x ∈ xs, x ≤ 1) (h : xs.sum = xs.length) :
    ∀ x ∈ xs, x = 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ha : a ≤ 1 := hx a (by simp)
      have has : ∀ x ∈ as, x ≤ 1 := fun x hx' => hx x (by simp [hx'])
      have hle := list_sum_le_length as has
      simp only [List.sum_cons, List.length_cons] at h
      have ha1 : a = 1 := by omega
      have hasum : as.sum = as.length := by omega
      intro x hx'
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hx''
      · exact ha1
      · exact ih has hasum x hx''

lemma list_sum_eq_zero_force (xs : List Nat)
    (h : xs.sum = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons] at h
      have ha : a = 0 := by omega
      have hasum : as.sum = 0 := by omega
      intro x hx'
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hx''
      · exact ha
      · exact ih hasum x hx''

lemma force_ones_from_sum (mines : List Bool) (ids : List Nat)
    (h : (ids.map (bit mines)).sum = ids.length) :
    ∀ id ∈ ids, bit mines id = 1 := by
  have h' : (ids.map (bit mines)).sum = (ids.map (bit mines)).length := by
    simpa using h
  have hx : ∀ x ∈ ids.map (bit mines), x ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact bit_le_one mines i
  have hf := list_sum_eq_length_force (ids.map (bit mines)) hx h'
  intro id hid
  exact hf (bit mines id) (List.mem_map.mpr ⟨id, hid, rfl⟩)

lemma force_zeros_from_sum (mines : List Bool) (ids : List Nat)
    (h : (ids.map (bit mines)).sum = 0) :
    ∀ id ∈ ids, bit mines id = 0 := by
  have hf := list_sum_eq_zero_force (ids.map (bit mines)) h
  intro id hid
  exact hf (bit mines id) (List.mem_map.mpr ⟨id, hid, rfl⟩)

def isBorderFin (i : Fin 49) : Bool :=
  let r := i.val / 7
  let c := i.val % 7
  r == 0 || r == 6 || c == 0 || c == 6

/-- Every boundary covered cell other than a listed port is forced to be a mine. -/
def FixedBoundary (mines : List Bool) (ports : List Nat) : Prop :=
  ∀ i : Fin 49, isBorderFin i = true → i.val ∉ ports → bit mines i.val = 1

lemma fixedBoundary_one {mines : List Bool} {ports : List Nat}
    (h : FixedBoundary mines ports) (i : Fin 49)
    (hi : isBorderFin i = true) (hni : i.val ∉ ports) : bit mines i.val = 1 :=
  h i hi hni

private lemma count_eq_bit (mines : List Bool) (idx : Nat) :
    (if mines.getD idx false then 1 else 0) = bit mines idx := rfl

lemma localCount_interior_bits (mines : List Bool) {r c : Nat}
    (hr0 : 0 < r) (hr : r < 6) (hc0 : 0 < c) (hc : c < 6) :
    localCount mines r c =
      bit mines ((r - 1) * 7 + (c - 1)) + bit mines ((r - 1) * 7 + c) +
      bit mines ((r - 1) * 7 + (c + 1)) + bit mines (r * 7 + (c - 1)) +
      bit mines (r * 7 + (c + 1)) + bit mines ((r + 1) * 7 + (c - 1)) +
      bit mines ((r + 1) * 7 + c) + bit mines ((r + 1) * 7 + (c + 1)) := by
  rw [localCount_interior mines hr0 hr hc0 hc]
  have hr1 : r - 1 < 7 := by omega
  have hc1 : c - 1 < 7 := by omega
  have hr7 : r < 7 := by omega
  have hc7 : c < 7 := by omega
  have hrp1 : r + 1 < 7 := by omega
  have hcp1 : c + 1 < 7 := by omega
  simp [mineAt, bit, hr1, hc1, hr7, hc7, hrp1, hcp1]

lemma clue_at {b : Board} {mines : List Bool}
    (h : b.AssignmentConsistent mines) (hrows : b.rows = 7) (hcols : b.cols = 7)
    {r c : Nat} (hc : c < 7) {k : Fin 9}
    (hidx : r * 7 + c < b.cells.length)
    (hcell : b.cells[r * 7 + c] = .clue k) :
    localCount mines r c = k.val := by
  have hdiv : (r * 7 + c) / 7 = r := by omega
  have hmod : (r * 7 + c) % 7 = c := by omega
  have hc' := clue_eq_localCount (b := b) h hrows hcols (idx := r * 7 + c) hidx hcell
  simpa [hdiv, hmod] using hc'

lemma clue_bit_zero {b : Board} {mines : List Bool}
    (h : b.AssignmentConsistent mines) {idx : Nat}
    (hidx : idx < b.cells.length) {k : Fin 9}
    (hcell : b.cells[idx] = .clue k) :
    bit mines idx = 0 := by
  have hk := h.2 idx hidx
  rw [hcell] at hk
  simp only at hk
  simpa [bit, Board.hasMine] using hk.1

private lemma straight_clues (mines : List Bool)
    (h : straightTile.AssignmentConsistent mines) :
    bit mines 0 + bit mines 1 + bit mines 2 + bit mines 7 + bit mines 9 +
      bit mines 14 + bit mines 16 = 7 ∧
    bit mines 2 + bit mines 3 + bit mines 4 + bit mines 9 + bit mines 11 +
      bit mines 16 + bit mines 18 = 7 ∧
    bit mines 4 + bit mines 5 + bit mines 6 + bit mines 11 + bit mines 13 +
      bit mines 18 + bit mines 20 = 7 ∧
    bit mines 7 + bit mines 9 + bit mines 14 + bit mines 16 + bit mines 21 + bit mines 23 = 5 ∧
    bit mines 9 + bit mines 11 + bit mines 16 + bit mines 18 + bit mines 23 + bit mines 25 = 5 ∧
    bit mines 11 + bit mines 13 + bit mines 18 + bit mines 20 + bit mines 25 + bit mines 27 = 5 ∧
    bit mines 14 + bit mines 16 + bit mines 21 + bit mines 23 + bit mines 28 + bit mines 30 = 5 ∧
    bit mines 16 + bit mines 18 + bit mines 23 + bit mines 25 + bit mines 30 + bit mines 32 = 5 ∧
    bit mines 18 + bit mines 20 + bit mines 25 + bit mines 27 + bit mines 32 + bit mines 34 = 5 ∧
    bit mines 21 + bit mines 23 + bit mines 28 + bit mines 30 + bit mines 35 + bit mines 37 = 5 ∧
    bit mines 23 + bit mines 25 + bit mines 30 + bit mines 32 + bit mines 37 + bit mines 39 = 5 ∧
    bit mines 25 + bit mines 27 + bit mines 32 + bit mines 34 + bit mines 39 + bit mines 41 = 5 ∧
    bit mines 28 + bit mines 30 + bit mines 35 + bit mines 37 + bit mines 42 +
      bit mines 43 + bit mines 44 = 7 ∧
    bit mines 30 + bit mines 32 + bit mines 37 + bit mines 39 + bit mines 44 +
      bit mines 45 + bit mines 46 = 7 ∧
    bit mines 32 + bit mines 34 + bit mines 39 + bit mines 41 + bit mines 46 +
      bit mines 47 + bit mines 48 = 7 := by
  have e8 := clue_at (b := straightTile) h rfl rfl (r := 1) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := straightTile) h rfl rfl (r := 1) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := straightTile) h rfl rfl (r := 1) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have e15 := clue_at (b := straightTile) h rfl rfl (r := 2) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e17 := clue_at (b := straightTile) h rfl rfl (r := 2) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e19 := clue_at (b := straightTile) h rfl rfl (r := 2) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := straightTile) h rfl rfl (r := 3) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e24 := clue_at (b := straightTile) h rfl rfl (r := 3) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e26 := clue_at (b := straightTile) h rfl rfl (r := 3) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e29 := clue_at (b := straightTile) h rfl rfl (r := 4) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e31 := clue_at (b := straightTile) h rfl rfl (r := 4) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e33 := clue_at (b := straightTile) h rfl rfl (r := 4) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := straightTile) h rfl rfl (r := 5) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e38 := clue_at (b := straightTile) h rfl rfl (r := 5) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := straightTile) h rfl rfl (r := 5) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [localCount_interior_bits mines (r := 2) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e15
  rw [localCount_interior_bits mines (r := 2) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e17
  rw [localCount_interior_bits mines (r := 2) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e19
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e24
  rw [localCount_interior_bits mines (r := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e26
  rw [localCount_interior_bits mines (r := 4) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e29
  rw [localCount_interior_bits mines (r := 4) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e31
  rw [localCount_interior_bits mines (r := 4) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e33
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e38
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  have z8 := clue_bit_zero (b := straightTile) h (idx := 8) (by decide) (by rfl)
  have z10 := clue_bit_zero (b := straightTile) h (idx := 10) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := straightTile) h (idx := 12) (by decide) (by rfl)
  have z15 := clue_bit_zero (b := straightTile) h (idx := 15) (by decide) (by rfl)
  have z17 := clue_bit_zero (b := straightTile) h (idx := 17) (by decide) (by rfl)
  have z19 := clue_bit_zero (b := straightTile) h (idx := 19) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := straightTile) h (idx := 22) (by decide) (by rfl)
  have z24 := clue_bit_zero (b := straightTile) h (idx := 24) (by decide) (by rfl)
  have z26 := clue_bit_zero (b := straightTile) h (idx := 26) (by decide) (by rfl)
  have z29 := clue_bit_zero (b := straightTile) h (idx := 29) (by decide) (by rfl)
  have z31 := clue_bit_zero (b := straightTile) h (idx := 31) (by decide) (by rfl)
  have z33 := clue_bit_zero (b := straightTile) h (idx := 33) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := straightTile) h (idx := 36) (by decide) (by rfl)
  have z38 := clue_bit_zero (b := straightTile) h (idx := 38) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := straightTile) h (idx := 40) (by decide) (by rfl)
  rw [z15] at e8
  rw [z17] at e10
  rw [z19] at e12
  rw [z8, z22] at e15
  rw [z10, z24] at e17
  rw [z12, z26] at e19
  rw [z15, z29] at e22
  rw [z17, z31] at e24
  rw [z19, z33] at e26
  rw [z22, z36] at e29
  rw [z24, z38] at e31
  rw [z26, z40] at e33
  rw [z29] at e36
  rw [z31] at e38
  rw [z33] at e40
  norm_num at e8 e10 e12 e15 e17 e19 e22 e24 e26 e29 e31 e33 e36 e38 e40
  exact ⟨e8, e10, e12, e15, e17, e19, e22, e24, e26, e29, e31, e33, e36, e38, e40⟩

def straightForcedIndices : List Nat :=
  [0, 1, 2, 7, 9, 14, 16] ++
  [2, 3, 4, 9, 11, 16, 18] ++
  [4, 5, 6, 11, 13, 18, 20] ++
  [28, 30, 35, 37, 42, 43, 44] ++
  [30, 32, 37, 39, 44, 45, 46] ++
  [32, 34, 39, 41, 46, 47, 48]

theorem straightTile_sound (mines : List Bool)
    (h : straightTile.AssignmentConsistent mines) :
    FixedBoundary mines [21, 27] ∧ bit mines 21 + bit mines 27 = 1 := by
  obtain ⟨e11, e13, e15, e21, e23, e25, e31, e33, e35, e41, e43, e45,
    e51, e53, e55⟩ := straight_clues mines h
  have f11 := seven_terms_force mines 0 1 2 7 9 14 16 e11
  have f13 := seven_terms_force mines 2 3 4 9 11 16 18 e13
  have f15 := seven_terms_force mines 4 5 6 11 13 18 20 e15
  have f51 := seven_terms_force mines 28 30 35 37 42 43 44 e51
  have f53 := seven_terms_force mines 30 32 37 39 44 45 46 e53
  have f55 := seven_terms_force mines 32 34 39 41 46 47 48 e55
  have hforced : ∀ i, i ∈ straightForcedIndices → bit mines i = 1 := by
    intro i hi
    simp only [straightForcedIndices, List.mem_append] at hi
    rcases hi with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact f11 i h1
    · exact f13 i h2
    · exact f15 i h3
    · exact f51 i h4
    · exact f53 i h5
    · exact f55 i h6
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [21, 27] →
      i.val ∈ straightForcedIndices := by
    decide
  have hfixed : FixedBoundary mines [21, 27] := by
    intro i hi hni
    exact hforced i.val (hsub i hi hni)
  have h7 := f11 7 (by decide)
  have h9top := f11 9 (by decide)
  have h14 := f11 14 (by decide)
  have h16top := f11 16 (by decide)
  have h9mid := f13 9 (by decide)
  have h11mid := f13 11 (by decide)
  have h16mid := f13 16 (by decide)
  have h18mid := f13 18 (by decide)
  have h11low := f15 11 (by decide)
  have h13low := f15 13 (by decide)
  have h18low := f15 18 (by decide)
  have h20 := f15 20 (by decide)
  clear e11 e13 e15 e31 e33 e35 e41 e43 e45 e51 e53 e55
  clear f11 f13 f15 f51 f53 f55
  have b21 := bit_le_one mines 21
  have b23 := bit_le_one mines 23
  have b25 := bit_le_one mines 25
  have b27 := bit_le_one mines 27
  have hm1 : bit mines 21 + bit mines 23 = 1 := by omega
  have hm2 : bit mines 23 + bit mines 25 = 1 := by omega
  have hm3 : bit mines 25 + bit mines 27 = 1 := by omega
  constructor
  · exact hfixed
  · omega

theorem terminalTile_sound (mines : List Bool)
    (h : terminalTile.AssignmentConsistent mines) :
    FixedBoundary mines [27] := by
  have e8 := clue_at (b := terminalTile) h rfl rfl (r := 1) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := terminalTile) h rfl rfl (r := 1) (c := 3) (k := f8)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := terminalTile) h rfl rfl (r := 1) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have e15 := clue_at (b := terminalTile) h rfl rfl (r := 2) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e19 := clue_at (b := terminalTile) h rfl rfl (r := 2) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := terminalTile) h rfl rfl (r := 3) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e23 := clue_at (b := terminalTile) h rfl rfl (r := 3) (c := 2) (k := f5)
    (by decide) (by decide) (by rfl)
  have e26 := clue_at (b := terminalTile) h rfl rfl (r := 3) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e29 := clue_at (b := terminalTile) h rfl rfl (r := 4) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e33 := clue_at (b := terminalTile) h rfl rfl (r := 4) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := terminalTile) h rfl rfl (r := 5) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e38 := clue_at (b := terminalTile) h rfl rfl (r := 5) (c := 3) (k := f8)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := terminalTile) h rfl rfl (r := 5) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have z8 := clue_bit_zero (b := terminalTile) h (idx := 8) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := terminalTile) h (idx := 12) (by decide) (by rfl)
  have z15 := clue_bit_zero (b := terminalTile) h (idx := 15) (by decide) (by rfl)
  have z19 := clue_bit_zero (b := terminalTile) h (idx := 19) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := terminalTile) h (idx := 22) (by decide) (by rfl)
  have z23 := clue_bit_zero (b := terminalTile) h (idx := 23) (by decide) (by rfl)
  have z26 := clue_bit_zero (b := terminalTile) h (idx := 26) (by decide) (by rfl)
  have z29 := clue_bit_zero (b := terminalTile) h (idx := 29) (by decide) (by rfl)
  have z33 := clue_bit_zero (b := terminalTile) h (idx := 33) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := terminalTile) h (idx := 36) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := terminalTile) h (idx := 40) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [z15] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [z19] at e12
  rw [localCount_interior_bits mines (r := 2) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e15
  rw [z8, z22, z23] at e15
  rw [localCount_interior_bits mines (r := 2) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e19
  rw [z12, z26] at e19
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [z15, z23, z29] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e23
  rw [z15, z22, z29] at e23
  rw [localCount_interior_bits mines (r := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e26
  rw [z19, z33] at e26
  rw [localCount_interior_bits mines (r := 4) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e29
  rw [z22, z23, z36] at e29
  rw [localCount_interior_bits mines (r := 4) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e33
  rw [z26, z40] at e33
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [z29] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e38
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  rw [z33] at e40
  norm_num at e8 e10 e12 e15 e19 e22 e23 e26 e29 e33 e36 e38 e40
  have f8 := force_ones_from_sum mines [0, 1, 2, 7, 9, 14, 16]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h0 := f8 0 (by decide)
  have h1 := f8 1 (by decide)
  have h2 := f8 2 (by decide)
  have h7 := f8 7 (by decide)
  have h9 := f8 9 (by decide)
  have h14 := f8 14 (by decide)
  have h16 := f8 16 (by decide)
  simp only [h2, h9, h16] at e10
  have f10 := force_ones_from_sum mines [3, 4, 11, 17, 18]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h3 := f10 3 (by decide)
  have h4 := f10 4 (by decide)
  have h11 := f10 11 (by decide)
  have h17 := f10 17 (by decide)
  have h18 := f10 18 (by decide)
  simp only [h4, h11, h18] at e12
  have f12 := force_ones_from_sum mines [5, 6, 13, 20]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h5 := f12 5 (by decide)
  have h6 := f12 6 (by decide)
  have h13 := f12 13 (by decide)
  have h20 := f12 20 (by decide)
  simp only [h7, h9, h14, h16] at e15
  norm_num at e15
  have f15 := force_ones_from_sum mines [21]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h21 := f15 21 (by decide)
  simp only [h14, h16, h21] at e22
  norm_num at e22
  have f22 := force_ones_from_sum mines [28, 30]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h28 := f22 28 (by decide)
  have h30 := f22 30 (by decide)
  simp only [h16, h17, h30] at e23
  norm_num at e23
  have f23 := force_ones_from_sum mines [24, 31]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h24 := f23 24 (by decide)
  have h31 := f23 31 (by decide)
  simp only [h21, h28, h30] at e29
  norm_num at e29
  have f29 := force_ones_from_sum mines [35, 37]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h35 := f29 35 (by decide)
  have h37 := f29 37 (by decide)
  simp only [h28, h30, h35, h37] at e36
  norm_num at e36
  have f36 := force_ones_from_sum mines [42, 43, 44]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h42 := f36 42 (by decide)
  have h43 := f36 43 (by decide)
  have h44 := f36 44 (by decide)
  simp only [h30, h31, h37, h44] at e38
  norm_num at e38
  have f38 := force_ones_from_sum mines [32, 39, 45, 46]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h32 := f38 32 (by decide)
  have h39 := f38 39 (by decide)
  have h45 := f38 45 (by decide)
  have h46 := f38 46 (by decide)
  simp only [h32, h39, h46] at e40
  have f40 := force_ones_from_sum mines [34, 41, 47, 48]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h34 := f40 34 (by decide)
  have h41 := f40 41 (by decide)
  have h47 := f40 47 (by decide)
  have h48 := f40 48 (by decide)
  have hforced : ∀ i, i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 17, 18,
      20, 21, 24, 28, 30, 31, 32, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48] →
      bit mines i = 1 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [27] →
      i.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 17, 18, 20, 21, 24, 28, 30,
        31, 32, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48] := by
    decide
  intro i hi hni
  exact hforced i.val (hsub i hi hni)

theorem emptyTile_sound (mines : List Bool)
    (h : emptyTile.AssignmentConsistent mines) :
    FixedBoundary mines [] := by
  have e8 := clue_at (b := emptyTile) h rfl rfl (r := 1) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := emptyTile) h rfl rfl (r := 1) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := emptyTile) h rfl rfl (r := 1) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have e15 := clue_at (b := emptyTile) h rfl rfl (r := 2) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e17 := clue_at (b := emptyTile) h rfl rfl (r := 2) (c := 3) (k := f6)
    (by decide) (by decide) (by rfl)
  have e19 := clue_at (b := emptyTile) h rfl rfl (r := 2) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := emptyTile) h rfl rfl (r := 3) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e24 := clue_at (b := emptyTile) h rfl rfl (r := 3) (c := 3) (k := f6)
    (by decide) (by decide) (by rfl)
  have e26 := clue_at (b := emptyTile) h rfl rfl (r := 3) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e29 := clue_at (b := emptyTile) h rfl rfl (r := 4) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e31 := clue_at (b := emptyTile) h rfl rfl (r := 4) (c := 3) (k := f6)
    (by decide) (by decide) (by rfl)
  have e33 := clue_at (b := emptyTile) h rfl rfl (r := 4) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := emptyTile) h rfl rfl (r := 5) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e38 := clue_at (b := emptyTile) h rfl rfl (r := 5) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := emptyTile) h rfl rfl (r := 5) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have z8 := clue_bit_zero (b := emptyTile) h (idx := 8) (by decide) (by rfl)
  have z10 := clue_bit_zero (b := emptyTile) h (idx := 10) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := emptyTile) h (idx := 12) (by decide) (by rfl)
  have z15 := clue_bit_zero (b := emptyTile) h (idx := 15) (by decide) (by rfl)
  have z17 := clue_bit_zero (b := emptyTile) h (idx := 17) (by decide) (by rfl)
  have z19 := clue_bit_zero (b := emptyTile) h (idx := 19) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := emptyTile) h (idx := 22) (by decide) (by rfl)
  have z24 := clue_bit_zero (b := emptyTile) h (idx := 24) (by decide) (by rfl)
  have z26 := clue_bit_zero (b := emptyTile) h (idx := 26) (by decide) (by rfl)
  have z29 := clue_bit_zero (b := emptyTile) h (idx := 29) (by decide) (by rfl)
  have z31 := clue_bit_zero (b := emptyTile) h (idx := 31) (by decide) (by rfl)
  have z33 := clue_bit_zero (b := emptyTile) h (idx := 33) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := emptyTile) h (idx := 36) (by decide) (by rfl)
  have z38 := clue_bit_zero (b := emptyTile) h (idx := 38) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := emptyTile) h (idx := 40) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [z15] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [z17] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [z19] at e12
  rw [localCount_interior_bits mines (r := 2) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e15
  rw [z8, z22] at e15
  rw [localCount_interior_bits mines (r := 2) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e17
  rw [z10, z24] at e17
  rw [localCount_interior_bits mines (r := 2) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e19
  rw [z12, z26] at e19
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [z15, z29] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e24
  rw [z17, z31] at e24
  rw [localCount_interior_bits mines (r := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e26
  rw [z19, z33] at e26
  rw [localCount_interior_bits mines (r := 4) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e29
  rw [z22, z36] at e29
  rw [localCount_interior_bits mines (r := 4) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e31
  rw [z24, z38] at e31
  rw [localCount_interior_bits mines (r := 4) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e33
  rw [z26, z40] at e33
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [z29] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e38
  rw [z31] at e38
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  rw [z33] at e40
  norm_num at e8 e10 e12 e15 e17 e19 e22 e24 e26 e29 e31 e33 e36 e38 e40
  have f8 := force_ones_from_sum mines [0, 1, 2, 7, 9, 14, 16] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h0 := f8 0 (by decide)
  have h1 := f8 1 (by decide)
  have h2 := f8 2 (by decide)
  have h7 := f8 7 (by decide)
  have h9 := f8 9 (by decide)
  have h14 := f8 14 (by decide)
  have h16 := f8 16 (by decide)
  simp only [h2, h9, h16] at e10
  have f10 := force_ones_from_sum mines [3, 4, 11, 18] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h3 := f10 3 (by decide)
  have h4 := f10 4 (by decide)
  have h11 := f10 11 (by decide)
  have h18 := f10 18 (by decide)
  simp only [h4, h11, h18] at e12
  have f12 := force_ones_from_sum mines [5, 6, 13, 20] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h5 := f12 5 (by decide)
  have h6 := f12 6 (by decide)
  have h13 := f12 13 (by decide)
  have h20 := f12 20 (by decide)
  simp only [h7, h9, h14, h16] at e15
  have f15 := force_ones_from_sum mines [21, 23] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h21 := f15 21 (by decide)
  have h23 := f15 23 (by decide)
  simp only [h9, h11, h16, h18, h23] at e17
  have f17 := force_ones_from_sum mines [25] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h25 := f17 25 (by decide)
  simp only [h11, h13, h18, h20, h25] at e19
  have f19 := force_ones_from_sum mines [27] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h27 := f19 27 (by decide)
  simp only [h14, h16, h21, h23] at e22
  have f22 := force_ones_from_sum mines [28, 30] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h28 := f22 28 (by decide)
  have h30 := f22 30 (by decide)
  simp only [h16, h18, h23, h25, h30] at e24
  have f24 := force_ones_from_sum mines [32] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h32 := f24 32 (by decide)
  simp only [h18, h20, h25, h27, h32] at e26
  have f26 := force_ones_from_sum mines [34] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h34 := f26 34 (by decide)
  simp only [h21, h23, h28, h30] at e29
  have f29 := force_ones_from_sum mines [35, 37] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h35 := f29 35 (by decide)
  have h37 := f29 37 (by decide)
  simp only [h23, h25, h30, h32, h37] at e31
  have f31 := force_ones_from_sum mines [39] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h39 := f31 39 (by decide)
  simp only [h25, h27, h32, h34, h39] at e33
  have f33 := force_ones_from_sum mines [41] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h41 := f33 41 (by decide)
  simp only [h28, h30, h35, h37] at e36
  have f36 := force_ones_from_sum mines [42, 43, 44] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h42 := f36 42 (by decide)
  have h43 := f36 43 (by decide)
  have h44 := f36 44 (by decide)
  simp only [h30, h32, h37, h39, h44] at e38
  have f38 := force_ones_from_sum mines [45, 46] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h45 := f38 45 (by decide)
  have h46 := f38 46 (by decide)
  simp only [h32, h34, h39, h41, h46] at e40
  have f40 := force_ones_from_sum mines [47, 48] (by simp [List.sum_cons, List.sum_nil]; omega)
  have h47 := f40 47 (by decide)
  have h48 := f40 48 (by decide)
  have hforced : ∀ i, i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 18, 20,
      21, 23, 25, 27, 28, 30, 32, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48] →
      bit mines i = 1 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [] →
      i.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 18, 20, 21, 23, 25, 27, 28,
        30, 32, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48] := by
    decide
  intro i hi hni
  exact hforced i.val (hsub i hi hni)

theorem splitTile_sound (mines : List Bool)
    (h : splitTile.AssignmentConsistent mines) :
    FixedBoundary mines [3, 21, 27, 45] ∧
      bit mines 3 = bit mines 45 ∧ bit mines 21 = bit mines 27 ∧
      bit mines 3 + bit mines 21 = 1 := by
  have e8 := clue_at (b := splitTile) h rfl rfl (r := 1) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := splitTile) h rfl rfl (r := 1) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := splitTile) h rfl rfl (r := 1) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have e16 := clue_at (b := splitTile) h rfl rfl (r := 2) (c := 2) (k := f3)
    (by decide) (by decide) (by rfl)
  have e18 := clue_at (b := splitTile) h rfl rfl (r := 2) (c := 4) (k := f3)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := splitTile) h rfl rfl (r := 3) (c := 1) (k := f5)
    (by decide) (by decide) (by rfl)
  have e24 := clue_at (b := splitTile) h rfl rfl (r := 3) (c := 3) (k := f2)
    (by decide) (by decide) (by rfl)
  have e26 := clue_at (b := splitTile) h rfl rfl (r := 3) (c := 5) (k := f5)
    (by decide) (by decide) (by rfl)
  have e30 := clue_at (b := splitTile) h rfl rfl (r := 4) (c := 2) (k := f3)
    (by decide) (by decide) (by rfl)
  have e32 := clue_at (b := splitTile) h rfl rfl (r := 4) (c := 4) (k := f3)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := splitTile) h rfl rfl (r := 5) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e38 := clue_at (b := splitTile) h rfl rfl (r := 5) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := splitTile) h rfl rfl (r := 5) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have z8 := clue_bit_zero (b := splitTile) h (idx := 8) (by decide) (by rfl)
  have z10 := clue_bit_zero (b := splitTile) h (idx := 10) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := splitTile) h (idx := 12) (by decide) (by rfl)
  have z16 := clue_bit_zero (b := splitTile) h (idx := 16) (by decide) (by rfl)
  have z18 := clue_bit_zero (b := splitTile) h (idx := 18) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := splitTile) h (idx := 22) (by decide) (by rfl)
  have z24 := clue_bit_zero (b := splitTile) h (idx := 24) (by decide) (by rfl)
  have z26 := clue_bit_zero (b := splitTile) h (idx := 26) (by decide) (by rfl)
  have z30 := clue_bit_zero (b := splitTile) h (idx := 30) (by decide) (by rfl)
  have z32 := clue_bit_zero (b := splitTile) h (idx := 32) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := splitTile) h (idx := 36) (by decide) (by rfl)
  have z38 := clue_bit_zero (b := splitTile) h (idx := 38) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := splitTile) h (idx := 40) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [z16] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [z16, z18] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [z18] at e12
  rw [localCount_interior_bits mines (r := 2) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e16
  rw [z8, z10, z22, z24] at e16
  rw [localCount_interior_bits mines (r := 2) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e18
  rw [z10, z12, z24, z26] at e18
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [z16, z30] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e24
  rw [z16, z18, z30, z32] at e24
  rw [localCount_interior_bits mines (r := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e26
  rw [z18, z32] at e26
  rw [localCount_interior_bits mines (r := 4) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e30
  rw [z22, z24, z36, z38] at e30
  rw [localCount_interior_bits mines (r := 4) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e32
  rw [z24, z26, z38, z40] at e32
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [z30] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e38
  rw [z30, z32] at e38
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  rw [z32] at e40
  norm_num at e8 e10 e12 e16 e18 e22 e24 e26 e30 e32 e36 e38 e40
  have f8 := force_ones_from_sum mines [0, 1, 2, 7, 9, 14, 15]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h0 := f8 0 (by decide)
  have h1 := f8 1 (by decide)
  have h2 := f8 2 (by decide)
  have h7 := f8 7 (by decide)
  have h9 := f8 9 (by decide)
  have h14 := f8 14 (by decide)
  have h15 := f8 15 (by decide)
  have f12 := force_ones_from_sum mines [4, 5, 6, 11, 13, 19, 20]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h4 := f12 4 (by decide)
  have h5 := f12 5 (by decide)
  have h6 := f12 6 (by decide)
  have h11 := f12 11 (by decide)
  have h13 := f12 13 (by decide)
  have h19 := f12 19 (by decide)
  have h20 := f12 20 (by decide)
  have f36 := force_ones_from_sum mines [28, 29, 35, 37, 42, 43, 44]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h28 := f36 28 (by decide)
  have h29 := f36 29 (by decide)
  have h35 := f36 35 (by decide)
  have h37 := f36 37 (by decide)
  have h42 := f36 42 (by decide)
  have h43 := f36 43 (by decide)
  have h44 := f36 44 (by decide)
  have f40 := force_ones_from_sum mines [33, 34, 39, 41, 46, 47, 48]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h33 := f40 33 (by decide)
  have h34 := f40 34 (by decide)
  have h39 := f40 39 (by decide)
  have h41 := f40 41 (by decide)
  have h46 := f40 46 (by decide)
  have h47 := f40 47 (by decide)
  have h48 := f40 48 (by decide)
  simp only [h2, h4, h9, h11] at e10
  simp only [h9, h15] at e16
  simp only [h11, h19] at e18
  simp only [h14, h15, h28, h29] at e22
  simp only [h19, h20, h33, h34] at e26
  simp only [h29, h37] at e30
  simp only [h33, h39] at e32
  simp only [h37, h39, h44, h46] at e38
  have hforced : ∀ i, i ∈ [0, 1, 2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 19, 20, 28, 29,
      33, 34, 35, 37, 39, 41, 42, 43, 44, 46, 47, 48] → bit mines i = 1 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> assumption
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [3, 21, 27, 45] →
      i.val ∈ [0, 1, 2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 19, 20, 28, 29, 33, 34, 35, 37,
        39, 41, 42, 43, 44, 46, 47, 48] := by
    decide
  have hfixed : FixedBoundary mines [3, 21, 27, 45] := by
    intro i hi hni
    exact hforced i.val (hsub i hi hni)
  refine ⟨hfixed, ?_⟩
  clear e8 e12 e36 e40 h0 h1 h2 h7 h9 h14 h15 h4 h5 h6 h11 h13 h19 h20 h28 h29 h35 h37
    h42 h43 h44 h33 h34 h39 h41 h46 h47 h48 z8 z10 z12 z16 z18 z22 z24 z26 z30 z32 z36
    z38 z40 f8 f40 f12 f36 hforced hsub hfixed h
  have b3 := bit_le_one mines 3
  have b17 := bit_le_one mines 17
  have b21 := bit_le_one mines 21
  have b23 := bit_le_one mines 23
  have b25 := bit_le_one mines 25
  have b27 := bit_le_one mines 27
  have b31 := bit_le_one mines 31
  have b45 := bit_le_one mines 45
  omega

theorem clauseTile_sound (mines : List Bool)
    (h : clauseTile.AssignmentConsistent mines) :
    FixedBoundary mines [3, 21, 27] ∧
      bit mines 3 + bit mines 21 + bit mines 27 = 1 := by
  have e8 := clue_at (b := clauseTile) h rfl rfl (r := 1) (c := 1) (k := f7)
    (by decide) (by decide) (by rfl)
  have e9 := clue_at (b := clauseTile) h rfl rfl (r := 1) (c := 2) (k := f5)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := clauseTile) h rfl rfl (r := 1) (c := 3) (k := f5)
    (by decide) (by decide) (by rfl)
  have e11 := clue_at (b := clauseTile) h rfl rfl (r := 1) (c := 4) (k := f5)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := clauseTile) h rfl rfl (r := 1) (c := 5) (k := f7)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := clauseTile) h rfl rfl (r := 3) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e24 := clue_at (b := clauseTile) h rfl rfl (r := 3) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e26 := clue_at (b := clauseTile) h rfl rfl (r := 3) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e29 := clue_at (b := clauseTile) h rfl rfl (r := 4) (c := 1) (k := f4)
    (by decide) (by decide) (by rfl)
  have e33 := clue_at (b := clauseTile) h rfl rfl (r := 4) (c := 5) (k := f4)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := clauseTile) h rfl rfl (r := 5) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e37 := clue_at (b := clauseTile) h rfl rfl (r := 5) (c := 2) (k := f6)
    (by decide) (by decide) (by rfl)
  have e39 := clue_at (b := clauseTile) h rfl rfl (r := 5) (c := 4) (k := f6)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := clauseTile) h rfl rfl (r := 5) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have z8 := clue_bit_zero (b := clauseTile) h (idx := 8) (by decide) (by rfl)
  have z9 := clue_bit_zero (b := clauseTile) h (idx := 9) (by decide) (by rfl)
  have z10 := clue_bit_zero (b := clauseTile) h (idx := 10) (by decide) (by rfl)
  have z11 := clue_bit_zero (b := clauseTile) h (idx := 11) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := clauseTile) h (idx := 12) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := clauseTile) h (idx := 22) (by decide) (by rfl)
  have z26 := clue_bit_zero (b := clauseTile) h (idx := 26) (by decide) (by rfl)
  have z29 := clue_bit_zero (b := clauseTile) h (idx := 29) (by decide) (by rfl)
  have z33 := clue_bit_zero (b := clauseTile) h (idx := 33) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := clauseTile) h (idx := 36) (by decide) (by rfl)
  have z37 := clue_bit_zero (b := clauseTile) h (idx := 37) (by decide) (by rfl)
  have z39 := clue_bit_zero (b := clauseTile) h (idx := 39) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := clauseTile) h (idx := 40) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [z9] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e9
  rw [z8, z10] at e9
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [z9, z11] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e11
  rw [z10, z12] at e11
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [z11] at e12
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [z29] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e24
  rw [localCount_interior_bits mines (r := 3) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e26
  rw [z33] at e26
  rw [localCount_interior_bits mines (r := 4) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e29
  rw [z22, z36, z37] at e29
  rw [localCount_interior_bits mines (r := 4) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e33
  rw [z26, z39, z40] at e33
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [z29, z37] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e37
  rw [z29, z36] at e37
  rw [localCount_interior_bits mines (r := 5) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e39
  rw [z33, z40] at e39
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  rw [z33, z39] at e40
  norm_num at e8 e9 e10 e11 e12 e22 e24 e26 e29 e33 e36 e37 e39 e40
  have f8 := force_ones_from_sum mines [0, 1, 2, 7, 14, 15, 16]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h0 := f8 0 (by decide)
  have h1 := f8 1 (by decide)
  have h2 := f8 2 (by decide)
  have h7 := f8 7 (by decide)
  have h14 := f8 14 (by decide)
  have h15 := f8 15 (by decide)
  have h16 := f8 16 (by decide)
  have f12 := force_ones_from_sum mines [4, 5, 6, 13, 18, 19, 20]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h4 := f12 4 (by decide)
  have h5 := f12 5 (by decide)
  have h6 := f12 6 (by decide)
  have h13 := f12 13 (by decide)
  have h18 := f12 18 (by decide)
  have h19 := f12 19 (by decide)
  have h20 := f12 20 (by decide)
  have f36 := force_ones_from_sum mines [28, 30, 35, 42, 43, 44]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h28 := f36 28 (by decide)
  have h30 := f36 30 (by decide)
  have h35 := f36 35 (by decide)
  have h42 := f36 42 (by decide)
  have h43 := f36 43 (by decide)
  have h44 := f36 44 (by decide)
  simp only [h30, h43, h44] at e37
  have f37 := force_ones_from_sum mines [31, 38, 45]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h31 := f37 31 (by decide)
  have h38 := f37 38 (by decide)
  have h45 := f37 45 (by decide)
  simp only [h31, h38, h45] at e39
  have f39 := force_ones_from_sum mines [32, 46, 47]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h32 := f39 32 (by decide)
  have h46 := f39 46 (by decide)
  have h47 := f39 47 (by decide)
  simp only [h32, h46, h47] at e40
  have f40 := force_ones_from_sum mines [34, 41, 48]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h34 := f40 34 (by decide)
  have h41 := f40 41 (by decide)
  have h48 := f40 48 (by decide)
  simp only [h1, h2, h15, h16] at e9
  simp only [h2, h4, h16, h18] at e10
  simp only [h4, h5, h18, h19] at e11
  simp only [h14, h15, h16, h28, h30] at e22
  simp only [h16, h18, h30, h31, h32] at e24
  simp only [h18, h19, h20, h32, h34] at e26
  simp only [h28, h30, h35] at e29
  simp only [h32, h34, h41] at e33
  have hforced : ∀ i, i ∈ [0, 1, 2, 4, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 28, 30,
      31, 32, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 48] → bit mines i = 1 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> assumption
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [3, 21, 27] →
      i.val ∈ [0, 1, 2, 4, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 28, 30, 31, 32, 34, 35,
        38, 41, 42, 43, 44, 45, 46, 47, 48] := by
    decide
  have hfixed : FixedBoundary mines [3, 21, 27] := by
    intro i hi hni
    exact hforced i.val (hsub i hi hni)
  refine ⟨hfixed, ?_⟩
  clear e8 e12 e36 e37 e39 e40 h0 h1 h2 h7 h14 h15 h16 h4 h5 h6 h13 h18 h19 h20 h28 h30
    h35 h42 h43 h44 h31 h38 h45 h32 h46 h47 h34 h41 h48 z8 z9 z10 z11 z12 z22 z26 z29 z33
    z36 z37 z39 z40 f36 f37 f39 f8 f40 f12 hforced hsub hfixed h
  have b3 := bit_le_one mines 3
  have b17 := bit_le_one mines 17
  have b21 := bit_le_one mines 21
  have b23 := bit_le_one mines 23
  have b25 := bit_le_one mines 25
  have b27 := bit_le_one mines 27
  omega

theorem turnTile_sound (mines : List Bool)
    (h : turnTile.AssignmentConsistent mines) :
    FixedBoundary mines [3, 21] ∧ bit mines 3 + bit mines 21 = 1 := by
  have e8 := clue_at (b := turnTile) h rfl rfl (r := 1) (c := 1) (k := f8)
    (by decide) (by decide) (by rfl)
  have e10 := clue_at (b := turnTile) h rfl rfl (r := 1) (c := 3) (k := f6)
    (by decide) (by decide) (by rfl)
  have e11 := clue_at (b := turnTile) h rfl rfl (r := 1) (c := 4) (k := f4)
    (by decide) (by decide) (by rfl)
  have e12 := clue_at (b := turnTile) h rfl rfl (r := 1) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e19 := clue_at (b := turnTile) h rfl rfl (r := 2) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e22 := clue_at (b := turnTile) h rfl rfl (r := 3) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e24 := clue_at (b := turnTile) h rfl rfl (r := 3) (c := 3) (k := f7)
    (by decide) (by decide) (by rfl)
  have e29 := clue_at (b := turnTile) h rfl rfl (r := 4) (c := 1) (k := f4)
    (by decide) (by decide) (by rfl)
  have e33 := clue_at (b := turnTile) h rfl rfl (r := 4) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have e36 := clue_at (b := turnTile) h rfl rfl (r := 5) (c := 1) (k := f6)
    (by decide) (by decide) (by rfl)
  have e37 := clue_at (b := turnTile) h rfl rfl (r := 5) (c := 2) (k := f6)
    (by decide) (by decide) (by rfl)
  have e39 := clue_at (b := turnTile) h rfl rfl (r := 5) (c := 4) (k := f6)
    (by decide) (by decide) (by rfl)
  have e40 := clue_at (b := turnTile) h rfl rfl (r := 5) (c := 5) (k := f6)
    (by decide) (by decide) (by rfl)
  have z10 := clue_bit_zero (b := turnTile) h (idx := 10) (by decide) (by rfl)
  have z11 := clue_bit_zero (b := turnTile) h (idx := 11) (by decide) (by rfl)
  have z12 := clue_bit_zero (b := turnTile) h (idx := 12) (by decide) (by rfl)
  have z19 := clue_bit_zero (b := turnTile) h (idx := 19) (by decide) (by rfl)
  have z22 := clue_bit_zero (b := turnTile) h (idx := 22) (by decide) (by rfl)
  have z29 := clue_bit_zero (b := turnTile) h (idx := 29) (by decide) (by rfl)
  have z33 := clue_bit_zero (b := turnTile) h (idx := 33) (by decide) (by rfl)
  have z36 := clue_bit_zero (b := turnTile) h (idx := 36) (by decide) (by rfl)
  have z37 := clue_bit_zero (b := turnTile) h (idx := 37) (by decide) (by rfl)
  have z39 := clue_bit_zero (b := turnTile) h (idx := 39) (by decide) (by rfl)
  have z40 := clue_bit_zero (b := turnTile) h (idx := 40) (by decide) (by rfl)
  rw [localCount_interior_bits mines (r := 1) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e8
  rw [localCount_interior_bits mines (r := 1) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e10
  rw [z11] at e10
  rw [localCount_interior_bits mines (r := 1) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e11
  rw [z10, z12, z19] at e11
  rw [localCount_interior_bits mines (r := 1) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e12
  rw [z11, z19] at e12
  rw [localCount_interior_bits mines (r := 2) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e19
  rw [z11, z12] at e19
  rw [localCount_interior_bits mines (r := 3) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e22
  rw [z29] at e22
  rw [localCount_interior_bits mines (r := 3) (c := 3) (by omega) (by omega) (by omega) (by omega)] at e24
  rw [localCount_interior_bits mines (r := 4) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e29
  rw [z22, z36, z37] at e29
  rw [localCount_interior_bits mines (r := 4) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e33
  rw [z39, z40] at e33
  rw [localCount_interior_bits mines (r := 5) (c := 1) (by omega) (by omega) (by omega) (by omega)] at e36
  rw [z29, z37] at e36
  rw [localCount_interior_bits mines (r := 5) (c := 2) (by omega) (by omega) (by omega) (by omega)] at e37
  rw [z29, z36] at e37
  rw [localCount_interior_bits mines (r := 5) (c := 4) (by omega) (by omega) (by omega) (by omega)] at e39
  rw [z33, z40] at e39
  rw [localCount_interior_bits mines (r := 5) (c := 5) (by omega) (by omega) (by omega) (by omega)] at e40
  rw [z33, z39] at e40
  norm_num at e8 e10 e11 e12 e19 e22 e24 e29 e33 e36 e37 e39 e40
  have f8 := force_ones_from_sum mines [0, 1, 2, 7, 9, 14, 15, 16]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h0 := f8 0 (by decide)
  have h1 := f8 1 (by decide)
  have h2 := f8 2 (by decide)
  have h7 := f8 7 (by decide)
  have h9 := f8 9 (by decide)
  have h14 := f8 14 (by decide)
  have h15 := f8 15 (by decide)
  have h16 := f8 16 (by decide)
  have f12 := force_ones_from_sum mines [4, 5, 6, 13, 18, 20]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h4 := f12 4 (by decide)
  have h5 := f12 5 (by decide)
  have h6 := f12 6 (by decide)
  have h13 := f12 13 (by decide)
  have h18 := f12 18 (by decide)
  have h20 := f12 20 (by decide)
  simp only [h13, h18, h20] at e19
  have f19 := force_ones_from_sum mines [25, 26, 27]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h25 := f19 25 (by decide)
  have h26 := f19 26 (by decide)
  have h27 := f19 27 (by decide)
  simp only [h25, h26, h27] at e33
  have f33 := force_ones_from_sum mines [32, 34, 41]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h32 := f33 32 (by decide)
  have h34 := f33 34 (by decide)
  have h41 := f33 41 (by decide)
  have f36 := force_ones_from_sum mines [28, 30, 35, 42, 43, 44]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h28 := f36 28 (by decide)
  have h30 := f36 30 (by decide)
  have h35 := f36 35 (by decide)
  have h42 := f36 42 (by decide)
  have h43 := f36 43 (by decide)
  have h44 := f36 44 (by decide)
  simp only [h30, h43, h44] at e37
  have f37 := force_ones_from_sum mines [31, 38, 45]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h31 := f37 31 (by decide)
  have h38 := f37 38 (by decide)
  have h45 := f37 45 (by decide)
  simp only [h31, h32, h38, h45] at e39
  have f39 := force_ones_from_sum mines [46, 47]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h46 := f39 46 (by decide)
  have h47 := f39 47 (by decide)
  simp only [h32, h34, h41, h46, h47] at e40
  have f40 := force_ones_from_sum mines [48]
    (by simp [List.sum_cons, List.sum_nil]; omega)
  have h48 := f40 48 (by decide)
  simp only [h2, h4, h9, h16, h18] at e10
  simp only [h4, h5, h18] at e11
  simp only [h14, h15, h16, h28, h30] at e22
  simp only [h16, h18, h25, h30, h31, h32] at e24
  simp only [h28, h30, h35] at e29
  have hforced : ∀ i, i ∈ [0, 1, 2, 4, 5, 6, 7, 9, 13, 14, 15, 16, 18, 20, 25, 26,
      27, 28, 30, 31, 32, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 48] → bit mines i = 1 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsub : ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [3, 21] →
      i.val ∈ [0, 1, 2, 4, 5, 6, 7, 9, 13, 14, 15, 16, 18, 20, 25, 26, 27, 28, 30, 31,
        32, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 48] := by
    decide
  have hfixed : FixedBoundary mines [3, 21] := by
    intro i hi hni
    exact hforced i.val (hsub i hi hni)
  refine ⟨hfixed, ?_⟩
  clear e8 e12 e19 e33 e36 e37 e39 e40 h0 h1 h2 h7 h9 h14 h15 h16 h4 h5 h6 h13 h18 h20
    h25 h26 h27 h32 h34 h41 h28 h30 h35 h42 h43 h44 h31 h38 h45 h46 h47 h48 z10 z11 z12
    z19 z22 z29 z33 z36 z37 z39 z40 f33 f36 f37 f39 f8 f40 f12 f19 hforced hsub hfixed h
  have b3 := bit_le_one mines 3
  have b17 := bit_le_one mines 17
  have b21 := bit_le_one mines 21
  have b23 := bit_le_one mines 23
  omega

private lemma fixed_top_bool {mines : List Bool} {ports : List Nat}
    (hf : FixedBoundary mines ports) (h : 3 ∉ ports) :
    (portBits mines).top = true := by
  have hb := fixedBoundary_one hf ⟨3, by decide⟩ (by decide) h
  exact (bit_eq_one_iff mines 3).1 hb

private lemma fixed_right_bool {mines : List Bool} {ports : List Nat}
    (hf : FixedBoundary mines ports) (h : 27 ∉ ports) :
    (portBits mines).right = true := by
  have hb := fixedBoundary_one hf ⟨27, by decide⟩ (by decide) h
  exact (bit_eq_one_iff mines 27).1 hb

private lemma fixed_bottom_bool {mines : List Bool} {ports : List Nat}
    (hf : FixedBoundary mines ports) (h : 45 ∉ ports) :
    (portBits mines).bottom = true := by
  have hb := fixedBoundary_one hf ⟨45, by decide⟩ (by decide) h
  exact (bit_eq_one_iff mines 45).1 hb

private lemma fixed_left_bool {mines : List Bool} {ports : List Nat}
    (hf : FixedBoundary mines ports) (h : 21 ∉ ports) :
    (portBits mines).left = true := by
  have hb := fixedBoundary_one hf ⟨21, by decide⟩ (by decide) h
  exact (bit_eq_one_iff mines 21).1 hb

private lemma getD_toNat_eq_bit (mines : List Bool) (idx : Nat) :
    (mines.getD idx false).toNat = bit mines idx := by
  cases h : mines.getD idx false <;>
    simp only [bit, h, ite_true] <;> rfl

private lemma bool_eq_of_bit_eq (mines : List Bool) {i j : Nat}
    (h : bit mines i = bit mines j) :
    mines.getD i false = mines.getD j false := by
  cases hi : mines.getD i false <;> cases hj : mines.getD j false
  · rfl
  · simp only [bit, hi, hj] at h; contradiction
  · simp only [bit, hi, hj] at h; contradiction
  · rfl

lemma emptyTile_fullRel (mines : List Bool)
    (h : emptyTile.AssignmentConsistent mines) :
    Tile.empty.fullRel (portBits mines) := by
  have hf := emptyTile_sound mines h
  refine ⟨trivial, ?_⟩
  intro d _
  cases d
  · exact fixed_top_bool hf (by decide)
  · exact fixed_right_bool hf (by decide)
  · exact fixed_bottom_bool hf (by decide)
  · exact fixed_left_bool hf (by decide)

lemma terminalTile_fullRel (mines : List Bool)
    (h : terminalTile.AssignmentConsistent mines) :
    (Tile.terminal .right).fullRel (portBits mines) := by
  have hf := terminalTile_sound mines h
  refine ⟨trivial, ?_⟩
  intro d hd
  cases d <;> simp [Tile.active] at hd ⊢
  · exact fixed_top_bool hf (by decide)
  · exact fixed_bottom_bool hf (by decide)
  · exact fixed_left_bool hf (by decide)

lemma straightTile_fullRel (mines : List Bool)
    (h : straightTile.AssignmentConsistent mines) :
    (Tile.straight .horizontal).fullRel (portBits mines) := by
  have hs := straightTile_sound mines h
  have hf := hs.1
  refine ⟨?_, ?_⟩
  · simp only [Tile.rel, portBits]
    rw [getD_toNat_eq_bit, getD_toNat_eq_bit]
    omega
  · intro d hd
    cases d <;> simp [Tile.active] at hd ⊢
    · exact fixed_top_bool hf (by decide)
    · exact fixed_bottom_bool hf (by decide)

lemma splitTile_fullRel (mines : List Bool)
    (h : splitTile.AssignmentConsistent mines) :
    Tile.split.fullRel (portBits mines) := by
  have hs := splitTile_sound mines h
  have hf := hs.1
  refine ⟨?_, ?_⟩
  · simp only [Tile.rel, portBits] at hs ⊢
    rcases hs with ⟨_, h3, h21, hsum⟩
    refine ⟨bool_eq_of_bit_eq mines h3, bool_eq_of_bit_eq mines h21, ?_⟩
    rw [getD_toNat_eq_bit, getD_toNat_eq_bit]
    omega
  · intro d hd
    simp [Tile.active] at hd

lemma clauseTile_fullRel (mines : List Bool)
    (h : clauseTile.AssignmentConsistent mines) :
    (Tile.clause .bottom).fullRel (portBits mines) := by
  have hs := clauseTile_sound mines h
  have hf := hs.1
  refine ⟨?_, ?_⟩
  · simp only [Tile.rel, clausePortSum, portBits] at hs ⊢
    rw [getD_toNat_eq_bit, getD_toNat_eq_bit, getD_toNat_eq_bit]
    omega
  · intro d hd
    cases d <;> simp [Tile.active] at hd ⊢
    · exact fixed_bottom_bool hf (by decide)

lemma turnTile_fullRel (mines : List Bool)
    (h : turnTile.AssignmentConsistent mines) :
    (Tile.turn .top .left).fullRel (portBits mines) := by
  have hs := turnTile_sound mines h
  have hf := hs.1
  refine ⟨?_, ?_⟩
  · simp only [Tile.rel, portBits, Ports.get] at hs ⊢
    rw [getD_toNat_eq_bit, getD_toNat_eq_bit]
    omega
  · intro d hd
    cases d <;> simp [Tile.active] at hd ⊢
    · exact fixed_right_bool hf (by decide)
    · exact fixed_bottom_bool hf (by decide)

lemma emptyTile_complete {p : Ports} (hp : Tile.empty.fullRel p) :
    ∃ mines, emptyTile.AssignmentConsistent mines ∧ portBits mines = p := by
  rw [empty_fullRel_iff] at hp
  rcases p with ⟨top, right, bottom, left⟩
  simp only at hp
  rcases hp with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨emptyModel, emptyModel_consistent, portBits_emptyModel⟩

lemma terminalTile_complete {p : Ports} (hp : (Tile.terminal .right).fullRel p) :
    ∃ mines, terminalTile.AssignmentConsistent mines ∧ portBits mines = p := by
  have htop : p.top = true := hp.2 .top (by decide)
  have hbottom : p.bottom = true := hp.2 .bottom (by decide)
  have hleft : p.left = true := hp.2 .left (by decide)
  rcases p with ⟨top, right, bottom, left⟩
  simp only at htop hbottom hleft
  subst htop
  subst hbottom
  subst hleft
  cases right
  · exact ⟨terminalModel false, terminalModel_consistent false,
      portBits_terminalModel false⟩
  · exact ⟨terminalModel true, terminalModel_consistent true,
      portBits_terminalModel true⟩

lemma straightTile_complete {p : Ports}
    (hp : (Tile.straight .horizontal).fullRel p) :
    ∃ mines, straightTile.AssignmentConsistent mines ∧ portBits mines = p := by
  rw [straight_horizontal_fullRel_iff] at hp
  rcases hp with ⟨htop, hbottom, hlr | hlr⟩
  · rcases hlr with ⟨hleft, hright⟩
    rcases p with ⟨top, right, bottom, left⟩
    simp only at htop hbottom hleft hright
    subst htop; subst hbottom; subst hleft; subst hright
    exact ⟨straightModel false, straightModel_consistent false,
      portBits_straightModel false⟩
  · rcases hlr with ⟨hleft, hright⟩
    rcases p with ⟨top, right, bottom, left⟩
    simp only at htop hbottom hleft hright
    subst htop; subst hbottom; subst hleft; subst hright
    exact ⟨straightModel true, straightModel_consistent true,
      portBits_straightModel true⟩

lemma splitTile_complete {p : Ports} (hp : Tile.split.fullRel p) :
    ∃ mines, splitTile.AssignmentConsistent mines ∧ portBits mines = p := by
  have hrel := hp.1
  rw [split_rel_iff] at hrel
  rcases hrel with ⟨ht, hb, hl, hr⟩ | ⟨ht, hb, hl, hr⟩
  · rcases p with ⟨top, right, bottom, left⟩
    simp only at ht hb hl hr
    subst ht; subst hb; subst hl; subst hr
    exact ⟨splitModel true, splitModel_consistent true, portBits_splitModel true⟩
  · rcases p with ⟨top, right, bottom, left⟩
    simp only at ht hb hl hr
    subst ht; subst hb; subst hl; subst hr
    exact ⟨splitModel false, splitModel_consistent false, portBits_splitModel false⟩

lemma clauseTile_complete {p : Ports}
    (hp : (Tile.clause .bottom).fullRel p) :
    ∃ mines, clauseTile.AssignmentConsistent mines ∧ portBits mines = p := by
  rw [clause_bottom_fullRel_iff] at hp
  rcases hp with ⟨hbottom, hsum⟩
  rcases p with ⟨top, right, bottom, left⟩
  simp only at hbottom hsum
  subst hbottom
  refine ⟨clauseModel left top right, ?_, ?_⟩
  · apply clauseModel_consistent
    omega
  · rw [portBits_clauseModel]

lemma turnTile_complete {p : Ports}
    (hp : (Tile.turn .top .left).fullRel p) :
    ∃ mines, turnTile.AssignmentConsistent mines ∧ portBits mines = p := by
  have hsum := hp.1
  have hright := hp.2 .right (by decide)
  have hbottom := hp.2 .bottom (by decide)
  rcases p with ⟨top, right, bottom, left⟩
  simp only [Tile.rel, Ports.get] at hsum
  subst hright
  subst hbottom
  cases top <;> cases left <;> simp_all
  · exact ⟨turnModel false, turnModel_consistent false, portBits_turnModel false⟩
  · exact ⟨turnModel true, turnModel_consistent true, portBits_turnModel true⟩

end MinesweeperStatement
