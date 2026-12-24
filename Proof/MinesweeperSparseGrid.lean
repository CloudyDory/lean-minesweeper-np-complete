import Proof.MinesweeperGridBlocks
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Compact row-table representation of fixed scan grids

The concrete scan blocks are sparse `84 × 84` grids: only a few hundred of
their cells are nonempty, while the rest are `.empty`.  Representing such a
grid as one large nested match makes each local proof re-normalize a large
decision tree.  This module instead stores nonempty cells in sorted row
buckets and proves the reusable lookup, local-relation, and gap lemmas once.

The row table is also used by the concrete-block generator for the packed
boundary-port witnesses, so all three scan kinds share the same proof engine.
-/

namespace MinesweeperGrid

instance (kind : ScanKind) (x s x' s' : Bool) :
    Decidable (kind.Rel x s x' s') := by
  cases kind <;> unfold ScanKind.Rel <;> infer_instance

instance (grid : Grid scanBlockStride scanBlockStride) :
    Decidable (BlockOuterPortsOnly grid) := by
  unfold BlockOuterPortsOnly
  infer_instance

/-- Compact data for one nonempty scan-block cell. -/
structure ScanCell where
  col : Nat
  tile : Tile
  spec : Nat
  deriving DecidableEq, Repr

/-- Compact data for one nonempty row of a scan block. -/
structure ScanRow where
  row : Nat
  cells : List ScanCell
  deriving DecidableEq, Repr

/-- Linear association-list lookup by a natural-valued key. -/
def lookupBy {α : Type} (key : α → Nat) (k : Nat) : List α → Option α
  | [] => none
  | x :: xs => if key x = k then some x else lookupBy key k xs

theorem lookupBy_eq_some_key {α : Type} {key : α → Nat} {k : Nat}
    {xs : List α} {x : α} (h : lookupBy key k xs = some x) : key x = k := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [lookupBy] at h
      split_ifs at h with hy
      · cases h
        exact hy
      · exact ih h

theorem lookupBy_eq_some_mem {α : Type} {key : α → Nat} {k : Nat}
    {xs : List α} {x : α} (h : lookupBy key k xs = some x) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [lookupBy] at h
      split_ifs at h with hy
      · cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih h)

/-- Every entry in the tail is strictly greater than the head key. -/
def HeadLtBy {α : Type} (key : α → Nat) (x : α) : List α → Prop
  | [] => True
  | y :: ys => key x < key y ∧ HeadLtBy key x ys

/-- A list is strictly increasing under `key`. -/
def SortedBy {α : Type} (key : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => HeadLtBy key x xs ∧ SortedBy key xs

theorem headLtBy_of_mem {α : Type} {key : α → Nat} {x y : α} {xs : List α}
    (h : HeadLtBy key x xs) (hy : y ∈ xs) : key x < key y := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
      rcases List.mem_cons.mp hy with rfl | htail
      · exact h.1
      · exact ih h.2 htail

theorem lookupBy_eq_some_of_mem_sorted {α : Type} {key : α → Nat} {k : Nat}
    {xs : List α} {x : α} (hs : SortedBy key xs) (hx : x ∈ xs) (hk : key x = k) :
    lookupBy key k xs = some x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | htail
      · simp [lookupBy, hk]
      · have hlt : key y < key x := headLtBy_of_mem hs.1 htail
        have hne : key y ≠ k := by omega
        simp only [lookupBy, if_neg hne]
        exact ih hs.2 htail

/-- Executable strict-sortedness check. -/
def sortedByB {α : Type} (key : α → Nat) : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (key x < key y)) && sortedByB key xs

theorem headLtBy_of_all_true {α : Type} {key : α → Nat} {x : α} {xs : List α}
    (h : xs.all (fun y => decide (key x < key y)) = true) : HeadLtBy key x xs := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ⟨of_decide_eq_true h.1, ih h.2⟩

theorem sortedBy_of_sortedByB {α : Type} {key : α → Nat} {xs : List α}
    (h : sortedByB key xs = true) : SortedBy key xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      simp only [sortedByB, Bool.and_eq_true] at h
      exact ⟨headLtBy_of_all_true h.1, ih h.2⟩

theorem sortedByB_of_sortedBy {α : Type} {key : α → Nat} {xs : List α}
    (h : SortedBy key xs) : sortedByB key xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sortedByB, List.all_eq_true, Bool.and_eq_true]
      refine ⟨?_, ih h.2⟩
      intro y hy
      exact decide_eq_true (headLtBy_of_mem h.1 hy)

/-- Lookup a nonempty cell in sorted row buckets. -/
def lookupCell (rows : List ScanRow) (r c : Nat) : Option ScanCell :=
  match lookupBy ScanRow.row r rows with
  | none => none
  | some row => lookupBy ScanCell.col c row.cells

theorem lookupCell_eq_some_row {rows : List ScanRow} {r c : Nat} {cell : ScanCell}
    (h : lookupCell rows r c = some cell) : cell.col = c := by
  unfold lookupCell at h
  cases hrow : lookupBy ScanRow.row r rows with
  | none => simp [hrow] at h
  | some row =>
      simp only [hrow] at h
      exact lookupBy_eq_some_key h

theorem lookupCell_eq_some_mem {rows : List ScanRow} {r c : Nat} {cell : ScanCell}
    (h : lookupCell rows r c = some cell) :
    ∃ row ∈ rows, cell ∈ row.cells ∧ row.row = r ∧ cell.col = c := by
  unfold lookupCell at h
  cases hrow : lookupBy ScanRow.row r rows with
  | none => simp [hrow] at h
  | some row =>
      simp only [hrow] at h
      refine ⟨row, lookupBy_eq_some_mem hrow, lookupBy_eq_some_mem h,
        lookupBy_eq_some_key hrow, lookupBy_eq_some_key h⟩

theorem lookupCell_eq_some_of_mem {rows : List ScanRow}
    (hrows : SortedBy ScanRow.row rows)
    (hcols : ∀ row ∈ rows, SortedBy ScanCell.col row.cells)
    {row : ScanRow} (hrow : row ∈ rows)
    {cell : ScanCell} (hcell : cell ∈ row.cells) :
    lookupCell rows row.row cell.col = some cell := by
  have hr := lookupBy_eq_some_of_mem_sorted hrows hrow rfl
  simp only [lookupCell, hr]
  exact lookupBy_eq_some_of_mem_sorted (hcols row hrow) hcell rfl

/-- The sparse grid with dimensions fixed by the scan-block interface. -/
def rowsGrid (rows : List ScanRow) : Grid scanBlockStride scanBlockStride where
  tile := fun r c =>
    (lookupCell rows r.val c.val).map ScanCell.tile |>.getD .empty

/-- The packed port-specification stored at a coordinate (zero if empty). -/
def rowsSpec (rows : List ScanRow) (r c : Nat) : Nat :=
  (lookupCell rows r c).map ScanCell.spec |>.getD 0

/-- Read one bit from a packed root-mask vector. -/
def packedBitAt (mask idx : Nat) : Bool :=
  ((mask >>> idx) &&& 1) == 1

/-- Evaluate one packed literal/port code `(2 * root + parity)` at boundary
mask index `idx`. -/
def evalPackedCode (m : Nat → Nat) (idx code : Nat) : Bool :=
  let root := code / 2
  let parity := code % 2 == 1
  packedBitAt (m root) idx != parity

/-- Decode the four port codes packed in one cell specification. -/
def packedPorts (m : Nat → Nat) (idx spec : Nat) : Ports :=
  { top := evalPackedCode m idx (spec &&& 63)
    right := evalPackedCode m idx ((spec >>> 6) &&& 63)
    bottom := evalPackedCode m idx ((spec >>> 12) &&& 63)
    left := evalPackedCode m idx ((spec >>> 18) &&& 63) }

/-- The sixteen boundary tuples indexed by `(x, s, x', s')`. -/
def boundaryMaskIndex (x s xp sp : Bool) : Nat :=
  x.toNat * 8 + s.toNat * 4 + xp.toNat * 2 + sp.toNat

/-- Port assignment obtained by evaluating the packed root masks and cell
specifications in a row table. -/
def rowsBits (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat) :
    PortAssignment (rowsGrid rows) :=
  fun r c => packedPorts rootMask idx (rowsSpec rows r.val c.val)

/-- The four port directions in a fixed order. -/
def allDirs : List Dir := [.top, .right, .bottom, .left]

@[simp] theorem mem_allDirs (d : Dir) : d ∈ allDirs := by
  cases d <;> simp [allDirs]

/-- Bit shift of a direction in the packed cell specification. -/
def dirShift : Dir → Nat
  | .top => 0
  | .right => 6
  | .bottom => 12
  | .left => 18

/-- Extract one packed port code from a cell specification. -/
def portCodeAt (spec : Nat) (d : Dir) : Nat :=
  (spec >>> dirShift d) &&& 63

/-- Coordinate of the cell across direction `d`. -/
def neighborCoord (r c : Nat) : Dir → Nat × Nat
  | .top => (r - 1, c)
  | .right => (r, c + 1)
  | .bottom => (r + 1, c)
  | .left => (r, c - 1)

/-- Whether the side in direction `d` faces another cell of the block. -/
def neighborInBounds (r c : Nat) : Dir → Bool
  | .top => decide (0 < r)
  | .right => decide (c + 1 < scanBlockStride)
  | .bottom => decide (r + 1 < scanBlockStride)
  | .left => decide (0 < c)

/-- Executable local tile-relation check. -/
def tileRelCheck (t : Tile) (p : Ports) : Bool :=
  decide (t.rel p)

theorem tileRelCheck_sound {t : Tile} {p : Ports} (h : tileRelCheck t p = true) :
    t.rel p :=
  of_decide_eq_true h

theorem bne_true_iff_exactlyOne (a b : Bool) :
    (a != b) = true ↔ ExactlyOne a b := by
  cases a <;> cases b <;> simp [ExactlyOne]

/-- Check that every active internal side of a cell meets a complementary
active side of its neighbor. -/
def stepCheck (rows : List ScanRow) (rootMask : Nat → Nat) (idx r : Nat)
    (cell : ScanCell) (d : Dir) : Bool :=
  if cell.tile.active d then
    if neighborInBounds r cell.col d then
      let nr := (neighborCoord r cell.col d).1
      let nc := (neighborCoord r cell.col d).2
      match lookupCell rows nr nc with
      | none => false
      | some other =>
          other.tile.active d.opposite &&
            ((packedPorts rootMask idx cell.spec).get d !=
              (packedPorts rootMask idx other.spec).get d.opposite)
    else
      true
  else
    true

/-- Executable checks for one nonempty cell. -/
def cellCheck (rows : List ScanRow) (rootMask : Nat → Nat) (idx r : Nat)
    (cell : ScanCell) : Bool :=
  decide (r < scanBlockStride) &&
    decide (cell.col < scanBlockStride) &&
    tileRelCheck cell.tile (packedPorts rootMask idx cell.spec) &&
    allDirs.all (stepCheck rows rootMask idx r cell)

/-- Executable local and gap checks for a complete compact block table. -/
def rowsCheck (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat) : Bool :=
  rows.all fun row =>
    decide (row.row < scanBlockStride) &&
      row.cells.all (cellCheck rows rootMask idx row.row)

theorem rowsCheck_row (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    {row : ScanRow} (hcheck : rowsCheck rows rootMask idx = true)
    (hrow : row ∈ rows) :
    row.row < scanBlockStride ∧
      row.cells.all (cellCheck rows rootMask idx row.row) = true := by
  have h := List.all_eq_true.mp hcheck row hrow
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, h.2⟩

theorem rowsCheck_cell (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    {row : ScanRow} {cell : ScanCell}
    (hcheck : rowsCheck rows rootMask idx = true)
    (hrow : row ∈ rows) (hcell : cell ∈ row.cells) :
    row.row < scanBlockStride ∧ cell.col < scanBlockStride ∧
      tileRelCheck cell.tile (packedPorts rootMask idx cell.spec) = true ∧
      ∀ d, stepCheck rows rootMask idx row.row cell d = true := by
  obtain ⟨hrowBound, hall⟩ := rowsCheck_row rows rootMask idx hcheck hrow
  have h := List.all_eq_true.mp hall cell hcell
  simp only [cellCheck, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨_, hcol⟩, hrel⟩, hsteps⟩
  refine ⟨hrowBound, of_decide_eq_true hcol, hrel, ?_⟩
  intro d
  exact List.all_eq_true.mp hsteps d (mem_allDirs d)

theorem stepCheck_active {rows : List ScanRow} {rootMask : Nat → Nat} {idx r : Nat}
    {cell : ScanCell} {d : Dir}
    (hcheck : stepCheck rows rootMask idx r cell d = true)
    (hactive : cell.tile.active d = true)
    (hbounds : neighborInBounds r cell.col d = true) :
    ∃ other : ScanCell,
      lookupCell rows (neighborCoord r cell.col d).1 (neighborCoord r cell.col d).2 =
        some other ∧
      other.tile.active d.opposite = true ∧
      ((packedPorts rootMask idx cell.spec).get d !=
        (packedPorts rootMask idx other.spec).get d.opposite) = true := by
  simp only [stepCheck, hactive, hbounds, ite_true] at hcheck
  cases hlookup : lookupCell rows
      (neighborCoord r cell.col d).1 (neighborCoord r cell.col d).2 with
  | none => simp [hlookup] at hcheck
  | some other =>
      simp only [hlookup, Bool.and_eq_true, Option.some.injEq] at hcheck ⊢
      exact ⟨other, rfl, hcheck.1, hcheck.2⟩

/-- Executable strict ordering of row buckets and their column entries. -/
def rowsSortedB (rows : List ScanRow) : Bool :=
  sortedByB ScanRow.row rows &&
    rows.all (fun row => sortedByB ScanCell.col row.cells)

theorem rowsSorted_of_B {rows : List ScanRow} (h : rowsSortedB rows = true) :
    SortedBy ScanRow.row rows ∧
      ∀ row ∈ rows, SortedBy ScanCell.col row.cells := by
  simp only [rowsSortedB, Bool.and_eq_true] at h
  refine ⟨sortedBy_of_sortedByB h.1, ?_⟩
  intro row hrow
  exact sortedBy_of_sortedByB (List.all_eq_true.mp h.2 row hrow)

/-- The compact-table checker implies local satisfaction for every cell. -/
theorem rowsGrid_localOK (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    (hcheck : rowsCheck rows rootMask idx = true) :
    (rowsGrid rows).LocalOK (rowsBits rows rootMask idx) := by
  intro r c
  unfold rowsGrid rowsBits rowsSpec
  cases hlookup : lookupCell rows r.val c.val with
  | none => simp [hlookup, Tile.rel]
  | some cell =>
      simp only [hlookup, Option.map_some, Option.getD_some]
      obtain ⟨row, hrow, hcell, _, _⟩ := lookupCell_eq_some_mem hlookup
      have hc := rowsCheck_cell rows rootMask idx hcheck hrow hcell
      exact tileRelCheck_sound hc.2.2.1

theorem rowsGrid_hgapOK (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    (hcheck : rowsCheck rows rootMask idx = true) :
    ∀ r c d, Grid.HGapOK (rowsGrid rows) (rowsBits rows rootMask idx) r c d := by
  intro r c d hc
  have hrowEq : r.val = r.val := rfl
  have hcolSucc : neighborCoord r.val c.val .right = (r.val, d.val) := by
    simp [neighborCoord, hc]
  cases hleft : lookupCell rows r.val c.val with
  | none =>
      have hltile : (rowsGrid rows).tile r c = .empty := by
        simp [rowsGrid, hleft]
      have hleftAct : ((rowsGrid rows).tile r c).active .right = false := by
        rw [hltile]
        rfl
      have hrightAct : ((rowsGrid rows).tile r d).active .left = false := by
        cases hright : lookupCell rows r.val d.val with
        | none =>
            have hrtile : (rowsGrid rows).tile r d = .empty := by
              simp [rowsGrid, hright]
            rw [hrtile]
            rfl
        | some y =>
            have hyTile : (rowsGrid rows).tile r d = y.tile := by
              simp [rowsGrid, hright]
            by_cases hyAct : y.tile.active .left = true
            · obtain ⟨row, hrow, hcell, hrow_eq, _⟩ :=
                lookupCell_eq_some_mem hright
              have hyStep := (rowsCheck_cell rows rootMask idx hcheck hrow hcell).2.2.2 .left
              have hyBounds : neighborInBounds row.row y.col .left = true := by
                have hycol : y.col = d.val := lookupCell_eq_some_row hright
                simp [neighborInBounds, hycol]
                omega
              have hyCoord : neighborCoord row.row y.col .left = (r.val, c.val) := by
                have hycol : y.col = d.val := lookupCell_eq_some_row hright
                simp [neighborCoord, hycol, hrow_eq]
                omega
              obtain ⟨_, hback, _, _⟩ := stepCheck_active hyStep hyAct hyBounds
              simp [hyCoord, hleft] at hback
            · cases ha : y.tile.active .left <;> simp_all
      rw [hleftAct, hrightAct]
      exact ⟨rfl, by simp⟩
  | some x =>
      have hxtile : (rowsGrid rows).tile r c = x.tile := by
        simp [rowsGrid, hleft]
      obtain ⟨row, hrow, hcell, hrow_eq, hxcol⟩ := lookupCell_eq_some_mem hleft
      have hxcol' : x.col = c.val := lookupCell_eq_some_row hleft
      have hxStep := (rowsCheck_cell rows rootMask idx hcheck hrow hcell).2.2.2 .right
      by_cases hxAct : x.tile.active .right = true
      · have hBounds : neighborInBounds row.row x.col .right = true := by
          simp only [neighborInBounds, decide_eq_true_eq]
          omega
        have hCoord : neighborCoord row.row x.col .right = (r.val, d.val) := by
          simp [neighborCoord, hrow_eq, hxcol', hc]
        obtain ⟨y, hyLookup, hyAct, hxne⟩ := stepCheck_active hxStep hxAct hBounds
        rw [hCoord] at hyLookup
        have hytile : (rowsGrid rows).tile r d = y.tile := by
          simp [rowsGrid, hyLookup]
        have hxBits : (rowsBits rows rootMask idx r c).right =
            (packedPorts rootMask idx x.spec).right := by
          simp [rowsBits, rowsSpec, hleft]
        have hyBits : (rowsBits rows rootMask idx r d).left =
            (packedPorts rootMask idx y.spec).left := by
          simp [rowsBits, rowsSpec, hyLookup]
        have hyAct' : y.tile.active .left = true := by simpa using hyAct
        have hxne' : ((packedPorts rootMask idx x.spec).right !=
            (packedPorts rootMask idx y.spec).left) = true := by simpa using hxne
        rw [hxtile, hytile, hxAct, hyAct']
        refine ⟨rfl, ?_⟩
        intro _
        rw [hxBits, hyBits]
        exact (bne_true_iff_exactlyOne _ _).mp hxne'
      · have hxFalse : x.tile.active .right = false := by
          cases h : x.tile.active .right <;> simp_all
        have hyFalse : ((rowsGrid rows).tile r d).active .left = false := by
          cases hright : lookupCell rows r.val d.val with
          | none =>
              have hrtile : (rowsGrid rows).tile r d = .empty := by
                simp [rowsGrid, hright]
              rw [hrtile]
              rfl
          | some y =>
              have hytile : (rowsGrid rows).tile r d = y.tile := by
                simp [rowsGrid, hright]
              by_cases hyAct : y.tile.active .left = true
              · obtain ⟨row2, hrow2, hcell2, hrow2_eq, _⟩ :=
                  lookupCell_eq_some_mem hright
                have hyStep := (rowsCheck_cell rows rootMask idx hcheck hrow2 hcell2).2.2.2 .left
                have hycol : y.col = d.val := lookupCell_eq_some_row hright
                have hyBounds : neighborInBounds row2.row y.col .left = true := by
                  simp [neighborInBounds, hycol]
                  omega
                have hyCoord : neighborCoord row2.row y.col .left = (r.val, c.val) := by
                  simp [neighborCoord, hycol, hrow2_eq]
                  omega
                obtain ⟨z, hzLookup, hzAct, _⟩ := stepCheck_active hyStep hyAct hyBounds
                rw [hyCoord] at hzLookup
                simp [hleft] at hzLookup
                have hbad : False := by
                  rw [← hzLookup] at hzAct
                  simpa [hxFalse] using hzAct
                exact False.elim hbad
              · cases ha : y.tile.active .left <;> simp_all
        rw [hxtile, hxFalse, hyFalse]
        exact ⟨rfl, by simp⟩

theorem rowsGrid_vgapOK (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    (hcheck : rowsCheck rows rootMask idx = true) :
    ∀ r s c, Grid.VGapOK (rowsGrid rows) (rowsBits rows rootMask idx) r s c := by
  intro r s c hs
  have hrowSucc : neighborCoord r.val c.val .bottom = (s.val, c.val) := by
    simp [neighborCoord, hs]
  cases htop : lookupCell rows r.val c.val with
  | none =>
      have httile : (rowsGrid rows).tile r c = .empty := by
        simp [rowsGrid, htop]
      have htopAct : ((rowsGrid rows).tile r c).active .bottom = false := by
        rw [httile]
        rfl
      have hbottomAct : ((rowsGrid rows).tile s c).active .top = false := by
        cases hbottom : lookupCell rows s.val c.val with
        | none =>
            have hbtile : (rowsGrid rows).tile s c = .empty := by
              simp [rowsGrid, hbottom]
            rw [hbtile]
            rfl
        | some y =>
            have hytile : (rowsGrid rows).tile s c = y.tile := by
              simp [rowsGrid, hbottom]
            by_cases hyAct : y.tile.active .top = true
            · obtain ⟨row, hrow, hcell, hrow_eq, _⟩ :=
                lookupCell_eq_some_mem hbottom
              have hyStep := (rowsCheck_cell rows rootMask idx hcheck hrow hcell).2.2.2 .top
              have hycol : y.col = c.val := lookupCell_eq_some_row hbottom
              have hyBounds : neighborInBounds row.row y.col .top = true := by
                simp only [neighborInBounds, hycol, decide_eq_true_eq]
                omega
              have hyCoord : neighborCoord row.row y.col .top = (r.val, c.val) := by
                simp [neighborCoord, hycol, hrow_eq]
                omega
              obtain ⟨_, hback, _, _⟩ := stepCheck_active hyStep hyAct hyBounds
              simp [hyCoord, htop] at hback
            · cases ha : y.tile.active .top <;> simp_all
      rw [htopAct, hbottomAct]
      exact ⟨rfl, by simp⟩
  | some x =>
      have hxtile : (rowsGrid rows).tile r c = x.tile := by
        simp [rowsGrid, htop]
      obtain ⟨row, hrow, hcell, hrow_eq, hxcol⟩ := lookupCell_eq_some_mem htop
      have hxcol' : x.col = c.val := lookupCell_eq_some_row htop
      have hxStep := (rowsCheck_cell rows rootMask idx hcheck hrow hcell).2.2.2 .bottom
      by_cases hxAct : x.tile.active .bottom = true
      · have hBounds : neighborInBounds row.row x.col .bottom = true := by
          simp only [neighborInBounds, decide_eq_true_eq]
          omega
        have hCoord : neighborCoord row.row x.col .bottom = (s.val, c.val) := by
          simp [neighborCoord, hrow_eq, hxcol', hs]
        obtain ⟨y, hyLookup, hyAct, hxne⟩ := stepCheck_active hxStep hxAct hBounds
        rw [hCoord] at hyLookup
        have hytile : (rowsGrid rows).tile s c = y.tile := by
          simp [rowsGrid, hyLookup]
        have hxBits : (rowsBits rows rootMask idx r c).bottom =
            (packedPorts rootMask idx x.spec).bottom := by
          simp [rowsBits, rowsSpec, htop]
        have hyBits : (rowsBits rows rootMask idx s c).top =
            (packedPorts rootMask idx y.spec).top := by
          simp [rowsBits, rowsSpec, hyLookup]
        have hyAct' : y.tile.active .top = true := by simpa using hyAct
        have hxne' : ((packedPorts rootMask idx x.spec).bottom !=
            (packedPorts rootMask idx y.spec).top) = true := by simpa using hxne
        rw [hxtile, hytile, hxAct, hyAct']
        refine ⟨rfl, ?_⟩
        intro _
        rw [hxBits, hyBits]
        exact (bne_true_iff_exactlyOne _ _).mp hxne'
      · have hxFalse : x.tile.active .bottom = false := by
          cases h : x.tile.active .bottom <;> simp_all
        have hyFalse : ((rowsGrid rows).tile s c).active .top = false := by
          cases hbottom : lookupCell rows s.val c.val with
          | none =>
              have hbtile : (rowsGrid rows).tile s c = .empty := by
                simp [rowsGrid, hbottom]
              rw [hbtile]
              rfl
          | some y =>
              have hytile : (rowsGrid rows).tile s c = y.tile := by
                simp [rowsGrid, hbottom]
              by_cases hyAct : y.tile.active .top = true
              · obtain ⟨row2, hrow2, hcell2, hrow2_eq, _⟩ :=
                  lookupCell_eq_some_mem hbottom
                have hyStep := (rowsCheck_cell rows rootMask idx hcheck hrow2 hcell2).2.2.2 .top
                have hycol : y.col = c.val := lookupCell_eq_some_row hbottom
                have hyBounds : neighborInBounds row2.row y.col .top = true := by
                  simp only [neighborInBounds, hycol, decide_eq_true_eq]
                  omega
                have hyCoord : neighborCoord row2.row y.col .top = (r.val, c.val) := by
                  simp [neighborCoord, hycol, hrow2_eq]
                  omega
                obtain ⟨z, hzLookup, hzAct, _⟩ := stepCheck_active hyStep hyAct hyBounds
                rw [hyCoord] at hzLookup
                simp [htop] at hzLookup
                have hbad : False := by
                  rw [← hzLookup] at hzAct
                  simpa [hxFalse] using hzAct
                exact False.elim hbad
              · cases ha : y.tile.active .top <;> simp_all
        rw [hxtile, hxFalse, hyFalse]
        exact ⟨rfl, by simp⟩

/-- A verified compact table yields a satisfying port assignment for its
sparse grid. -/
theorem rowsGrid_satisfies (rows : List ScanRow) (rootMask : Nat → Nat) (idx : Nat)
    (hcheck : rowsCheck rows rootMask idx = true) :
    (rowsGrid rows).Satisfies (rowsBits rows rootMask idx) :=
  ⟨rowsGrid_localOK rows rootMask idx hcheck,
    rowsGrid_hgapOK rows rootMask idx hcheck,
    rowsGrid_vgapOK rows rootMask idx hcheck⟩

/-! ## Compact spanning-tree certificates for arbitrary satisfying assignments -/

/-- A directed port cell used as the base of a root-parity value. -/
structure PortRef where
  row : Nat
  col : Nat
  dir : Dir
  deriving DecidableEq, Repr

/-- Local kind of an edge in the parity spanning forest. -/
inductive EdgeKind
  | root
  | tileXor (tile : Tile)
  | splitEqualTB
  | splitEqualLR
  | horizontalGap
  | verticalGap
  deriving DecidableEq, Repr

/-- One node of the root-parity spanning forest. -/
structure PortNode where
  row : Nat
  col : Nat
  rowIdx : Nat
  cellIdx : Nat
  dir : Dir
  root : Nat
  parity : Bool
  parent : Nat
  edge : EdgeKind
  deriving DecidableEq, Repr

def defaultRow : ScanRow :=
  { row := scanBlockStride, cells := [] }

def defaultCell : ScanCell :=
  { col := scanBlockStride, tile := .empty, spec := 0 }

def defaultPortRef : PortRef :=
  { row := scanBlockStride, col := scanBlockStride, dir := .top }

def defaultPortNode : PortNode :=
  { row := scanBlockStride
    col := scanBlockStride
    rowIdx := 0
    cellIdx := 0
    dir := .top
    root := 0
    parity := false
    parent := 0
    edge := .root }

def rowAt (rows : List ScanRow) (i : Nat) : ScanRow :=
  rows.getD i defaultRow

def cellAt (rows : List ScanRow) (rowIdx cellIdx : Nat) : ScanCell :=
  (rowAt rows rowIdx).cells.getD cellIdx defaultCell

def portRefAt (roots : List PortRef) (j : Nat) : PortRef :=
  roots.getD j defaultPortRef

/-- Number of nodes stored in each index chunk. -/
def nodeChunkSize : Nat := 64

/-- A large node list stored in fixed-size chunks, keeping generated `decide`
checks shallow while retaining direct indexed access in proofs. -/
structure PortTable where
  chunks : List (List PortNode)
  size : Nat
  deriving DecidableEq, Repr

def nodeAt (table : PortTable) (j : Nat) : PortNode :=
  (table.chunks.getD (j / nodeChunkSize) []).getD (j % nodeChunkSize) defaultPortNode

def samePairB (a b d₁ d₂ : Dir) : Bool :=
  decide ((d₁ = a ∧ d₂ = b) ∨ (d₁ = b ∧ d₂ = a))

def isVerticalB (d : Dir) : Bool :=
  decide (d = .top ∨ d = .bottom)

def isHorizontalB (d : Dir) : Bool :=
  decide (d = .left ∨ d = .right)

/-- Whether a tile relation forces its two listed directions to be
complementary. -/
def pairXorTileB : Tile → Dir → Dir → Bool
  | .straight .vertical, d₁, d₂ => samePairB .top .bottom d₁ d₂
  | .straight .horizontal, d₁, d₂ => samePairB .left .right d₁ d₂
  | .turn d₁ d₂, e₁, e₂ => samePairB d₁ d₂ e₁ e₂
  | .split, e₁, e₂ =>
      (isVerticalB e₁ && isHorizontalB e₂) ||
        (isHorizontalB e₁ && isVerticalB e₂)
  | _, _, _ => false

def edgeParity : EdgeKind → Bool
  | .root => false
  | .tileXor _ => true
  | .splitEqualTB => false
  | .splitEqualLR => false
  | .horizontalGap => true
  | .verticalGap => true

/-- Structural data of one port node: bounds, cell reference, packed code, and
whether the referenced side is active. -/
def NodeBase (rows : List ScanRow) (roots : List PortRef) (node : PortNode) : Prop :=
  node.row < scanBlockStride ∧
  node.col < scanBlockStride ∧
  node.rowIdx < rows.length ∧
  node.cellIdx < (rowAt rows node.rowIdx).cells.length ∧
  (rowAt rows node.rowIdx).row = node.row ∧
  (cellAt rows node.rowIdx node.cellIdx).col = node.col ∧
  node.root < roots.length ∧
  portCodeAt (cellAt rows node.rowIdx node.cellIdx).spec node.dir =
    2 * node.root + node.parity.toNat ∧
  (cellAt rows node.rowIdx node.cellIdx).tile.active node.dir = true

instance (rows : List ScanRow) (roots : List PortRef) (node : PortNode) :
    Decidable (NodeBase rows roots node) := by
  unfold NodeBase
  infer_instance

/-- Whether the actual tile or gap data supports a forest edge. -/
def EdgeMatches (rows : List ScanRow) (parent child : PortNode) : EdgeKind → Prop
  | .root => False
  | .tileXor t =>
      parent.rowIdx = child.rowIdx ∧
      parent.cellIdx = child.cellIdx ∧
      (cellAt rows parent.rowIdx parent.cellIdx).tile = t ∧
      pairXorTileB t parent.dir child.dir = true
  | .splitEqualTB =>
      parent.rowIdx = child.rowIdx ∧
      parent.cellIdx = child.cellIdx ∧
      (cellAt rows parent.rowIdx parent.cellIdx).tile = .split ∧
      ((parent.dir = .top ∧ child.dir = .bottom) ∨
        (parent.dir = .bottom ∧ child.dir = .top))
  | .splitEqualLR =>
      parent.rowIdx = child.rowIdx ∧
      parent.cellIdx = child.cellIdx ∧
      (cellAt rows parent.rowIdx parent.cellIdx).tile = .split ∧
      ((parent.dir = .left ∧ child.dir = .right) ∨
        (parent.dir = .right ∧ child.dir = .left))
  | .horizontalGap =>
      parent.row = child.row ∧
      (((parent.col + 1 = child.col) ∧
          parent.dir = .right ∧ child.dir = .left) ∨
        ((child.col + 1 = parent.col) ∧
          child.dir = .right ∧ parent.dir = .left)) ∧
      (cellAt rows parent.rowIdx parent.cellIdx).tile.active parent.dir = true ∧
      (cellAt rows child.rowIdx child.cellIdx).tile.active child.dir = true
  | .verticalGap =>
      parent.col = child.col ∧
      (((parent.row + 1 = child.row) ∧
          parent.dir = .bottom ∧ child.dir = .top) ∨
        ((child.row + 1 = parent.row) ∧
          child.dir = .bottom ∧ parent.dir = .top)) ∧
      (cellAt rows parent.rowIdx parent.cellIdx).tile.active parent.dir = true ∧
      (cellAt rows child.rowIdx child.cellIdx).tile.active child.dir = true

instance (rows : List ScanRow) (parent child : PortNode) (e : EdgeKind) :
    Decidable (EdgeMatches rows parent child e) := by
  cases e <;> unfold EdgeMatches <;> infer_instance

/-- Whether node `j` is a root or is attached to its earlier parent by a
parity-preserving supported edge. -/
def NodeEdge (rows : List ScanRow) (roots : List PortRef)
    (table : PortTable) (j : Nat) (node : PortNode) : Prop :=
  match node.edge with
  | .root =>
      node.parity = false ∧
      node.parent = 0 ∧
      (portRefAt roots node.root).row = node.row ∧
      (portRefAt roots node.root).col = node.col ∧
      (portRefAt roots node.root).dir = node.dir
  | e =>
      node.parent < j ∧
      (nodeAt table node.parent).root = node.root ∧
      node.parity = ((nodeAt table node.parent).parity != edgeParity e) ∧
      EdgeMatches rows (nodeAt table node.parent) node e

instance (rows : List ScanRow) (roots : List PortRef)
    (table : PortTable) (j : Nat) (node : PortNode) :
    Decidable (NodeEdge rows roots table j node) := by
  unfold NodeEdge
  cases node.edge <;> infer_instance

def nodeCheck (rows : List ScanRow) (roots : List PortRef)
    (table : PortTable) (j : Nat) (node : PortNode) : Bool :=
  decide (NodeBase rows roots node ∧ NodeEdge rows roots table j node)

def nodesCheck (rows : List ScanRow) (roots : List PortRef)
    (table : PortTable) : Bool :=
  (List.range table.size).all
    (fun j => nodeCheck rows roots table j (nodeAt table j))

theorem nodeCheck_at {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {j : Nat}
    (hcheck : nodesCheck rows roots table = true) (hj : j < table.size) :
    nodeCheck rows roots table j (nodeAt table j) = true :=
  List.all_eq_true.mp hcheck j (List.mem_range.mpr hj)

theorem nodeBase_of_check {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {j : Nat}
    (hcheck : nodesCheck rows roots table = true) (hj : j < table.size) :
    NodeBase rows roots (nodeAt table j) := by
  have hv := of_decide_eq_true (nodeCheck_at hcheck hj)
  exact hv.1

theorem nodeEdge_of_check {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {j : Nat}
    (hcheck : nodesCheck rows roots table = true) (hj : j < table.size) :
    NodeEdge rows roots table j (nodeAt table j) := by
  have hv := of_decide_eq_true (nodeCheck_at hcheck hj)
  exact hv.2

/-- The three active sides of a clause tile in canonical order. -/
def clauseDirsTriple : Dir → Dir × Dir × Dir
  | .top => (.right, .bottom, .left)
  | .right => (.top, .bottom, .left)
  | .bottom => (.top, .right, .left)
  | .left => (.top, .right, .bottom)

/-- Compact clause-node certificate: a cell and its three canonical port nodes,
together with their packed root/parity codes. -/
structure ClauseEntry where
  rowIdx : Nat
  cellIdx : Nat
  port1 : Nat
  port2 : Nat
  port3 : Nat
  code1 : Nat
  code2 : Nat
  code3 : Nat
  deriving DecidableEq, Repr

def clauseNodeCode (node : PortNode) : Nat :=
  2 * node.root + node.parity.toNat

def ClauseValid (rows : List ScanRow) (table : PortTable)
    (entry : ClauseEntry) : Prop :=
  match (cellAt rows entry.rowIdx entry.cellIdx).tile with
  | .clause missing =>
      entry.rowIdx < rows.length ∧
      entry.cellIdx < (rowAt rows entry.rowIdx).cells.length ∧
      entry.port1 < table.size ∧
      entry.port2 < table.size ∧
      entry.port3 < table.size ∧
      let ds := clauseDirsTriple missing
      (nodeAt table entry.port1).rowIdx = entry.rowIdx ∧
      (nodeAt table entry.port1).cellIdx = entry.cellIdx ∧
      (nodeAt table entry.port1).dir = ds.1 ∧
      (nodeAt table entry.port2).rowIdx = entry.rowIdx ∧
      (nodeAt table entry.port2).cellIdx = entry.cellIdx ∧
      (nodeAt table entry.port2).dir = ds.2.1 ∧
      (nodeAt table entry.port3).rowIdx = entry.rowIdx ∧
      (nodeAt table entry.port3).cellIdx = entry.cellIdx ∧
      (nodeAt table entry.port3).dir = ds.2.2 ∧
      entry.code1 = clauseNodeCode (nodeAt table entry.port1) ∧
      entry.code2 = clauseNodeCode (nodeAt table entry.port2) ∧
      entry.code3 = clauseNodeCode (nodeAt table entry.port3)
  | _ => False

instance (rows : List ScanRow) (table : PortTable) (entry : ClauseEntry) :
    Decidable (ClauseValid rows table entry) := by
  unfold ClauseValid
  cases (cellAt rows entry.rowIdx entry.cellIdx).tile <;> infer_instance

def clauseCheck (rows : List ScanRow) (table : PortTable)
    (entry : ClauseEntry) : Bool :=
  decide (ClauseValid rows table entry)

def clausesCheck (rows : List ScanRow) (table : PortTable)
    (entries : List ClauseEntry) : Bool :=
  entries.all (clauseCheck rows table)

theorem clausesCheck_valid {rows : List ScanRow} {table : PortTable}
    {entries : List ClauseEntry} {entry : ClauseEntry}
    (hcheck : clausesCheck rows table entries = true) (hentry : entry ∈ entries) :
    ClauseValid rows table entry :=
  of_decide_eq_true (List.all_eq_true.mp hcheck entry hentry)

/-- The Boolean value on one directed port, defaulting to `false` outside the
block frame. -/
def portBit (rows : List ScanRow) (bits : PortAssignment (rowsGrid rows))
    (r c : Nat) (d : Dir) : Bool :=
  if h : r < scanBlockStride ∧ c < scanBlockStride then
    (bits ⟨r, h.1⟩ ⟨c, h.2⟩).get d
  else
    false

def nodeBit (rows : List ScanRow) (bits : PortAssignment (rowsGrid rows))
    (node : PortNode) : Bool :=
  portBit rows bits node.row node.col node.dir

def rootValue (rows : List ScanRow) (bits : PortAssignment (rowsGrid rows))
    (roots : List PortRef) (j : Nat) : Bool :=
  let ref := portRefAt roots j
  portBit rows bits ref.row ref.col ref.dir

theorem nodeBit_eq_of_base {rows : List ScanRow}
    {bits : PortAssignment (rowsGrid rows)} {roots : List PortRef}
    {node : PortNode} (hb : NodeBase rows roots node) :
    nodeBit rows bits node =
      (bits ⟨node.row, hb.1⟩ ⟨node.col, hb.2.1⟩).get node.dir := by
  simp [nodeBit, portBit, hb.1, hb.2.1]

theorem lookupCell_of_nodeBase {rows : List ScanRow} {roots : List PortRef}
    {node : PortNode} (hsort : rowsSortedB rows = true) (hb : NodeBase rows roots node) :
    lookupCell rows node.row node.col =
      some (cellAt rows node.rowIdx node.cellIdx) := by
  obtain ⟨hrowsSort, hcolsSort⟩ := rowsSorted_of_B hsort
  rcases hb with
    ⟨_, _, hri, hci, hrowEq, hcolEq, _, _, _⟩
  have hrowAt : rowAt rows node.rowIdx = rows[node.rowIdx]'hri := by
    simp [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri]
  have hcellAt :
      cellAt rows node.rowIdx node.cellIdx =
        (rowAt rows node.rowIdx).cells[node.cellIdx]'hci := by
    simp [cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci]
  have hrowMem : rowAt rows node.rowIdx ∈ rows := by
    rw [hrowAt]
    exact List.getElem_mem hri
  have hcellMem : cellAt rows node.rowIdx node.cellIdx ∈ (rowAt rows node.rowIdx).cells := by
    rw [hcellAt]
    exact List.getElem_mem hci
  have hlook := lookupCell_eq_some_of_mem hrowsSort hcolsSort hrowMem hcellMem
  simpa [hrowEq, hcolEq] using hlook

theorem split_pair_exactlyOne {p : Ports} {v h : Dir}
    (hTB : p.top = p.bottom) (hLR : p.left = p.right)
    (hsum : p.top.toNat + p.left.toNat = 1)
    (hv : v = .top ∨ v = .bottom) (hh : h = .left ∨ h = .right) :
    ExactlyOne (p.get v) (p.get h) := by
  rcases hv with rfl | rfl <;> rcases hh with rfl | rfl
  · simpa only [Ports.get, ExactlyOne, hTB, hLR] using hsum
  · simpa only [Ports.get, ExactlyOne, hTB, hLR] using hsum
  · simpa only [Ports.get, ExactlyOne, hTB, hLR, Nat.add_comm] using hsum
  · simpa only [Ports.get, ExactlyOne, hTB, hLR, Nat.add_comm] using hsum

theorem isVerticalB_cases {d : Dir} (h : isVerticalB d = true) :
    d = .top ∨ d = .bottom := by
  cases d <;> simp [isVerticalB] at h ⊢

theorem isHorizontalB_cases {d : Dir} (h : isHorizontalB d = true) :
    d = .left ∨ d = .right := by
  cases d <;> simp [isHorizontalB] at h ⊢

theorem pairXorTileB_sound {t : Tile} {d₁ d₂ : Dir}
    (h : pairXorTileB t d₁ d₂ = true) {p : Ports} (hr : t.rel p) :
    ExactlyOne (p.get d₁) (p.get d₂) := by
  cases t with
  | empty => simp [pairXorTileB] at h
  | terminal port => simp [pairXorTileB] at h
  | straight axis =>
      cases axis with
      | vertical =>
          simp only [pairXorTileB, samePairB, decide_eq_true_eq] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst d₁; subst d₂
            exact hr
          · subst d₁; subst d₂
            change p.bottom.toNat + p.top.toNat = 1
            rw [Nat.add_comm]
            exact hr
      | horizontal =>
          simp only [pairXorTileB, samePairB, decide_eq_true_eq] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst d₁; subst d₂
            change p.left.toNat + p.right.toNat = 1
            rw [Nat.add_comm]
            exact hr
          · subst d₁; subst d₂
            change p.right.toNat + p.left.toNat = 1
            exact hr
  | turn a b =>
      simp only [pairXorTileB, samePairB, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst d₁; subst d₂
        exact hr
      · subst d₁; subst d₂
        change (p.get b).toNat + (p.get a).toNat = 1
        rw [Nat.add_comm]
        exact hr
  | split =>
      rcases hr with ⟨hTB, hLR, hsum⟩
      simp only [pairXorTileB, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hv, hh⟩ | ⟨hh, hv⟩
      · exact split_pair_exactlyOne hTB hLR hsum
          (isVerticalB_cases hv) (isHorizontalB_cases hh)
      · have hswap := split_pair_exactlyOne hTB hLR hsum
          (isVerticalB_cases hv) (isHorizontalB_cases hh)
        simpa only [ExactlyOne, Nat.add_comm] using hswap
  | clause missing => simp [pairXorTileB] at h

theorem bne_eq_false_iff_eq (a b : Bool) : (a != b) = false ↔ a = b := by
  cases a <;> cases b <;> simp

theorem bne_cancel_left {a b e : Bool} (h : (a != b) = e) : b = (a != e) := by
  cases a <;> cases b <;> cases e <;> simp_all

theorem bne_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tile_at_node {rows : List ScanRow} {roots : List PortRef}
    {node : PortNode} (hsort : rowsSortedB rows = true) (hb : NodeBase rows roots node) :
    (rowsGrid rows).tile ⟨node.row, hb.1⟩ ⟨node.col, hb.2.1⟩ =
      (cellAt rows node.rowIdx node.cellIdx).tile := by
  simp [rowsGrid, lookupCell_of_nodeBase hsort hb]

/-- Every supported forest edge forces the expected Boolean XOR between its two
node bits. -/
theorem edgeMatches_gives_bne {rows : List ScanRow} {roots : List PortRef}
    {bits : PortAssignment (rowsGrid rows)} {parent child : PortNode}
    (hsort : rowsSortedB rows = true)
    (hgrid : (rowsGrid rows).Satisfies bits)
    (hpb : NodeBase rows roots parent)
    (hcb : NodeBase rows roots child)
    (hmatch : EdgeMatches rows parent child child.edge) :
    (nodeBit rows bits parent != nodeBit rows bits child) = edgeParity child.edge := by
  cases hedge : child.edge with
  | root =>
      simp [hedge] at hmatch
      cases hmatch
  | tileXor t =>
      simp only [hedge] at hmatch
      rcases hmatch with ⟨hrowIdx, hcellIdx, htile, hpair⟩
      have hpBit := nodeBit_eq_of_base (bits := bits) hpb
      have hcBit := nodeBit_eq_of_base (bits := bits) hcb
      have hpTile := tile_at_node hsort hpb
      rcases hpb with ⟨hpr, hpc, _, _, hpRow, hpCol, _, _, _⟩
      rcases hcb with ⟨hcr, hcc, _, _, hcRow, hcCol, _, _, _⟩
      rw [hrowIdx] at hpRow hpCol
      rw [hcellIdx] at hpCol
      have hreq : parent.row = child.row := by omega
      have hceq : parent.col = child.col := by omega
      have hloc := hgrid.1 ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩
      rw [hpTile, htile] at hloc
      have hpEqR : (⟨child.row, hcr⟩ : Fin scanBlockStride) =
          ⟨parent.row, hpr⟩ := Fin.ext hreq.symm
      have hpEqC : (⟨child.col, hcc⟩ : Fin scanBlockStride) =
          ⟨parent.col, hpc⟩ := Fin.ext hceq.symm
      have hchildBits : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get child.dir =
          (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get child.dir := by
        rw [hpEqR, hpEqC]
      have hx := pairXorTileB_sound hpair hloc
      simp only [edgeParity, hedge]
      rw [hpBit, hcBit, hchildBits]
      exact (bne_true_iff_exactlyOne _ _).mpr hx
  | splitEqualTB =>
      simp only [hedge] at hmatch
      rcases hmatch with ⟨hrowIdx, hcellIdx, htile, hdirs⟩
      have hpBit := nodeBit_eq_of_base (bits := bits) hpb
      have hcBit := nodeBit_eq_of_base (bits := bits) hcb
      have hpTile := tile_at_node hsort hpb
      rcases hpb with ⟨hpr, hpc, _, _, hpRow, hpCol, _, _, _⟩
      rcases hcb with ⟨hcr, hcc, _, _, hcRow, hcCol, _, _, _⟩
      rw [hrowIdx] at hpRow hpCol
      rw [hcellIdx] at hpCol
      have hreq : parent.row = child.row := by omega
      have hceq : parent.col = child.col := by omega
      have hloc := hgrid.1 ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩
      rw [hpTile, htile] at hloc
      rcases hloc with ⟨hTB, _, _⟩
      have hpEqR : (⟨child.row, hcr⟩ : Fin scanBlockStride) =
          ⟨parent.row, hpr⟩ := Fin.ext hreq.symm
      have hpEqC : (⟨child.col, hcc⟩ : Fin scanBlockStride) =
          ⟨parent.col, hpc⟩ := Fin.ext hceq.symm
      have hchildBits : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get child.dir =
          (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get child.dir := by
        rw [hpEqR, hpEqC]
      simp only [edgeParity, hedge]
      rw [hpBit, hcBit, hchildBits]
      apply (bne_eq_false_iff_eq _ _).mpr
      rcases hdirs with ⟨hpDir, hcDir⟩ | ⟨hpDir, hcDir⟩
      · simp only [hpDir, hcDir]
        exact hTB
      · simp only [hpDir, hcDir]
        exact hTB.symm
  | splitEqualLR =>
      simp only [hedge] at hmatch
      rcases hmatch with ⟨hrowIdx, hcellIdx, htile, hdirs⟩
      have hpBit := nodeBit_eq_of_base (bits := bits) hpb
      have hcBit := nodeBit_eq_of_base (bits := bits) hcb
      have hpTile := tile_at_node hsort hpb
      rcases hpb with ⟨hpr, hpc, _, _, hpRow, hpCol, _, _, _⟩
      rcases hcb with ⟨hcr, hcc, _, _, hcRow, hcCol, _, _, _⟩
      rw [hrowIdx] at hpRow hpCol
      rw [hcellIdx] at hpCol
      have hreq : parent.row = child.row := by omega
      have hceq : parent.col = child.col := by omega
      have hloc := hgrid.1 ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩
      rw [hpTile, htile] at hloc
      rcases hloc with ⟨_, hLR, _⟩
      have hpEqR : (⟨child.row, hcr⟩ : Fin scanBlockStride) =
          ⟨parent.row, hpr⟩ := Fin.ext hreq.symm
      have hpEqC : (⟨child.col, hcc⟩ : Fin scanBlockStride) =
          ⟨parent.col, hpc⟩ := Fin.ext hceq.symm
      have hchildBits : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get child.dir =
          (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get child.dir := by
        rw [hpEqR, hpEqC]
      simp only [edgeParity, hedge]
      rw [hpBit, hcBit, hchildBits]
      apply (bne_eq_false_iff_eq _ _).mpr
      rcases hdirs with ⟨hpDir, hcDir⟩ | ⟨hpDir, hcDir⟩
      · simp only [hpDir, hcDir]
        exact hLR
      · simp only [hpDir, hcDir]
        exact hLR.symm
  | horizontalGap =>
      simp only [hedge] at hmatch
      rcases hmatch with ⟨hrow, hdirs, hpAct, hcAct⟩
      have hpBit := nodeBit_eq_of_base (bits := bits) hpb
      have hcBit := nodeBit_eq_of_base (bits := bits) hcb
      have hpTile := tile_at_node hsort hpb
      have hcTile := tile_at_node hsort hcb
      rcases hpb with ⟨hpr, hpc, _, _, hpRow, hpCol, _, _, _⟩
      rcases hcb with ⟨hcr, hcc, _, _, hcRow, hcCol, _, _, _⟩
      have hrowEq : parent.row = child.row := by omega
      rcases hdirs with ⟨hsucc, hpDir, hcDir⟩ | ⟨hsucc, hcDir, hpDir⟩
      · have hpCellRowEq :
            (⟨parent.row, hpr⟩ : Fin scanBlockStride) = ⟨child.row, hcr⟩ :=
          Fin.ext hrowEq
        have hgap := hgrid.2.1 ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩
          ⟨child.col, hcc⟩
        have hg := hgap (by simpa using hsucc)
        -- hdirs fixes the direction names, so rewriting in the active premise
        -- exposes the left cell's right side.
        have hg2 := hg.2 (by
          rw [hpTile]
          simpa [hpDir] using hpAct)
        have hleftBit : (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .right =
            nodeBit rows bits parent := by
          simp only [hpBit, hpDir]
        have hrightBit : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .left =
            nodeBit rows bits child := by
          simp only [hcBit, hcDir]
        have hx : ExactlyOne ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .right)
            ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .left) :=
          by
            simpa only [hpCellRowEq, Ports.get_right, Ports.get_left] using hg2
        simp only [edgeParity, hedge]
        rw [← hleftBit, ← hrightBit]
        exact (bne_true_iff_exactlyOne _ _).mpr hx
      · have hpCellRowEq :
            (⟨child.row, hcr⟩ : Fin scanBlockStride) = ⟨parent.row, hpr⟩ :=
          Fin.ext hrowEq.symm
        have hgap := hgrid.2.1 ⟨child.row, hcr⟩ ⟨child.col, hcc⟩
          ⟨parent.col, hpc⟩
        have hg := hgap (by simpa using hsucc)
        have hg2 := hg.2 (by
          rw [hcTile]
          simpa [hcDir] using hcAct)
        have hx : ExactlyOne ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .right)
            ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .left) := by
          simpa only [hpCellRowEq, Ports.get_right, Ports.get_left] using hg2
        have hy : ExactlyOne ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .left)
            ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .right) := by
          simpa only [ExactlyOne, Nat.add_comm] using hx
        have hparentLeft : (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .left =
            nodeBit rows bits parent := by
          simp only [hpBit, hpDir]
        have hchildRight : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .right =
            nodeBit rows bits child := by
          simp only [hcBit, hcDir]
        simp only [edgeParity, hedge]
        rw [← hparentLeft, ← hchildRight]
        exact (bne_true_iff_exactlyOne _ _).mpr hy
  | verticalGap =>
      simp only [hedge] at hmatch
      rcases hmatch with ⟨hcol, hdirs, hpAct, hcAct⟩
      have hpBit := nodeBit_eq_of_base (bits := bits) hpb
      have hcBit := nodeBit_eq_of_base (bits := bits) hcb
      have hpTile := tile_at_node hsort hpb
      have hcTile := tile_at_node hsort hcb
      rcases hpb with ⟨hpr, hpc, _, _, hpRow, hpCol, _, _, _⟩
      rcases hcb with ⟨hcr, hcc, _, _, hcRow, hcCol, _, _, _⟩
      have hcolEq : parent.col = child.col := by omega
      rcases hdirs with ⟨hsucc, hpDir, hcDir⟩ | ⟨hsucc, hcDir, hpDir⟩
      · have hpCellColEq :
            (⟨parent.col, hpc⟩ : Fin scanBlockStride) = ⟨child.col, hcc⟩ :=
          Fin.ext hcolEq
        have hgap := hgrid.2.2 ⟨parent.row, hpr⟩ ⟨child.row, hcr⟩
          ⟨parent.col, hpc⟩
        have hg := hgap (by simpa using hsucc)
        have hg2 := hg.2 (by
          rw [hpTile]
          simpa [hpDir] using hpAct)
        have hx : ExactlyOne ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .bottom)
            ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .top) := by
          simpa only [hpCellColEq, Ports.get_bottom, Ports.get_top] using hg2
        have hparentBottom : (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .bottom =
            nodeBit rows bits parent := by
          simp only [hpBit, hpDir]
        have hchildTop : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .top =
            nodeBit rows bits child := by
          simp only [hcBit, hcDir]
        simp only [edgeParity, hedge]
        rw [← hparentBottom, ← hchildTop]
        exact (bne_true_iff_exactlyOne _ _).mpr hx
      · have hpCellColEq :
            (⟨child.col, hcc⟩ : Fin scanBlockStride) = ⟨parent.col, hpc⟩ :=
          Fin.ext hcolEq.symm
        have hgap := hgrid.2.2 ⟨child.row, hcr⟩ ⟨parent.row, hpr⟩
          ⟨child.col, hcc⟩
        have hg := hgap (by simpa using hsucc)
        have hg2 := hg.2 (by
          rw [hcTile]
          simpa [hcDir] using hcAct)
        have hx : ExactlyOne ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .bottom)
            ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .top) := by
          simpa only [hpCellColEq, Ports.get_bottom, Ports.get_top] using hg2
        have hy : ExactlyOne ((bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .top)
            ((bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .bottom) := by
          simpa only [ExactlyOne, Nat.add_comm] using hx
        have hparentTop : (bits ⟨parent.row, hpr⟩ ⟨parent.col, hpc⟩).get .top =
            nodeBit rows bits parent := by
          simp only [hpBit, hpDir]
        have hchildBottom : (bits ⟨child.row, hcr⟩ ⟨child.col, hcc⟩).get .bottom =
            nodeBit rows bits child := by
          simp only [hcBit, hcDir]
        simp only [edgeParity, hedge]
        rw [← hparentTop, ← hchildBottom]
        exact (bne_true_iff_exactlyOne _ _).mpr hy

/-- A verified spanning-tree table propagates the chosen root values to every
listed active port. -/
theorem nodeBit_eq_rootValue {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {bits : PortAssignment (rowsGrid rows)}
    (hsort : rowsSortedB rows = true)
    (hgrid : (rowsGrid rows).Satisfies bits)
    (hcheck : nodesCheck rows roots table = true) :
    ∀ j (hj : j < table.size),
      nodeBit rows bits (nodeAt table j) =
        (rootValue rows bits roots (nodeAt table j).root !=
          (nodeAt table j).parity) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hj
      let node : PortNode := nodeAt table j
      have hbase : NodeBase rows roots node := nodeBase_of_check hcheck hj
      have hedge : NodeEdge rows roots table j node := nodeEdge_of_check hcheck hj
      cases hkind : node.edge with
      | root =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hpar, _, hrefRow, hrefCol, hrefDir⟩
          have hnodeBit := nodeBit_eq_of_base (bits := bits) hbase
          have hroot : rootValue rows bits roots node.root =
              nodeBit rows bits node := by
            simp only [rootValue, nodeBit, hrefRow, hrefCol, hrefDir]
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [← hroot, hpar]
          simp
      | tileXor t =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hparentLt, hrootSame, hparityEq, hmatch⟩
          have hparentBase : NodeBase rows roots (nodeAt table node.parent) :=
            nodeBase_of_check hcheck (Nat.lt_trans hparentLt hj)
          have hparent := ih node.parent hparentLt (Nat.lt_trans hparentLt hj)
          have hmatch' : EdgeMatches rows (nodeAt table node.parent) node node.edge := by
            simpa [hkind] using hmatch
          have hedgeEq := edgeMatches_gives_bne (bits := bits) hsort hgrid
            hparentBase hbase hmatch'
          have hchild := bne_cancel_left hedgeEq
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [hchild, hparent, ← hrootSame, hparityEq, bne_assoc, hkind]
      | splitEqualTB =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hparentLt, hrootSame, hparityEq, hmatch⟩
          have hparentBase : NodeBase rows roots (nodeAt table node.parent) :=
            nodeBase_of_check hcheck (Nat.lt_trans hparentLt hj)
          have hparent := ih node.parent hparentLt (Nat.lt_trans hparentLt hj)
          have hmatch' : EdgeMatches rows (nodeAt table node.parent) node node.edge := by
            simpa [hkind] using hmatch
          have hedgeEq := edgeMatches_gives_bne (bits := bits) hsort hgrid
            hparentBase hbase hmatch'
          have hchild := bne_cancel_left hedgeEq
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [hchild, hparent, ← hrootSame, hparityEq, bne_assoc, hkind]
      | splitEqualLR =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hparentLt, hrootSame, hparityEq, hmatch⟩
          have hparentBase : NodeBase rows roots (nodeAt table node.parent) :=
            nodeBase_of_check hcheck (Nat.lt_trans hparentLt hj)
          have hparent := ih node.parent hparentLt (Nat.lt_trans hparentLt hj)
          have hmatch' : EdgeMatches rows (nodeAt table node.parent) node node.edge := by
            simpa [hkind] using hmatch
          have hedgeEq := edgeMatches_gives_bne (bits := bits) hsort hgrid
            hparentBase hbase hmatch'
          have hchild := bne_cancel_left hedgeEq
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [hchild, hparent, ← hrootSame, hparityEq, bne_assoc, hkind]
      | horizontalGap =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hparentLt, hrootSame, hparityEq, hmatch⟩
          have hparentBase : NodeBase rows roots (nodeAt table node.parent) :=
            nodeBase_of_check hcheck (Nat.lt_trans hparentLt hj)
          have hparent := ih node.parent hparentLt (Nat.lt_trans hparentLt hj)
          have hmatch' : EdgeMatches rows (nodeAt table node.parent) node node.edge := by
            simpa [hkind] using hmatch
          have hedgeEq := edgeMatches_gives_bne (bits := bits) hsort hgrid
            hparentBase hbase hmatch'
          have hchild := bne_cancel_left hedgeEq
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [hchild, hparent, ← hrootSame, hparityEq, bne_assoc, hkind]
      | verticalGap =>
          simp only [NodeEdge, hkind] at hedge
          rcases hedge with ⟨hparentLt, hrootSame, hparityEq, hmatch⟩
          have hparentBase : NodeBase rows roots (nodeAt table node.parent) :=
            nodeBase_of_check hcheck (Nat.lt_trans hparentLt hj)
          have hparent := ih node.parent hparentLt (Nat.lt_trans hparentLt hj)
          have hmatch' : EdgeMatches rows (nodeAt table node.parent) node node.edge := by
            simpa [hkind] using hmatch
          have hedgeEq := edgeMatches_gives_bne (bits := bits) hsort hgrid
            hparentBase hbase hmatch'
          have hchild := bne_cancel_left hedgeEq
          change nodeBit rows bits node =
            (rootValue rows bits roots node.root != node.parity)
          rw [hchild, hparent, ← hrootSame, hparityEq, bne_assoc, hkind]

/-- Evaluate a packed `(2 * root + parity)` code under an arbitrary assignment
to the root variables. -/
def evalCode (f : Nat → Bool) (code : Nat) : Bool :=
  f (code / 2) != (code % 2 == 1)

@[simp] theorem evalPackedCode_eq_evalCode (rootMask : Nat → Nat) (idx code : Nat) :
    evalPackedCode rootMask idx code =
      evalCode (fun r => packedBitAt (rootMask r) idx) code := rfl

theorem evalCode_clauseNodeCode (f : Nat → Bool) (node : PortNode) :
    evalCode f (clauseNodeCode node) = (f node.root != node.parity) := by
  have hlt : node.parity.toNat < 2 := by cases node.parity <;> decide
  have hdiv : (2 * node.root + node.parity.toNat) / 2 = node.root := by
    rw [Nat.mul_add_div (by decide : 0 < 2)]
    simp [Nat.div_eq_of_lt hlt]
  have hmod : (2 * node.root + node.parity.toNat) % 2 = node.parity.toNat := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hlt
  have hpar : (node.parity.toNat == 1) = node.parity := by
    cases node.parity <;> rfl
  simp [evalCode, clauseNodeCode, hdiv, hmod, hpar]

theorem nodeBit_eq_evalCode {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {bits : PortAssignment (rowsGrid rows)}
    (hsort : rowsSortedB rows = true)
    (hgrid : (rowsGrid rows).Satisfies bits)
    (hcheck : nodesCheck rows roots table = true)
    {j : Nat} (hj : j < table.size) :
    nodeBit rows bits (nodeAt table j) =
      evalCode (rootValue rows bits roots) (clauseNodeCode (nodeAt table j)) := by
  rw [nodeBit_eq_rootValue hsort hgrid hcheck j hj, evalCode_clauseNodeCode]

theorem nodeBit_eq_sameCellBit {rows : List ScanRow} {roots : List PortRef}
    {bits : PortAssignment (rowsGrid rows)} {first second : PortNode}
    (hfirst : NodeBase rows roots first) (hsecond : NodeBase rows roots second)
    (hrowIdx : second.rowIdx = first.rowIdx)
    (hcellIdx : second.cellIdx = first.cellIdx) :
    nodeBit rows bits second =
      (bits ⟨first.row, hfirst.1⟩ ⟨first.col, hfirst.2.1⟩).get second.dir := by
  have hsecondBit := nodeBit_eq_of_base (bits := bits) hsecond
  rcases hfirst with ⟨hfr, hfc, _, _, hfRow, hfCol, _, _, _⟩
  rcases hsecond with ⟨hsr, hsc, _, _, hsRow, hsCol, _, _, _⟩
  rw [hrowIdx] at hsRow hsCol
  rw [hcellIdx] at hsCol
  have hrowEq : second.row = first.row := by omega
  have hcolEq : second.col = first.col := by omega
  have hFinR : (⟨second.row, hsr⟩ : Fin scanBlockStride) = ⟨first.row, hfr⟩ :=
    Fin.ext hrowEq
  have hFinC : (⟨second.col, hsc⟩ : Fin scanBlockStride) = ⟨first.col, hfc⟩ :=
    Fin.ext hcolEq
  rw [hsecondBit, hFinR, hFinC]

theorem nodeBit_eq_bitsAt {rows : List ScanRow} {roots : List PortRef}
    {bits : PortAssignment (rowsGrid rows)} {node : PortNode}
    (hb : NodeBase rows roots node) {r c : Nat} {d : Dir}
    (hr : node.row = r) (hc : node.col = c) (hd : node.dir = d)
    (hrb : r < scanBlockStride) (hcb : c < scanBlockStride) :
    nodeBit rows bits node =
      (bits ⟨r, hrb⟩ ⟨c, hcb⟩).get d := by
  have hnode := nodeBit_eq_of_base (bits := bits) hb
  have hfr : (⟨node.row, hb.1⟩ : Fin scanBlockStride) = ⟨r, hrb⟩ := Fin.ext hr
  have hfc : (⟨node.col, hb.2.1⟩ : Fin scanBlockStride) = ⟨c, hcb⟩ := Fin.ext hc
  rw [hnode, hfr, hfc, hd]

theorem clausePorts_eq_dirsTriple (missing : Dir) :
    Tile.clausePorts missing =
      let ds := clauseDirsTriple missing
      [ds.1, ds.2.1, ds.2.2] := by
  cases missing <;> rfl

def exactlyOneB (values : List Bool) : Bool :=
  ((values.filter fun b => b).length == 1)

def codeHoldsB (f : Nat → Bool) (codes : Nat × Nat × Nat) : Bool :=
  exactlyOneB [evalCode f codes.1, evalCode f codes.2.1, evalCode f codes.2.2]

def clausesHoldB (f : Nat → Bool) (entries : List ClauseEntry) : Bool :=
  entries.all fun entry => codeHoldsB f (entry.code1, entry.code2, entry.code3)

/-- Every verified clause entry contributes its exact-one equation on the
propagated root values. -/
theorem clauseEntry_codeHolds {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {entries : List ClauseEntry}
    {bits : PortAssignment (rowsGrid rows)}
    (hsort : rowsSortedB rows = true)
    (hgrid : (rowsGrid rows).Satisfies bits)
    (hnodes : nodesCheck rows roots table = true)
    (hclauses : clausesCheck rows table entries = true)
    {entry : ClauseEntry} (hentry : entry ∈ entries) :
    codeHoldsB (rootValue rows bits roots)
      (entry.code1, entry.code2, entry.code3) = true := by
  have hv := clausesCheck_valid hclauses hentry
  cases hcell : (cellAt rows entry.rowIdx entry.cellIdx).tile with
  | clause missing =>
      simp only [ClauseValid, hcell] at hv
      rcases hv with
        ⟨hri, hci, hp1, hp2, hp3,
          hn1ri, hn1ci, hn1d,
          hn2ri, hn2ci, hn2d,
          hn3ri, hn3ci, hn3d,
          hc1, hc2, hc3⟩
      let n1 := nodeAt table entry.port1
      let n2 := nodeAt table entry.port2
      let n3 := nodeAt table entry.port3
      have hn2ri' : n2.rowIdx = n1.rowIdx := by
        dsimp [n1, n2]
        rw [hn2ri, hn1ri]
      have hn2ci' : n2.cellIdx = n1.cellIdx := by
        dsimp [n1, n2]
        rw [hn2ci, hn1ci]
      have hn3ri' : n3.rowIdx = n1.rowIdx := by
        dsimp [n1, n3]
        rw [hn3ri, hn1ri]
      have hn3ci' : n3.cellIdx = n1.cellIdx := by
        dsimp [n1, n3]
        rw [hn3ci, hn1ci]
      have hb1 : NodeBase rows roots n1 := nodeBase_of_check hnodes hp1
      have hb2 : NodeBase rows roots n2 := nodeBase_of_check hnodes hp2
      have hb3 : NodeBase rows roots n3 := nodeBase_of_check hnodes hp3
      have hloc := hgrid.1 ⟨n1.row, hb1.1⟩ ⟨n1.col, hb1.2.1⟩
      rw [tile_at_node hsort hb1] at hloc
      have hsameCell :
          cellAt rows n1.rowIdx n1.cellIdx =
            cellAt rows entry.rowIdx entry.cellIdx := by
        rw [hn1ri, hn1ci]
      have hcellN1 : (cellAt rows n1.rowIdx n1.cellIdx).tile = .clause missing := by
        rw [hsameCell, hcell]
      simp only [hcellN1] at hloc
      have hex := (clause_rel_iff missing
        (bits ⟨n1.row, hb1.1⟩ ⟨n1.col, hb1.2.1⟩)).mp hloc
      rw [clausePorts_eq_dirsTriple missing] at hex
      have hv1 : (bits ⟨n1.row, hb1.1⟩ ⟨n1.col, hb1.2.1⟩).get
          (clauseDirsTriple missing).1 = nodeBit rows bits n1 := by
        rw [← hn1d]
        exact (nodeBit_eq_of_base (bits := bits) hb1).symm
      have hv2 : (bits ⟨n1.row, hb1.1⟩ ⟨n1.col, hb1.2.1⟩).get
          (clauseDirsTriple missing).2.1 = nodeBit rows bits n2 := by
        rw [← hn2d]
        exact (nodeBit_eq_sameCellBit (bits := bits) hb1 hb2 hn2ri' hn2ci').symm
      have hv3 : (bits ⟨n1.row, hb1.1⟩ ⟨n1.col, hb1.2.1⟩).get
          (clauseDirsTriple missing).2.2 = nodeBit rows bits n3 := by
        rw [← hn3d]
        exact (nodeBit_eq_sameCellBit (bits := bits) hb1 hb3 hn3ri' hn3ci').symm
      have hexNodes : exactlyOneTrue
          [nodeBit rows bits n1, nodeBit rows bits n2, nodeBit rows bits n3] := by
        simpa only [List.map_cons, List.map_nil, hv1, hv2, hv3] using hex
      have hm1 := nodeBit_eq_evalCode (bits := bits) hsort hgrid hnodes hp1
      have hm2 := nodeBit_eq_evalCode (bits := bits) hsort hgrid hnodes hp2
      have hm3 := nodeBit_eq_evalCode (bits := bits) hsort hgrid hnodes hp3
      have hcodes : exactlyOneTrue
          [evalCode (rootValue rows bits roots) entry.code1,
            evalCode (rootValue rows bits roots) entry.code2,
            evalCode (rootValue rows bits roots) entry.code3] := by
        rw [hc1, hc2, hc3]
        simpa only [← hm1, ← hm2, ← hm3] using hexNodes
      have hbeq : (([evalCode (rootValue rows bits roots) entry.code1,
          evalCode (rootValue rows bits roots) entry.code2,
          evalCode (rootValue rows bits roots) entry.code3].filter fun b => b).length == 1) = true :=
        beq_iff_eq.mpr hcodes
      simpa [codeHoldsB, exactlyOneB, exactlyOneTrue] using hbeq
  | empty => simp [ClauseValid, hcell] at hv
  | terminal port => simp [ClauseValid, hcell] at hv
  | straight axis => simp [ClauseValid, hcell] at hv
  | turn first second => simp [ClauseValid, hcell] at hv
  | split => simp [ClauseValid, hcell] at hv

theorem clausesHoldB_true {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {entries : List ClauseEntry}
    {bits : PortAssignment (rowsGrid rows)}
    (hsort : rowsSortedB rows = true)
    (hgrid : (rowsGrid rows).Satisfies bits)
    (hnodes : nodesCheck rows roots table = true)
    (hclauses : clausesCheck rows table entries = true) :
    clausesHoldB (rootValue rows bits roots) entries = true := by
  apply List.all_eq_true.mpr
  intro entry hentry
  exact clauseEntry_codeHolds hsort hgrid hnodes hclauses hentry

theorem clausesHoldB_exactlyOne {f : Nat → Bool} {entries : List ClauseEntry}
    (h : clausesHoldB f entries = true) {entry : ClauseEntry} (he : entry ∈ entries) :
    exactlyOneTrue
      [evalCode f entry.code1, evalCode f entry.code2, evalCode f entry.code3] := by
  have hh := List.all_eq_true.mp h entry he
  simpa [codeHoldsB, exactlyOneB, exactlyOneTrue] using hh

/-- Extend a Boolean vector on `Fin n` to a total function on `Nat`. -/
def extendFin (n : Nat) (f : Fin n → Bool) : Nat → Bool :=
  fun j => if h : j < n then f ⟨j, h⟩ else false

theorem extendFin_rootValue (rows : List ScanRow)
    (bits : PortAssignment (rowsGrid rows)) (roots : List PortRef) :
    extendFin roots.length (fun i => rootValue rows bits roots i.val) =
      rootValue rows bits roots := by
  funext j
  by_cases h : j < roots.length
  · simp [extendFin, h, rootValue, portRefAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
  · have hge : roots.length ≤ j := Nat.le_of_not_gt h
    simp [extendFin, h, rootValue, portRefAt, portBit, defaultPortRef,
      List.getD_eq_getElem?_getD]

end MinesweeperGrid
