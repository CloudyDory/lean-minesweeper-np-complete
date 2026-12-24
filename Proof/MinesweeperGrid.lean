import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic

/-!
# Coarse Minesweeper tile and port semantics

This file defines the abstract coarse-grid constraint language used by the
CNF-to-vanilla-Minesweeper reduction.  A coarse cell is one of the six
`7 × 7` macro-tile types from the construction:

* `empty` (no active boundary port);
* `terminal d` (one free port in direction `d`);
* `straight axis` (two opposite active ports);
* `turn d₁ d₂` (two adjacent active ports);
* `split` (four active ports, with incoming set `{top,bottom}` or
  `{left,right}`);
* `clause missing` (the three active ports other than `missing`, with exactly
  one incoming port).

The value stored at a port is the mine bit in the middle cell of that boundary
side.  Inactive boundary cells of the concrete `7 × 7` tiles are fixed mines;
they are deliberately omitted from the active-port relation, so every active
shared gap is constrained exactly as in the paper: the two facing port bits
must be complementary.

The file proves the local truth tables, the internal-gap gluing theorem, and
orientation-preservation for two straight tiles joined through one gap.
-/

namespace MinesweeperGrid

/-- The four boundary sides of a coarse tile. -/
inductive Dir
  | top
  | right
  | bottom
  | left
  deriving DecidableEq, Repr

/-- The side facing `d` across a one-cell gap. -/
def Dir.opposite : Dir → Dir
  | .top => .bottom
  | .right => .left
  | .bottom => .top
  | .left => .right

@[simp] theorem Dir.opposite_top : Dir.top.opposite = .bottom := rfl
@[simp] theorem Dir.opposite_right : Dir.right.opposite = .left := rfl
@[simp] theorem Dir.opposite_bottom : Dir.bottom.opposite = .top := rfl
@[simp] theorem Dir.opposite_left : Dir.left.opposite = .right := rfl

@[simp] theorem Dir.opposite_opposite (d : Dir) : d.opposite.opposite = d := by
  cases d <;> rfl

/-- The two orientations of a straight wire tile. -/
inductive Axis
  | vertical
  | horizontal
  deriving DecidableEq, Repr

/-- The six macro-tile types.  `clause missing` has its three other sides
active. -/
inductive Tile
  | empty
  | terminal (port : Dir)
  | straight (axis : Axis)
  | turn (first second : Dir)
  | split
  | clause (missing : Dir)
  deriving DecidableEq, Repr

/-- A Boolean value (port mine bit) on each of the four sides. -/
structure Ports where
  top : Bool
  right : Bool
  bottom : Bool
  left : Bool
  deriving DecidableEq, Repr

/-- Read the port bit in a direction. -/
def Ports.get (p : Ports) : Dir → Bool
  | .top => p.top
  | .right => p.right
  | .bottom => p.bottom
  | .left => p.left

@[simp] theorem Ports.get_top (p : Ports) : p.get .top = p.top := rfl
@[simp] theorem Ports.get_right (p : Ports) : p.get .right = p.right := rfl
@[simp] theorem Ports.get_bottom (p : Ports) : p.get .bottom = p.bottom := rfl
@[simp] theorem Ports.get_left (p : Ports) : p.get .left = p.left := rfl

/-- Which sides of a tile carry an abstract port. -/
def Tile.active : Tile → Dir → Bool
  | .empty, _ => false
  | .terminal d, e => decide (e = d)
  | .straight .vertical, e => decide (e = .top ∨ e = .bottom)
  | .straight .horizontal, e => decide (e = .left ∨ e = .right)
  | .turn d₁ d₂, e => decide (e = d₁ ∨ e = d₂)
  | .split, _ => true
  | .clause missing, e => decide (e ≠ missing)

@[simp] theorem Tile.empty_active (d : Dir) : Tile.empty.active d = false := rfl

/-- The three ports of a clause tile when the omitted side is `missing`. -/
def Tile.clausePorts : Dir → List Dir
  | .top => [.right, .bottom, .left]
  | .right => [.top, .bottom, .left]
  | .bottom => [.top, .right, .left]
  | .left => [.top, .right, .bottom]

/-- Exactly one entry of a Boolean list is `true`. -/
def exactlyOneTrue (values : List Bool) : Prop :=
  (values.filter fun b => b).length = 1

theorem exactlyOneTrue_three_iff (a b c : Bool) :
    exactlyOneTrue [a, b, c] ↔ a.toNat + b.toNat + c.toNat = 1 := by
  cases a <;> cases b <;> cases c <;> simp [exactlyOneTrue]

/-- Sum of the three ports other than `missing`. -/
def clausePortSum (p : Ports) : Dir → Nat
  | .top => p.right.toNat + p.bottom.toNat + p.left.toNat
  | .right => p.top.toNat + p.bottom.toNat + p.left.toNat
  | .bottom => p.top.toNat + p.right.toNat + p.left.toNat
  | .left => p.top.toNat + p.right.toNat + p.bottom.toNat

/-- The local port relation of a macro tile.  Only active ports are mentioned. -/
def Tile.rel : Tile → Ports → Prop
  | .empty, _ => True
  | .terminal _, _ => True
  | .straight .vertical, p => p.top.toNat + p.bottom.toNat = 1
  | .straight .horizontal, p => p.right.toNat + p.left.toNat = 1
  | .turn d₁ d₂, p => (p.get d₁).toNat + (p.get d₂).toNat = 1
  | .split, p =>
      p.top = p.bottom ∧ p.left = p.right ∧
        p.top.toNat + p.left.toNat = 1
  | .clause missing, p => clausePortSum p missing = 1

instance Tile.decidableRel (t : Tile) (p : Ports) : Decidable (t.rel p) := by
  cases t with
  | empty => unfold Tile.rel; infer_instance
  | terminal d => unfold Tile.rel; infer_instance
  | straight axis =>
      cases axis <;> (unfold Tile.rel; infer_instance)
  | turn d₁ d₂ => unfold Tile.rel; infer_instance
  | split => unfold Tile.rel; infer_instance
  | clause missing => unfold Tile.rel; infer_instance

/-- The concrete vanilla tiles also fix every inactive boundary cell to a mine
(port bit `true`). -/
def Tile.inactiveFixed (t : Tile) (p : Ports) : Prop :=
  ∀ d, t.active d = false → p.get d = true

/-- Boundary specification including the fixed-mine convention for inactive
sides. -/
def Tile.fullRel (t : Tile) (p : Ports) : Prop :=
  t.rel p ∧ t.inactiveFixed p

@[simp] theorem bool_toNat_sum_eq_one_iff (a b : Bool) :
    a.toNat + b.toNat = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> simp

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- A terminal constrains none of its active port's values. -/
theorem terminal_rel_iff (d : Dir) (p : Ports) :
    (Tile.terminal d).rel p ↔ True := by
  rfl

/-- A straight tile preserves orientation: its two active ports are opposite. -/
theorem straight_rel_iff (axis : Axis) (p : Ports) :
    (Tile.straight axis).rel p ↔
      match axis with
      | .vertical => p.top ≠ p.bottom
      | .horizontal => p.left ≠ p.right := by
  cases axis with
  | vertical => simp [Tile.rel, bool_toNat_sum_eq_one_iff]
  | horizontal =>
      cases hl : p.left <;> cases hr : p.right <;> simp [Tile.rel, hl, hr]

/-- A turn also preserves orientation across its two active ports. -/
theorem turn_rel_iff (d₁ d₂ : Dir) (p : Ports) :
    (Tile.turn d₁ d₂).rel p ↔ p.get d₁ ≠ p.get d₂ := by
  simp [Tile.rel, bool_toNat_sum_eq_one_iff]

/-- The split/fanout tile allows exactly the incoming-port sets
`{top,bottom}` and `{left,right}`. -/
theorem split_rel_iff (p : Ports) :
    Tile.split.rel p ↔
      (p.top = true ∧ p.bottom = true ∧ p.left = false ∧ p.right = false) ∨
      (p.top = false ∧ p.bottom = false ∧ p.left = true ∧ p.right = true) := by
  cases hT : p.top <;> cases hB : p.bottom <;>
    cases hL : p.left <;> cases hR : p.right <;>
    simp [Tile.rel, hT, hB, hL, hR]

/-- A clause tile has exactly one incoming port among its three active sides. -/
theorem clause_rel_iff (missing : Dir) (p : Ports) :
    (Tile.clause missing).rel p ↔
      exactlyOneTrue ((Tile.clausePorts missing).map p.get) := by
  cases missing <;>
    simp [Tile.rel, Tile.clausePorts, clausePortSum, exactlyOneTrue_three_iff, Ports.get]

/-- A concrete empty tile fixes all four boundary ports to mines. -/
theorem empty_fullRel_iff (p : Ports) :
    Tile.empty.fullRel p ↔
      p.top = true ∧ p.right = true ∧ p.bottom = true ∧ p.left = true := by
  simp only [Tile.fullRel, Tile.rel, Tile.inactiveFixed, Tile.active, true_and, Bool.false_eq_true,
    ↓reduceIte]
  constructor
  · intro h
    exact ⟨h .top (by decide), h .right (by decide), h .bottom (by decide), h .left (by decide)⟩
  · intro h d
    cases d <;> simp_all

/-- A concrete bottom-terminal tile fixes its other three ports and leaves the
bottom port free. -/
theorem terminal_bottom_fullRel_iff (p : Ports) :
    (Tile.terminal .bottom).fullRel p ↔
      p.top = true ∧ p.right = true ∧ p.left = true := by
  simp only [Tile.fullRel, Tile.rel, Tile.inactiveFixed, Tile.active, true_and]
  constructor
  · intro h
    exact ⟨h .top (by decide), h .right (by decide), h .left (by decide)⟩
  · intro h d hd
    cases d <;> simp_all

/-- A concrete horizontal straight tile fixes top and bottom to mines and
requires complementary left/right orientation bits. -/
theorem straight_horizontal_fullRel_iff (p : Ports) :
    (Tile.straight .horizontal).fullRel p ↔
      p.top = true ∧ p.bottom = true ∧
        ((p.left = true ∧ p.right = false) ∨
         (p.left = false ∧ p.right = true)) := by
  simp only [Tile.fullRel, Tile.rel, Tile.inactiveFixed, Tile.active, decide_eq_true_eq, reduceCtorEq]
  constructor
  · rintro ⟨hrel, hfixed⟩
    have htop := hfixed .top (by decide)
    have hbottom := hfixed .bottom (by decide)
    refine ⟨htop, hbottom, ?_⟩
    cases hl : p.left <;> cases hr : p.right <;> simp_all
  · rintro ⟨htop, hbottom, hlr⟩
    refine ⟨?_, ?_⟩
    · cases hl : p.left <;> cases hr : p.right <;> simp_all
    · intro d hd
      cases d <;> simp_all

/-- A concrete clause tile omitting bottom fixes bottom to a mine and has
exactly one incoming top/right/left port. -/
theorem clause_bottom_fullRel_iff (p : Ports) :
    (Tile.clause .bottom).fullRel p ↔
      p.bottom = true ∧
        p.top.toNat + p.right.toNat + p.left.toNat = 1 := by
  simp [Tile.fullRel, Tile.rel, Tile.inactiveFixed, Tile.active, clausePortSum]
  constructor <;> rintro ⟨hsum, hbottom⟩ <;> exact ⟨hbottom, hsum⟩

/-- Two Boolean port bits glue across one internal gap when exactly one is
`true`. -/
def ExactlyOne (a b : Bool) : Prop :=
  a.toNat + b.toNat = 1

@[simp] theorem exactlyOne_iff_ne (a b : Bool) : ExactlyOne a b ↔ a ≠ b :=
  bool_toNat_sum_eq_one_iff a b

/-- A rectangular coarse grid of macro tiles. -/
structure Grid (rows cols : Nat) where
  tile : Fin rows → Fin cols → Tile

/-- A port-bit assignment on every cell and side of a coarse grid. -/
abbrev PortAssignment {rows cols : Nat} (_grid : Grid rows cols) :=
  (r : Fin rows) → (c : Fin cols) → Ports

/-- The local relation at every cell. -/
def Grid.LocalOK {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) : Prop :=
  ∀ r c, (grid.tile r c).rel (bits r c)

/-- One horizontal internal gap row-pair `(c, c+1)` is port-compatible: both
sides are active together, and when active their bits are complementary. -/
def Grid.HGapOK {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) (r : Fin rows) (c d : Fin cols) : Prop :=
  c.val + 1 = d.val →
    (grid.tile r c).active .right = (grid.tile r d).active .left ∧
    ((grid.tile r c).active .right = true →
      ExactlyOne (bits r c).right (bits r d).left)

/-- One vertical internal gap col-pair `(r, r+1)` is port-compatible. -/
def Grid.VGapOK {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) (r s : Fin rows) (c : Fin cols) : Prop :=
  r.val + 1 = s.val →
    (grid.tile r c).active .bottom = (grid.tile s c).active .top ∧
    ((grid.tile r c).active .bottom = true →
      ExactlyOne (bits r c).bottom (bits s c).top)

/-- Every internal gap is either closed on both sides or carries two active
complementary port bits. -/
def Grid.GapsOK {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) : Prop :=
  (∀ r c d, grid.HGapOK bits r c d) ∧
  (∀ r s c, grid.VGapOK bits r s c)

/-- Satisfaction of a coarse grid: every tile satisfies its local port
relation, and every internal gap is glued complementarily. -/
def Grid.Satisfies {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) : Prop :=
  grid.LocalOK bits ∧ grid.GapsOK bits

/-- A coarse grid is satisfiable when some port-bit assignment satisfies it. -/
def Grid.Satisfiable {rows cols : Nat} (grid : Grid rows cols) : Prop :=
  ∃ bits, grid.Satisfies bits

/-- The glue theorem in expanded form: tile relations plus local horizontal
and vertical gap constraints are equivalent to grid satisfaction. -/
theorem satisfies_iff_local {rows cols : Nat} (grid : Grid rows cols)
    (bits : PortAssignment grid) :
    grid.Satisfies bits ↔
      (∀ r c, (grid.tile r c).rel (bits r c)) ∧
      (∀ r c d, c.val + 1 = d.val →
        (grid.tile r c).active .right = (grid.tile r d).active .left ∧
        ((grid.tile r c).active .right = true →
          ExactlyOne (bits r c).right (bits r d).left)) ∧
      (∀ r s c, r.val + 1 = s.val →
        (grid.tile r c).active .bottom = (grid.tile s c).active .top ∧
        ((grid.tile r c).active .bottom = true →
          ExactlyOne (bits r c).bottom (bits s c).top)) := by
  simp [Grid.Satisfies, Grid.LocalOK, Grid.GapsOK, Grid.HGapOK, Grid.VGapOK]

/-- At every active internal gap exactly one of the two facing port bits is
`true`. -/
theorem active_gap_exactly_one {rows cols : Nat} {grid : Grid rows cols}
    {bits : PortAssignment grid} (h : grid.Satisfies bits)
    {r : Fin rows} {c d : Fin cols} (hcd : c.val + 1 = d.val)
    (hactive : (grid.tile r c).active .right = true) :
    (bits r c).right.toNat + (bits r d).left.toNat = 1 := by
  exact (h.2.1 r c d hcd).2 hactive

/-- It is enough to check consecutive horizontal and vertical gaps. -/
theorem satisfies_of_successor {rows cols : Nat} {grid : Grid rows cols}
    {bits : PortAssignment grid}
    (hlocal : grid.LocalOK bits)
    (hhorizontal : ∀ (r : Fin rows) (c : Fin cols),
      (hc : c.val + 1 < cols) →
        (grid.tile r c).active .right =
            (grid.tile r ⟨c.val + 1, hc⟩).active .left ∧
        ((grid.tile r c).active .right = true →
          ExactlyOne (bits r c).right
            (bits r ⟨c.val + 1, hc⟩).left))
    (hvertical : ∀ (r : Fin rows) (c : Fin cols),
      (hr : r.val + 1 < rows) →
        (grid.tile r c).active .bottom =
            (grid.tile ⟨r.val + 1, hr⟩ c).active .top ∧
        ((grid.tile r c).active .bottom = true →
          ExactlyOne (bits r c).bottom
            (bits ⟨r.val + 1, hr⟩ c).top)) :
    grid.Satisfies bits := by
  refine ⟨hlocal, ?_⟩
  constructor
  · intro r c d hcd
    have hc : c.val + 1 < cols := by
      have hd : d.val < cols := d.isLt
      omega
    have hdEq : d = ⟨c.val + 1, hc⟩ := by
      apply Fin.ext
      exact hcd.symm
    subst hdEq
    exact hhorizontal r c hc
  · intro r s c hrs
    have hr : r.val + 1 < rows := by
      have hs : s.val < rows := s.isLt
      omega
    have hsEq : s = ⟨r.val + 1, hr⟩ := by
      apply Fin.ext
      exact hrs.symm
    subst hsEq
    exact hvertical r c hr

/-- Conversely, two tiles with complementary facing port bits glue their right
and left active ports. -/
theorem glue_horizontal_ports {t₁ t₂ : Tile} {p₁ p₂ : Ports}
    (_h₁ : t₁.active .right = true) (_h₂ : t₂.active .left = true)
    (hcomp : ExactlyOne (p₁.right) (p₂.left)) :
    p₁.right ≠ p₂.left :=
  exactlyOne_iff_ne _ _ |>.1 hcomp

/-- Two horizontal straight wire tiles joined through a complementary gap
preserve the through-going orientation: the left port of the second tile has
the same bit as the left port of the first. -/
theorem horizontal_wire_glue_preserves {p q : Ports}
    (hp : (Tile.straight .horizontal).rel p)
    (hq : (Tile.straight .horizontal).rel q)
    (hgap : ExactlyOne p.right q.left) :
    p.left = q.left := by
  have hp' : p.left ≠ p.right := (straight_rel_iff .horizontal p).1 hp
  have hq' : q.left ≠ q.right := (straight_rel_iff .horizontal q).1 hq
  have hg : p.right ≠ q.left := exactlyOne_iff_ne _ _ |>.1 hgap
  have hpR : p.right = !p.left := bool_eq_not_of_ne (Ne.symm hp')
  have hg' : q.left = !p.right := bool_eq_not_of_ne (Ne.symm hg)
  rw [hpR, Bool.not_not] at hg'
  exact hg'.symm

/-- The same parity-preservation statement for two vertical straight tiles. -/
theorem vertical_wire_glue_preserves {p q : Ports}
    (hp : (Tile.straight .vertical).rel p)
    (hq : (Tile.straight .vertical).rel q)
    (hgap : ExactlyOne p.bottom q.top) :
    p.top = q.top := by
  have hp' : p.top ≠ p.bottom := (straight_rel_iff .vertical p).1 hp
  have hq' : q.top ≠ q.bottom := (straight_rel_iff .vertical q).1 hq
  have hg : p.bottom ≠ q.top := exactlyOne_iff_ne _ _ |>.1 hgap
  have hpB : p.bottom = !p.top := bool_eq_not_of_ne (Ne.symm hp')
  have hg' : q.top = !p.bottom := bool_eq_not_of_ne (Ne.symm hg)
  rw [hpB, Bool.not_not] at hg'
  exact hg'.symm

end MinesweeperGrid
