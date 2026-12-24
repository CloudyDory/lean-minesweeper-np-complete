import Proof.MinesweeperGrid
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Fixed-size scan-block interface

The planar clause-scan compiler reduces each CNF cell to one of three local
relations:

* `none`:     `bottom = top` and `right = left`;
* `positive`: `bottom = top` and `right = left || top`;
* `negative`: `bottom = top` and `right = left || !top`.

This file serializes the fixed `84 × 84` macro-block interface used by the
compiler.  The four boundary ports are placed at the middle cells of the four
sides:

* top:    `(0, 41)`, top side;
* right:  `(41, 83)`, right side;
* bottom: `(83, 41)`, bottom side;
* left:   `(41, 0)`, left side.

A `ScanBlock` bundles a primitive `Grid 84 84` together with:

1. a proof that every non-port outer side is closed (`outer_closed`);
2. a proof that the four designated outer port sides are active;
3. a proof that a primitive-grid port assignment exists exactly for the four
   Boolean values satisfying the declared `ScanKind` relation.

This is the exact certificate expected from a concrete fixed macro layout.
-/

namespace MinesweeperGrid

/-- The three local scan-update kinds. -/
inductive ScanKind
  | none
  | positive
  | negative
  | anchorFalse
  | anchorTrue
  deriving DecidableEq, Fintype, Repr

/-- The Boolean literal contribution to the running clause state. -/
def ScanKind.literal : ScanKind → Bool → Bool
  | .none, _ => false
  | .positive, x => x
  | .negative, x => !x
  | .anchorFalse, _ => false
  | .anchorTrue, _ => false

/-- The local four-boundary-bit relation of a scan block. -/
def ScanKind.Rel : ScanKind → Bool → Bool → Bool → Bool → Prop
  | .none, x, s, x', s' => x' = x ∧ s' = s
  | .positive, x, s, x', s' => x' = x ∧ s' = (s || x)
  | .negative, x, s, x', s' => x' = x ∧ s' = (s || !x)
  | .anchorFalse, _, s, _, s' => s = false ∧ s' = false
  | .anchorTrue, _, s, _, s' => s = true ∧ s' = true

@[simp] theorem none_rel_iff (x s x' s' : Bool) :
    ScanKind.none.Rel x s x' s' ↔ x' = x ∧ s' = s := by
  rfl

@[simp] theorem positive_rel_iff (x s x' s' : Bool) :
    ScanKind.positive.Rel x s x' s' ↔ x' = x ∧ s' = (s || x) := by
  rfl

@[simp] theorem negative_rel_iff (x s x' s' : Bool) :
    ScanKind.negative.Rel x s x' s' ↔ x' = x ∧ s' = (s || !x) := by
  rfl

@[simp] theorem anchorFalse_rel_iff (x s x' s' : Bool) :
    ScanKind.anchorFalse.Rel x s x' s' ↔ s = false ∧ s' = false := by
  rfl

@[simp] theorem anchorTrue_rel_iff (x s x' s' : Bool) :
    ScanKind.anchorTrue.Rel x s x' s' ↔ s = true ∧ s' = true := by
  rfl

/-- Width and height reserved for one primitive scan block. -/
def scanBlockStride : Nat := 84

/-- Middle coordinate of a `84 × 84` scan block. -/
def scanBlockMid : Nat := 41

/-- Last coordinate of a `84 × 84` scan block. -/
def scanBlockLast : Nat := 83

/-- Port-cell coordinates fixed for every `84 × 84` scan block. -/
def blockTopRow : Fin scanBlockStride := ⟨0, by decide⟩
def blockMidRow : Fin scanBlockStride := ⟨scanBlockMid, by decide⟩
def blockBottomRow : Fin scanBlockStride := ⟨scanBlockLast, by decide⟩
def blockLeftCol : Fin scanBlockStride := ⟨0, by decide⟩
def blockMidCol : Fin scanBlockStride := ⟨scanBlockMid, by decide⟩
def blockRightCol : Fin scanBlockStride := ⟨scanBlockLast, by decide⟩

/-- The four boundary port values of one `84 × 84` primitive grid. -/
def BlockBoundaryBits (grid : Grid scanBlockStride scanBlockStride)
    (bits : PortAssignment grid)
    (x s x' s' : Bool) : Prop :=
  (bits blockTopRow blockMidCol).top = x ∧
  (bits blockMidRow blockRightCol).right = s' ∧
  (bits blockBottomRow blockMidCol).bottom = x' ∧
  (bits blockMidRow blockLeftCol).left = s

/-- The primitive block is satisfiable with the four specified raw boundary
port bits. -/
def BlockBoundarySatisfiable (grid : Grid scanBlockStride scanBlockStride)
    (x s x' s' : Bool) : Prop :=
  ∃ bits, grid.Satisfies bits ∧ BlockBoundaryBits grid bits x s x' s'

/-- On the outer frame of a block, exactly the four designated port sides are
active. -/
def BlockOuterPortsOnly (grid : Grid scanBlockStride scanBlockStride) : Prop :=
  (grid.tile blockTopRow blockMidCol).active .top = true ∧
  (grid.tile blockMidRow blockRightCol).active .right = true ∧
  (grid.tile blockBottomRow blockMidCol).active .bottom = true ∧
  (grid.tile blockMidRow blockLeftCol).active .left = true ∧
  (∀ c : Fin scanBlockStride,
    (grid.tile blockTopRow c).active .top =
      (decide (c = blockMidCol) && (grid.tile blockTopRow blockMidCol).active .top)) ∧
  (∀ c : Fin scanBlockStride,
    (grid.tile blockBottomRow c).active .bottom =
      (decide (c = blockMidCol) && (grid.tile blockBottomRow blockMidCol).active .bottom)) ∧
  (∀ r : Fin scanBlockStride,
    (grid.tile r blockLeftCol).active .left =
      (decide (r = blockMidRow) && (grid.tile blockMidRow blockLeftCol).active .left)) ∧
  (∀ r : Fin scanBlockStride,
    (grid.tile r blockRightCol).active .right =
      (decide (r = blockMidRow) && (grid.tile blockMidRow blockRightCol).active .right))

/-- A complete fixed `84 × 84` realization certificate for a local scan kind. -/
structure ScanBlock where
  kind : ScanKind
  grid : Grid scanBlockStride scanBlockStride
  outer_ports_only : BlockOuterPortsOnly grid
  boundary_iff :
    ∀ x s x' s',
      BlockBoundarySatisfiable grid x s x' s' ↔ kind.Rel x s x' s'

/-- Convenience accessor: the four boundary bits of a certified block. -/
theorem ScanBlock.satisfies_iff (block : ScanBlock) (x s x' s' : Bool) :
    BlockBoundarySatisfiable block.grid x s x' s' ↔
      block.kind.Rel x s x' s' :=
  block.boundary_iff x s x' s'

/-- A fixed macro contract used by the next compilation layer: one certified
block for each of the three local scan kinds. -/
structure ScanBlockFamily where
  block : ScanKind → ScanBlock
  kind_eq : ∀ k, (block k).kind = k

namespace ScanBlockFamily

variable (family : ScanBlockFamily)

/-- The `none` block of a certified family. -/
def noneBlock : ScanBlock := family.block .none

/-- The positive OR block of a certified family. -/
def positiveBlock : ScanBlock := family.block .positive

/-- The negative OR block of a certified family. -/
def negativeBlock : ScanBlock := family.block .negative

/-- The initial-state anchor forcing both horizontal port bits to `false`. -/
def anchorFalseBlock : ScanBlock := family.block .anchorFalse

/-- The accepting-state anchor forcing both horizontal port bits to `true`. -/
def anchorTrueBlock : ScanBlock := family.block .anchorTrue

theorem none_iff (x s x' s' : Bool) :
    BlockBoundarySatisfiable family.noneBlock.grid x s x' s' ↔
      x' = x ∧ s' = s := by
  dsimp only [noneBlock]
  rw [ScanBlock.satisfies_iff, family.kind_eq .none]
  exact none_rel_iff x s x' s'

theorem positive_iff (x s x' s' : Bool) :
    BlockBoundarySatisfiable family.positiveBlock.grid x s x' s' ↔
      x' = x ∧ s' = (s || x) := by
  dsimp only [positiveBlock]
  rw [ScanBlock.satisfies_iff, family.kind_eq .positive]
  exact positive_rel_iff x s x' s'

theorem negative_iff (x s x' s' : Bool) :
    BlockBoundarySatisfiable family.negativeBlock.grid x s x' s' ↔
      x' = x ∧ s' = (s || !x) := by
  dsimp only [negativeBlock]
  rw [ScanBlock.satisfies_iff, family.kind_eq .negative]
  exact negative_rel_iff x s x' s'

theorem anchorFalse_iff (x s x' s' : Bool) :
    BlockBoundarySatisfiable family.anchorFalseBlock.grid x s x' s' ↔
      s = false ∧ s' = false := by
  dsimp only [anchorFalseBlock]
  rw [ScanBlock.satisfies_iff, family.kind_eq .anchorFalse]
  exact anchorFalse_rel_iff x s x' s'

theorem anchorTrue_iff (x s x' s' : Bool) :
    BlockBoundarySatisfiable family.anchorTrueBlock.grid x s x' s' ↔
      s = true ∧ s' = true := by
  dsimp only [anchorTrueBlock]
  rw [ScanBlock.satisfies_iff, family.kind_eq .anchorTrue]
  exact anchorTrue_rel_iff x s x' s'

def blockRowOf {rows : Nat} (r : Fin (scanBlockStride * rows)) : Fin rows :=
  ⟨r.val / scanBlockStride, Nat.div_lt_of_lt_mul r.isLt⟩

def blockColOf {cols : Nat} (c : Fin (scanBlockStride * cols)) : Fin cols :=
  ⟨c.val / scanBlockStride, Nat.div_lt_of_lt_mul c.isLt⟩

def localRow {rows : Nat} (r : Fin (scanBlockStride * rows)) :
    Fin scanBlockStride :=
  ⟨r.val % scanBlockStride, Nat.mod_lt _ (by decide)⟩

def localCol {cols : Nat} (c : Fin (scanBlockStride * cols)) :
    Fin scanBlockStride :=
  ⟨c.val % scanBlockStride, Nat.mod_lt _ (by decide)⟩

/-- Substitute one certified `84 × 84` scan block at every cell of a rectangular
macro plan, producing an ordinary primitive-tile grid. -/
def flatten {rows cols : Nat} (family : ScanBlockFamily)
    (kindAt : Fin rows → Fin cols → ScanKind) :
    Grid (scanBlockStride * rows) (scanBlockStride * cols) where
  tile := fun r c =>
    (family.block (kindAt (blockRowOf r) (blockColOf c))).grid.tile
      (localRow r) (localCol c)

end ScanBlockFamily

end MinesweeperGrid
