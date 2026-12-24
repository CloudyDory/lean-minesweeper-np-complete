import Proof.MinesweeperGrid

/-!
# Abstract NOR, fanout, and crossover gadgets

This file proves the Boolean algebra behind the fixed macro gadgets used by
the grid compiler.  A clause-tile one-in-three relation is written
`OneInThree`.  Three such relations with two parity-corrected wire joins
implement a NOR gate.  A five-NOR network implements XOR, and three XOR gates
in the standard triangle topology implement a planar crossover.
-/

namespace MinesweeperGrid

/-- Exactly one of three Boolean values is `true`. -/
def OneInThree (a b c : Bool) : Prop :=
  a.toNat + b.toNat + c.toNat = 1

/-- A three-port NOR gate relation. -/
def NorRel (a b c : Bool) : Prop :=
  c = (!a && !b)

/-- One-in-three clause constraints with shared auxiliary wires, without
pre-joining the two copies of each auxiliary signal. -/
def ClauseNor (a b c x1 x3 y2 y3 z : Bool) : Prop :=
  OneInThree a x1 c ∧ OneInThree b y2 c ∧ OneInThree x3 y3 z ∧ x1 = x3 ∧ y2 = y3

/-- Three one-in-three clause tiles and two parity-corrected wires force the
shared output to be NOR.  This is the algebraic core of the concrete NOR
block. -/
theorem nor_from_oneInThree
    (a b c x1 x3 y2 y3 z : Bool)
    (h1 : OneInThree a x1 c)
    (h2 : OneInThree b y2 c)
    (h3 : OneInThree x3 y3 z)
    (hx : x1 = x3)
    (hy : y2 = y3) :
    c = (!a && !b) := by
  subst hx
  subst hy
  unfold OneInThree at h1 h2 h3
  cases a <;> cases b <;> cases c <;>
    cases x1 <;> cases y2 <;> cases z <;>
    simp_all

theorem clauseNor_iff (a b c : Bool) :
    (∃ x y z, OneInThree a x c ∧ OneInThree b y c ∧ OneInThree x y z) ↔
      NorRel a b c := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3⟩
    exact nor_from_oneInThree a b c x x y y z h1 h2 h3 rfl rfl
  · intro hnor
    cases a <;> cases b <;> cases c <;> simp [NorRel] at hnor
    · exact ⟨false, false, true,
        by simp [OneInThree], by simp [OneInThree], by simp [OneInThree]⟩
    · exact ⟨true, false, false,
        by simp [OneInThree], by simp [OneInThree], by simp [OneInThree]⟩
    · exact ⟨false, true, false,
        by simp [OneInThree], by simp [OneInThree], by simp [OneInThree]⟩
    · exact ⟨false, false, true,
        by simp [OneInThree], by simp [OneInThree], by simp [OneInThree]⟩

/-- A split/fanout tile duplicates the vertical orientation and its
complement horizontally. -/
theorem split_fanout_semantics (p : Ports) :
    Tile.split.rel p ↔
      p.top = p.bottom ∧ p.left = p.right ∧
        (p.top = true ↔ p.left = false) := by
  cases hT : p.top <;> cases hB : p.bottom <;>
    cases hL : p.left <;> cases hR : p.right <;>
    simp [Tile.rel, hT, hB, hL, hR]

/-- Boolean exclusive-or. -/
def boolXor (a b : Bool) : Bool :=
  if a then !b else b

@[simp] theorem boolXor_false_left (b : Bool) : boolXor false b = b := rfl
@[simp] theorem boolXor_false_right (a : Bool) : boolXor a false = a := by
  cases a <;> rfl
@[simp] theorem boolXor_true_left (b : Bool) : boolXor true b = !b := rfl
@[simp] theorem boolXor_true_right (a : Bool) : boolXor a true = !a := by
  cases a <;> rfl

/-- An XOR relation between two inputs and one output. -/
def XorRel (a b c : Bool) : Prop :=
  c = boolXor a b

/-- Five-NOR implementation of XOR.  The internal NOR gates are `n₁` through
`n₄`; the final NOR gate produces the output. -/
def XorOfNor (a b c : Bool) : Prop :=
  ∃ n₁ n₂ n₃ n₄,
    NorRel a b n₁ ∧
    NorRel a n₁ n₂ ∧
    NorRel b n₁ n₃ ∧
    NorRel n₂ n₃ n₄ ∧
    NorRel n₁ n₄ c

theorem xorOfNor_iff (a b c : Bool) :
    XorOfNor a b c ↔ XorRel a b c := by
  constructor
  · rintro ⟨n₁, n₂, n₃, n₄, h₁, h₂, h₃, h₄, h₅⟩
    simp only [NorRel] at h₁ h₂ h₃ h₄ h₅
    subst n₁
    subst n₂
    subst n₃
    subst n₄
    subst c
    cases a <;> cases b <;> simp [XorRel, boolXor]
  · intro hxor
    let n₁ := !a && !b
    let n₂ := !a && b
    let n₃ := a && !b
    let n₄ := !boolXor a b
    refine ⟨n₁, n₂, n₃, n₄, ?_, ?_, ?_, ?_, ?_⟩
    · cases a <;> cases b <;> simp [NorRel, n₁]
    · cases a <;> cases b <;> simp [NorRel, n₁, n₂]
    · cases a <;> cases b <;> simp [NorRel, n₁, n₃]
    · cases a <;> cases b <;> simp [NorRel, n₂, n₃, n₄, boolXor]
    · rw [XorRel] at hxor
      subst hxor
      cases a <;> cases b <;> simp [NorRel, n₁, n₄, XorRel, boolXor]

/-- The abstract three-XOR planar crossover: the middle XOR is shared by the
two complementary routes. -/
def ThreeXorCrossover (x y x' y' : Bool) : Prop :=
  ∃ t, XorRel x y t ∧ XorRel x t y' ∧ XorRel y t x'

theorem threeXorCrossover_iff (x y x' y' : Bool) :
    ThreeXorCrossover x y x' y' ↔ x' = x ∧ y' = y := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    simp only [XorRel, boolXor] at h1 h2 h3
    cases x <;> cases y <;> simp_all
  · rintro ⟨hx, hy⟩
    subst x'
    subst y'
    refine ⟨boolXor x y, by simp [XorRel], ?_, ?_⟩
    · cases x <;> cases y <;> simp [XorRel, boolXor]
    · cases x <;> cases y <;> simp [XorRel, boolXor]

/-- Fifteen NOR gates realize a planar crossover preserving both through
signals. -/
def NorCrossover (x y x' y' : Bool) : Prop :=
  ∃ t, XorOfNor x y t ∧ XorOfNor x t y' ∧ XorOfNor y t x'

theorem norCrossover_iff (x y x' y' : Bool) :
    NorCrossover x y x' y' ↔ x' = x ∧ y' = y := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    rw [xorOfNor_iff] at h1 h2 h3
    exact (threeXorCrossover_iff x y x' y').1 ⟨t, h1, h2, h3⟩
  · intro hpres
    obtain ⟨t, h1, h2, h3⟩ := (threeXorCrossover_iff x y x' y').2 hpres
    refine ⟨t, ?_, ?_, ?_⟩ <;> rw [xorOfNor_iff] <;> assumption

/-- Applying a same-parity wire preserves a port bit, while an odd number of
plain straight tiles negates it.  This packages the parity correction used by
the NOR block to turn parities into exact equality. -/
theorem parity_preserving_wire_eq (x : Bool) (evenFlips : Bool)
    (h : evenFlips = false) :
    (if evenFlips then !x else x) = x := by
  simp [h]

end MinesweeperGrid
