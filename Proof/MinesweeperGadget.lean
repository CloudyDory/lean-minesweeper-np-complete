import Statement.Minesweeper

namespace MinesweeperStatement

/-- The abstract constraint of a canonical one-in-three gadget on three
boundary-port mine bits. -/
def OneInThree (a b c : Bool) : Prop :=
  a.toNat + b.toNat + c.toNat = 1

/-- The abstract four-port fanout relation in boundary-bit notation. -/
def FanoutRel (top right bottom left : Bool) : Prop :=
  top = bottom ∧ left = right ∧ top.toNat + left.toNat = 1

/-- The three one-in-three constraints of the NOR simulation, together with
the parity-preserving internal wires, force the output to be NOR of the two
inputs. -/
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

end MinesweeperStatement
