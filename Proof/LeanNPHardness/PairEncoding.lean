import Proof.LeanNPHardness.FinEncoding

set_option backward.isDefEq.respectTransparency false

namespace LeanNPHardness

open Computability

namespace UnitEncoding

/-- The unique `Unit` value encoded over the empty alphabet. This makes the
certificate contribute exactly zero symbols when paired with an input. -/
def finEncoding : FinEncoding Unit where
  Γ := Empty
  encode _ := []
  decode _ := some ()
  decode_encode _ := rfl
  ΓFin := inferInstance

@[simp]
theorem finEncoding_encode (value : Unit) :
    finEncoding.encode value = [] :=
  rfl

end UnitEncoding

namespace PairEncoding

/-- The two tag projections partition an arbitrary tagged list by length. -/
@[simp]
theorem leftSymbols_length_add_rightSymbols_length {Γ Δ : Type}
    (symbols : List (Sum Γ Δ)) :
    (leftSymbols symbols).length + (rightSymbols symbols).length =
      symbols.length := by
  induction symbols with
  | nil => rfl
  | cons symbol symbols ih =>
      cases symbol <;> simp only [leftSymbols, rightSymbols, List.length_cons]
        <;> omega

@[simp]
theorem finEncoding_encode {α β : Type} (left : FinEncoding α)
    (right : FinEncoding β) (pair : α × β) :
    (finEncoding left right).encode pair =
      (left.encode pair.1).map Sum.inl ++ (right.encode pair.2).map Sum.inr :=
  rfl

/-- The tagged pair encoding has exactly the sum of the two component lengths. -/
@[simp]
theorem finEncoding_encode_length {α β : Type} (left : FinEncoding α)
    (right : FinEncoding β) (pair : α × β) :
    ((finEncoding left right).encode pair).length =
      (left.encode pair.1).length + (right.encode pair.2).length := by
  simp [finEncoding]

end PairEncoding

end LeanNPHardness
