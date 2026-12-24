import Mathlib.Computability.TuringMachine.Computable
import Statement.Complexity

set_option backward.isDefEq.respectTransparency false

universe u

namespace LeanNPHardness

open Computability

namespace FinEncoding

@[simp] theorem toEncoding_encode {α : Type u} (e : FinEncoding α) :
    e.toEncoding.encode = e.encode := rfl

@[simp] theorem toEncoding_decode {α : Type u} (e : FinEncoding α) :
    e.toEncoding.decode = e.decode := rfl

theorem encode_injective {α : Type u} (e : FinEncoding α) :
    Function.Injective e.encode :=
  e.toEncoding.encode_injective

end FinEncoding

/-! The unbundled mathlib encodings are plain definitions, so their fields no
longer reduce under `simp`. These lemmas restore the reductions that the old
structure-literal definitions provided. -/

@[simp] theorem encodingNatBool_encode : encodingNatBool.encode = encodeNat := rfl
@[simp] theorem encodingNatBool_decode (l : List Bool) :
    encodingNatBool.decode l = some (decodeNat l) := rfl
@[simp] theorem encodingNatΓ'_encode :
    encodingNatΓ'.encode = fun n => (encodeNat n).map inclusionBoolΓ' := rfl
@[simp] theorem unaryEncodingNat_encode : unaryEncodingNat.encode = unaryEncodeNat := rfl
@[simp] theorem unaryEncodingNat_decode (l : List Bool) :
    unaryEncodingNat.decode l = some (unaryDecodeNat l) := rfl
@[simp] theorem encodingBoolBool_encode : encodingBoolBool.encode = encodeBool := rfl
@[simp] theorem encodingBoolBool_decode (l : List Bool) :
    encodingBoolBool.decode l = some (decodeBool l) := rfl
@[simp] theorem encodeBool_apply (b : Bool) : encodeBool b = [b] := rfl

/-! The standard encodings are structure literals, exactly as in pre-2026
mathlib, so that unfolding one (`simp only [finEncodingNatBool]`) exposes its
`encode` field directly. Each is definitionally `FinEncoding.ofEncoding` of the
corresponding unbundled mathlib encoding. -/

/-- Binary encoding of natural numbers over `Bool`. -/
def finEncodingNatBool : FinEncoding ℕ where
  Γ := Bool
  encode := encodeNat
  decode n := some (decodeNat n)
  decode_encode n := congr_arg _ (decode_encodeNat n)
  ΓFin := inferInstance

/-- Binary encoding of natural numbers over mathlib's `Γ'`. -/
def finEncodingNatΓ' : FinEncoding ℕ where
  Γ := Γ'
  encode x := List.map inclusionBoolΓ' (encodeNat x)
  decode x := some (decodeNat (List.map sectionΓ'Bool x))
  decode_encode := encodingNatΓ'.decode_encode
  ΓFin := inferInstance

/-- Unary encoding of natural numbers over `Bool`. -/
def unaryFinEncodingNat : FinEncoding ℕ where
  Γ := Bool
  encode := unaryEncodeNat
  decode n := some (unaryDecodeNat n)
  decode_encode n := congr_arg _ (unary_decode_encode_nat n)
  ΓFin := inferInstance

/-- Encoding of a Boolean as a single symbol. -/
abbrev finEncodingBoolBool : FinEncoding Bool := boolEncoding

theorem finEncodingNatBool_eq_ofEncoding :
    finEncodingNatBool = FinEncoding.ofEncoding encodingNatBool := rfl

theorem unaryFinEncodingNat_eq_ofEncoding :
    unaryFinEncodingNat = FinEncoding.ofEncoding unaryEncodingNat := rfl

theorem finEncodingBoolBool_eq_ofEncoding :
    finEncodingBoolBool = FinEncoding.ofEncoding encodingBoolBool := rfl

/-- A function computed by a finite two-stack Turing machine, with the bundled
alphabets supplied to mathlib's `Turing.TM2Computable`. -/
abbrev TM2Computable {α β : Type} (ea : FinEncoding α)
    (eb : FinEncoding β) (f : α → β) : Type 1 :=
  Turing.TM2Computable (αΓ := ea.Γ) (βΓ := eb.Γ) ea.encode eb.encode f

/-- A function computed by a finite two-stack Turing machine within an explicit
time function, with the bundled alphabets supplied to mathlib's
`Turing.TM2ComputableInTime`. -/
abbrev TM2ComputableInTime {α β : Type} (ea : FinEncoding α)
    (eb : FinEncoding β) (f : α → β) : Type 1 :=
  Turing.TM2ComputableInTime (αΓ := ea.Γ) (βΓ := eb.Γ) ea.encode eb.encode f

/-- The identity is computable in polynomial time for any bundled encoding. -/
noncomputable def idComputableInPolyTime {α : Type} (ea : FinEncoding α) :
    TM2ComputableInPolyTime ea ea id :=
  Turing.idComputableInPolyTime ea.encode

end LeanNPHardness
