import Mathlib.Computability.TuringMachine.Computable

/-!
# Basic polynomial-time complexity definitions

These are the standard bundled-encoding, machine-based definitions used by
the target statement.  A language in NP is witnessed by a total polynomial-
time verifier taking an input and a Boolean-string certificate; NP-hardness
and NP-completeness are then defined in terms of polynomial-time many-one
reductions.
-/

universe u

namespace LeanNPHardness

open Computability

/-- A finite alphabet together with an injective encoding of a type over it. -/
structure FinEncoding (α : Type u) where
  Γ : Type
  encode : α → List Γ
  decode : List Γ → Option α
  decode_encode : ∀ x, decode (encode x) = some x
  ΓFin : Fintype Γ

attribute [instance] FinEncoding.ΓFin
attribute [simp] FinEncoding.decode_encode

namespace FinEncoding

/-- Bundle an unbundled Mathlib encoding over a finite alphabet. -/
@[reducible]
def ofEncoding {α : Type u} {Γ : Type} [Fintype Γ] (e : Encoding α Γ) :
    FinEncoding α where
  Γ := Γ
  encode := e.encode
  decode := e.decode
  decode_encode := e.decode_encode
  ΓFin := inferInstance

/-- The underlying Mathlib encoding. -/
def toEncoding {α : Type u} (e : FinEncoding α) : Encoding α e.Γ where
  encode := e.encode
  decode := e.decode
  decode_encode := e.decode_encode

end FinEncoding

/-- A decision language over a type with a fixed finite encoding. -/
structure EncodedLanguage (α : Type u) where
  encoding : FinEncoding α
  accepts : α → Prop

/-- A polynomial-time machine computing a function between encoded types. -/
abbrev TM2ComputableInPolyTime {α β : Type}
    (ea : FinEncoding α) (eb : FinEncoding β) (f : α → β) : Type 1 :=
  Turing.TM2ComputableInPolyTime (αΓ := ea.Γ) (βΓ := eb.Γ)
    ea.encode eb.encode f

/-- A semantic many-one reduction whose map is computed in polynomial time. -/
structure PolytimeManyOneReduction {α β : Type}
    (sourceEncoding : FinEncoding α) (targetEncoding : FinEncoding β)
    (source : α → Prop) (target : β → Prop) where
  map : α → β
  correct : ∀ x, source x ↔ target (map x)
  polytime :
    Nonempty (TM2ComputableInPolyTime sourceEncoding targetEncoding map)

namespace PairEncoding

def leftSymbols {Γ Δ : Type} : List (Sum Γ Δ) → List Γ
  | [] => []
  | Sum.inl symbol :: symbols => symbol :: leftSymbols symbols
  | Sum.inr _ :: symbols => leftSymbols symbols

def rightSymbols {Γ Δ : Type} : List (Sum Γ Δ) → List Δ
  | [] => []
  | Sum.inl _ :: symbols => rightSymbols symbols
  | Sum.inr symbol :: symbols => symbol :: rightSymbols symbols

@[simp] theorem leftSymbols_map_inl {Γ Δ : Type} (symbols : List Γ) :
    leftSymbols (symbols.map (Sum.inl : Γ → Sum Γ Δ)) = symbols := by
  induction symbols with
  | nil => rfl
  | cons symbol symbols ih => simp [leftSymbols, ih]

@[simp] theorem leftSymbols_map_inr {Γ Δ : Type} (symbols : List Δ) :
    leftSymbols (symbols.map (Sum.inr : Δ → Sum Γ Δ)) = [] := by
  induction symbols with
  | nil => rfl
  | cons symbol symbols ih => simp [leftSymbols, ih]

@[simp] theorem rightSymbols_map_inl {Γ Δ : Type} (symbols : List Γ) :
    rightSymbols (symbols.map (Sum.inl : Γ → Sum Γ Δ)) = [] := by
  induction symbols with
  | nil => rfl
  | cons symbol symbols ih => simp [rightSymbols, ih]

@[simp] theorem rightSymbols_map_inr {Γ Δ : Type} (symbols : List Δ) :
    rightSymbols (symbols.map (Sum.inr : Δ → Sum Γ Δ)) = symbols := by
  induction symbols with
  | nil => rfl
  | cons symbol symbols ih => simp [rightSymbols, ih]

@[simp] theorem leftSymbols_append {Γ Δ : Type} (first second : List (Sum Γ Δ)) :
    leftSymbols (first ++ second) = leftSymbols first ++ leftSymbols second := by
  induction first with
  | nil => rfl
  | cons symbol symbols ih =>
      cases symbol <;> simp [leftSymbols, ih]

@[simp] theorem rightSymbols_append {Γ Δ : Type} (first second : List (Sum Γ Δ)) :
    rightSymbols (first ++ second) = rightSymbols first ++ rightSymbols second := by
  induction first with
  | nil => rfl
  | cons symbol symbols ih =>
      cases symbol <;> simp [rightSymbols, ih]

def finEncoding {α β : Type} (left : FinEncoding α) (right : FinEncoding β) :
    FinEncoding (α × β) where
  Γ := Sum left.Γ right.Γ
  encode pair :=
    (left.encode pair.1).map Sum.inl ++ (right.encode pair.2).map Sum.inr
  decode symbols :=
    match left.decode (leftSymbols symbols), right.decode (rightSymbols symbols) with
    | some first, some second => some (first, second)
    | _, _ => none
  decode_encode pair := by
    simp [left.decode_encode, right.decode_encode]
  ΓFin := inferInstance

end PairEncoding

/-- A single Boolean symbol. -/
def boolEncoding : FinEncoding Bool :=
  FinEncoding.ofEncoding encodingBoolBool

namespace EncodedLanguage

/-- Literal Boolean strings as certificates. -/
def certificateEncoding : FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode := fun _ => rfl
  ΓFin := Bool.fintype

/-- A total polynomial-time verifier for a language, with Boolean-string
certificates and an explicit polynomial bound on certificate length. -/
structure PolytimeVerifier {α : Type} (problem : EncodedLanguage α) where
  verify : α × List Bool → Bool
  certificateBound : Polynomial ℕ
  sound : ∀ input witness, verify (input, witness) = true → problem.accepts input
  complete : ∀ input, problem.accepts input → ∃ witness : List Bool,
    witness.length ≤ certificateBound.eval (problem.encoding.encode input).length ∧
      verify (input, witness) = true
  polytime :
    Nonempty
      (TM2ComputableInPolyTime
        (PairEncoding.finEncoding problem.encoding certificateEncoding)
        boolEncoding
        verify)

/-- Verifier characterization of nondeterministic polynomial time. -/
def InNP {α : Type} (problem : EncodedLanguage α) : Prop :=
  Nonempty (PolytimeVerifier problem)

/-- Polynomial-time many-one reduction between encoded decision languages. -/
abbrev PolytimeReducesTo {α β : Type}
    (source : EncodedLanguage α) (target : EncodedLanguage β) :=
  PolytimeManyOneReduction source.encoding target.encoding
    source.accepts target.accepts

/-- Every language in NP has a polynomial-time reduction to a fixed language. -/
def NPHard {α : Type} (problem : EncodedLanguage α) : Prop :=
  ∀ {β : Type} (source : EncodedLanguage β),
    source.InNP → Nonempty (source.PolytimeReducesTo problem)

/-- NP-complete means NP-hard and in NP. -/
def NPComplete {α : Type} (problem : EncodedLanguage α) : Prop :=
  problem.NPHard ∧ problem.InNP

end EncodedLanguage

end LeanNPHardness
