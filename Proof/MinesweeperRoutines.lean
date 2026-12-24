import Proof.LeanNPHardness.MachineRoutinePrimitives
import Statement.Minesweeper

set_option backward.isDefEq.respectTransparency false

/-!
# Small routine combinators used by the Minesweeper verifier

This file adds two general-purpose controls on top of the shared-stack routine
machinery:

* `loopWhile` runs a body while a predicate on the peeked head of a chosen
  stack remains true;
* `nonemptyToStack` writes a Boolean flag recording whether a stack is empty.

Both have exact step-count lemmas, so they can be composed without any hidden
time cost.
-/

namespace LeanNPHardness.Routines

open Turing StateTransition

variable {K : Type} [DecidableEq K] {Γ : K → Type}

/-- Like `loop`, but loops only while `test` accepts the peeked head. Empty and
rejected heads both exit. One test step is counted per iteration, including
the final failing test. -/
def loopWhile (k : K) (test : Option (Γ k) → Bool) (body : Routine Γ) :
    Routine Γ where
  Λ := Option body.Λ
  σ := Bool ⊕ body.σ
  entry := none
  init := Sum.inl false
  program
    | none =>
        .peek k (fun _ s => Sum.inl (test s))
          (.branch loopTest
            (.load (fun _ => Sum.inr body.init) (.goto fun _ => some body.entry))
            .halt)
    | some l =>
        liftStmt some Sum.inr (projRight body.init) (.goto fun _ => none) (body.program l)

private theorem loopWhile_run (k : K) (test : Option (Γ k) → Bool)
    (body : Routine Γ) (m : ℕ) :
    ∀ (S : ℕ → Stacks Γ) (c : ℕ → ℕ),
      (∀ i < m, body.Exits (S i) (c i) (S (i + 1))) →
      (∀ i < m, test (S i k).head? = true) →
      test (S m k).head? = false →
      ∀ (v₀ : Bool ⊕ body.σ),
        (flip Option.bind (TM2.step (loopWhile k test body).program))^[loopSteps c m]
          (some ⟨some none, v₀, S 0⟩) =
            some ⟨none, Sum.inl false, S m⟩ := by
  induction m with
  | zero =>
      intro S c _ _ htest v₀
      simp only [loopSteps, Function.iterate_one]
      change TM2.step (loopWhile k test body).program ⟨some none, v₀, S 0⟩ = _
      simp [TM2.step, loopWhile, TM2.stepAux, htest, loopTest]
  | succ m ih =>
      intro S c hbody htrue hfalse v₀
      obtain ⟨v₁, hrun⟩ := hbody 0 (by omega)
      have lifted := lift_run some Sum.inr (projRight body.init) (fun _ => rfl)
        (.goto fun _ => none) body.program (loopWhile k test body).program (fun _ => rfl)
        (c 0) _ _ _ _ _ hrun
      have testStep : TM2.step (loopWhile k test body).program ⟨some none, v₀, S 0⟩ =
          some ⟨some (some body.entry), Sum.inr body.init, S 0⟩ := by
        have ht : test (S 0 k).head? = true := htrue 0 (by omega)
        simp [TM2.step, loopWhile, TM2.stepAux, loopTest, ht]
      rw [loopSteps, show c 0 + 1 + loopSteps (fun i => c (i + 1)) m =
        loopSteps (fun i => c (i + 1)) m + (c 0 + 1) by omega,
        Function.iterate_add_apply, Function.iterate_succ_apply]
      change (flip Option.bind (TM2.step (loopWhile k test body).program))^[
          loopSteps (fun i => c (i + 1)) m]
        ((flip Option.bind (TM2.step (loopWhile k test body).program))^[c 0]
          (TM2.step (loopWhile k test body).program ⟨some none, v₀, S 0⟩)) = _
      rw [testStep, lifted]
      simp only [TM2.stepAux]
      exact ih (fun i => S (i + 1)) (fun i => c (i + 1))
        (fun i hi => hbody (i + 1) (by omega))
        (fun i hi => htrue (i + 1) (by omega))
        (by simpa using hfalse)
        (Sum.inr v₁)

/-- Exact exit theorem for `loopWhile`. -/
theorem loopWhile_exits (k : K) (test : Option (Γ k) → Bool)
    (body : Routine Γ) (m : ℕ) (S : ℕ → Stacks Γ) (c : ℕ → ℕ)
    (hbody : ∀ i < m, body.Exits (S i) (c i) (S (i + 1)))
    (htrue : ∀ i < m, test (S i k).head? = true)
    (hfalse : test (S m k).head? = false) :
    (loopWhile k test body).Exits (S 0) (loopSteps c m) (S m) :=
  ⟨Sum.inl false, loopWhile_run k test body m S c hbody htrue hfalse (Sum.inl false)⟩

/-- Push `yesVal` to `dst` exactly when `src` is nonempty, and `noVal`
otherwise. This costs one step. It leaves `src` unchanged. -/
def nonemptyToStack (src dst : K) (yesVal noVal : Γ dst) : Routine Γ where
  Λ := Unit
  σ := Bool
  entry := ()
  init := false
  program _ :=
    .peek src (fun _ s => s.isSome)
      (.branch id
        (.push dst (fun _ => yesVal) .halt)
        (.push dst (fun _ => noVal) .halt))

theorem nonemptyToStack_exits (src dst : K) (yesVal noVal : Γ dst) (S : Stacks Γ) :
    (nonemptyToStack src dst yesVal noVal).Exits S 1
      (Function.update S dst
        ((if (S src).head?.isSome then yesVal else noVal) :: S dst)) := by
  refine ⟨Option.isSome (S src).head?, ?_⟩
  simp only [Function.iterate_one]
  change TM2.step (nonemptyToStack src dst yesVal noVal).program ⟨some (), false, S⟩ = _
  cases hsrc : S src with
  | nil => simp [nonemptyToStack, TM2.step, TM2.stepAux, hsrc, Function.update]
  | cons a rest => simp [nonemptyToStack, TM2.step, TM2.stepAux, hsrc, Function.update]

end LeanNPHardness.Routines
