import Mathlib.Tactic.Linarith

/-!
# Uniform flat-map indexing

Generic random-access lemma for flat maps whose pieces all have the same
length.  It is shared by the machine-tableau and Minesweeper proof layers.
-/

namespace LeanNPHardness

/-- Indexing into a flat map whose pieces have uniform length. -/
theorem getElem?_flatMap_uniform {α β : Type} (L : List α) (f : α → List β) (D : ℕ)
    (hf : ∀ x, (f x).length = D) (m i : ℕ) (hm : m < L.length) (hi : i < D) :
    (L.flatMap f)[m * D + i]? = (f (L[m]'hm))[i]? := by
  induction L generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
      cases m with
      | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero]
          rw [List.getElem?_append_left (by rw [hf]; exact hi)]
      | succ m =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem?_append_right (by rw [hf]; rw [Nat.succ_mul]; omega)]
          rw [hf, show (m + 1) * D + i - D = m * D + i by
            rw [Nat.succ_mul]; omega]
          exact ih m (by simpa using hm)

end LeanNPHardness
