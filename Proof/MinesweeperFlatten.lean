import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD
import Proof.LeanNPHardness.ListIndexing

/-!
# Shared uniform-width list-flattening lemmas

Several proof layers build a rectangular token rectangle as a list of equally
long rows and then index into its flattened form.  The same uniform-width
flattening facts were previously re-proved privately in three modules; this
module states them once under a single public API.
-/

namespace MinesweeperReductionMachine

/-- Length of a flattening of a list of equally long lists. -/
theorem flatten_length_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) :
    L.flatten.length = L.length * w := by
  rw [List.length_flatten]
  have hmap : L.map List.length = List.replicate L.length w := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_replicate]
      have hi : i < L.length := by simpa using h1
      exact hw L[i] (List.getElem_mem hi)
  rw [hmap, List.sum_replicate, nsmul_eq_mul]
  norm_num

/-- Flattening a list of equally long lists equals taking `flatMap id`. -/
theorem flatten_eq_flatMap_id {α : Type} (L : List (List α)) :
    L.flatten = L.flatMap id := by
  rw [List.flatMap_def, List.map_id]

/-- Random-access equation for the flattening of a list of equally long lists,
in `Option` form. -/
theorem flatten_getElem?_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (k : ℕ) :
    L.flatten[k]? =
      if _h : k < L.length * w then (L.getD (k / w) [])[k % w]? else none := by
  by_cases hw0 : w = 0
  · subst hw0
    have hnil : L.flatten = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      have hlen := hw l hl
      simp at hlen
      subst hlen
      cases hxl
    simp [hnil]
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
  induction L generalizing k with
  | nil => simp
  | cons head tail ih =>
      have hhead : head.length = w := hw head (by simp)
      have htail : ∀ l ∈ tail, l.length = w := fun l hl => hw l (by simp [hl])
      by_cases hk : k < w
      · have hk' : k < (head :: tail).length * w := by
          simp only [List.length_cons]; nlinarith
        rw [dite_eq_left hk', List.flatten_cons, List.getElem?_append_left (by omega)]
        have hdiv : k / w = 0 := Nat.div_eq_of_lt hk
        have hmod : k % w = k := Nat.mod_eq_of_lt hk
        simp only [hdiv, hmod, List.getD_cons_zero]
      · have hkge : w ≤ k := Nat.le_of_not_gt hk
        have hdivpos : 0 < k / w := Nat.div_pos hkge hwpos
        have hdiv : k / w = (k - w) / w + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hkge]
          rw [show k - w + w = (k - w) + w * 1 by ring]
          exact Nat.add_mul_div_left (k - w) 1 hwpos
        have hmod : k % w = (k - w) % w := by
          conv_lhs => rw [← Nat.sub_add_cancel hkge]
          rw [show k - w + w = (k - w) + w * 1 by ring]
          exact Nat.add_mul_mod_self_left (k - w) w 1
        have hbig : (k < (head :: tail).length * w) ↔ (k - w < tail.length * w) := by
          simp only [List.length_cons, Nat.add_mul, one_mul]
          omega
        by_cases hkl : k - w < tail.length * w
        · have hkbig : k < (head :: tail).length * w := hbig.mpr hkl
          rw [dite_eq_left hkbig, List.flatten_cons, List.getElem?_append_right (by omega)]
          have hsub : k - head.length = k - w := by rw [hhead]
          rw [hsub]
          have hgetD : (head :: tail).getD (k / w) [] = tail.getD ((k - w) / w) [] := by
            rw [hdiv]
            simp
          rw [hgetD, hmod]
          have hi := ih htail (k - w)
          rw [dite_eq_left hkl] at hi
          exact hi
        · have hkbig : ¬ k < (head :: tail).length * w := by
            intro h; exact hkl (hbig.mp h)
          rw [dite_eq_right hkbig]
          rw [List.flatten_cons, List.getElem?_append_right (by omega)]
          have hsub : k - head.length = k - w := by rw [hhead]
          rw [hsub]
          have hnone : tail.flatten[(k - w)]? = none := by
            have hi := ih htail (k - w)
            rw [hi, dite_eq_right hkl]
          exact hnone

/-- Random-access equation for the flattening of a list of equally long lists,
in `getElem` form. -/
theorem flatten_getElem_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (hpos : 0 < w)
    (k : ℕ) (hk : k < L.flatten.length) :
    let hdiv : k / w < L.length := by
      rw [flatten_length_uniform L w hw] at hk
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using hk)
    let hmod : k % w < (L[k / w]'hdiv).length := by
      rw [hw L[k / w] (List.getElem_mem hdiv)]
      exact Nat.mod_lt _ hpos
    L.flatten[k]'hk = (L[k / w]'hdiv)[k % w]'hmod := by
  intro hdiv hmod
  have hlen : L.flatten.length = L.length * w := flatten_length_uniform L w hw
  have hklt : k < L.length * w := by rw [hlen] at hk; exact hk
  have hq := flatten_getElem?_uniform L w hw k
  have hget : L.flatten[k]? = some (L.flatten[k]'hk) := List.getElem?_eq_getElem hk
  have hgetD : L.getD (k / w) [] = L[k / w]'hdiv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv]; rfl
  have hval : (L.getD (k / w) [])[k % w]? = some ((L[k / w]'hdiv)[k % w]'hmod) := by
    rw [hgetD, List.getElem?_eq_getElem hmod]
  have hstep : L.flatten[k]? = (L.getD (k / w) [])[k % w]? := by
    rw [hq, dite_eq_left hklt]
  rw [hget, hval] at hstep
  exact Option.some.inj hstep

/-- Random-access equation for the flattening of a list of equally long lists,
in `getD` form. -/
theorem getD_flatten_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (k : ℕ) (d : α) :
    L.flatten.getD k d =
      if _h : k < L.length * w then (L.getD (k / w) []).getD (k % w) d else d := by
  by_cases hw0 : w = 0
  · subst hw0
    have hflen : L.flatten = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      have := hw l hl
      simp at this
      subst this
      cases hxl
    simp [hflen]
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
  induction L generalizing k with
  | nil => simp
  | cons head tail ih =>
      have hh : head.length = w := hw head (by simp)
      have htail : ∀ l ∈ tail, l.length = w := fun l hl => hw l (by simp [hl])
      by_cases hk : k < w
      · have hkh : k < head.length := by omega
        have hdiv : k / w = 0 := Nat.div_eq_of_lt hk
        have hmod : k % w = k := Nat.mod_eq_of_lt hk
        have hbig : k < (head :: tail).length * w := by
          simp only [List.length_cons]; nlinarith
        rw [List.flatten_cons, List.getD_append _ _ d k hkh, dite_eq_left hbig, hdiv, hmod]
        simp only [List.getD_cons_zero]
      · have hkge : w ≤ k := Nat.le_of_not_gt hk
        let k' := k - w
        have hk' : k = k' + w := (Nat.sub_add_cancel hkge).symm
        have hdiv : k / w = k' / w + 1 := by
          rw [hk']
          have hw' : k' + w = k' + w * 1 := by ring
          rw [hw']
          exact Nat.add_mul_div_left k' 1 hwpos
        have hmod : k % w = k' % w := by
          rw [hk']
          have hw' : k' + w = k' + w * 1 := by ring
          rw [hw']
          exact Nat.add_mul_mod_self_left k' w 1
        have hbig : (k < (head :: tail).length * w) ↔ (k' < tail.length * w) := by
          simp only [List.length_cons, Nat.add_mul, one_mul]
          omega
        by_cases hkl : k' < tail.length * w
        · have hkbig : k < (head :: tail).length * w := hbig.mpr hkl
          have hstep : k = head.length + k' := by omega
          rw [List.flatten_cons, dite_eq_left hkbig, hstep]
          rw [List.getD_append_right _ _ d _ (by omega)]
          have hsub : head.length + k' - head.length = k' := by omega
          rw [hsub]
          have hi := ih htail k'
          rw [dite_eq_left hkl] at hi
          have hdiv' : (head.length + k') / w = k' / w + 1 := by
            rw [← hstep]; exact hdiv
          have hmod' : (head.length + k') % w = k' % w := by
            rw [← hstep]; exact hmod
          rw [hdiv', hmod', List.getD_cons_succ, hi]
        · have hkbig : ¬ k < (head :: tail).length * w := by
            intro h; exact hkl (hbig.mp h)
          rw [dite_eq_right hkbig]
          have hlen_tail : tail.flatten.length = tail.length * w :=
            flatten_length_uniform tail w htail
          rw [List.flatten_cons]
          have hge : (head ++ tail.flatten).length ≤ k := by
            rw [List.length_append, hh, hlen_tail]
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          simp

end MinesweeperReductionMachine
