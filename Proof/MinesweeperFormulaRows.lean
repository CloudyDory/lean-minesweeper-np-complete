import Proof.MinesweeperFormulaSemantics

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace MinesweeperReductionMachine
open LeanNPHardness.CNF
open MinesweeperGrid
open LeanNPHardness.MinesweeperRender
open MinesweeperStatement

/-! ## Indexing the emitted row chunks -/

theorem getElem_eq_of_getElem?_eq {α : Type} {l : List α} {i : ℕ} {a : α}
    (hi : i < l.length) (h : l[i]? = some a) : l[i]'hi = a := by
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem rep_flatten_getElem? {α : Type} (x : List α) (n k : ℕ) :
    ((List.replicate n x).flatten)[k]? =
      if k < n * x.length then x[k % x.length]? else none := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons]
      have hmul : (n + 1) * x.length = n * x.length + x.length := Nat.succ_mul n x.length
      by_cases hk : k < x.length
      · have hbig : k < (n + 1) * x.length := by omega
        rw [if_pos hbig, List.getElem?_append_left (by omega), Nat.mod_eq_of_lt hk]
      · have hbig : (k < (n + 1) * x.length) ↔ (k - x.length < n * x.length) := by
          have hm := hmul
          have hle : x.length ≤ k := Nat.le_of_not_gt hk
          omega
        rw [List.getElem?_append_right (by omega)]
        by_cases hlt : k - x.length < n * x.length
        · have hb : k < (n + 1) * x.length := hbig.mpr hlt
          rw [if_pos hb]
          rw [ih (k - x.length), if_pos hlt]
          have hmod : k % x.length = (k - x.length) % x.length := by
            have hkge : x.length ≤ k := Nat.le_of_not_gt hk
            conv_lhs => rw [← Nat.sub_add_cancel hkge]
            rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
          rw [hmod]
        · have hb : ¬ k < (n + 1) * x.length := fun h => hlt (hbig.mp h)
          rw [if_neg hb]
          rw [ih (k - x.length), if_neg hlt]

private theorem getElem?_flatMap_uniform' {α β : Type} (L : List α)
    (f : α → List β) (D : ℕ) (hf : ∀ x, (f x).length = D)
    (m i : ℕ) (hm : m < L.length) (hi : i < D) :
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

private theorem blockRowChunk_length' (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) :
    (blockRowChunk family kind rr true).length = 672 := by
  have h := blockRowChunk_length family kind rr true
  simpa [blockFineExtent] using h

private theorem blockRowChunk_getElem? (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) (c : ℕ) :
    (blockRowChunk family kind rr true)[c]? =
      if h : c < 671 then
        some (tokenOfCell (fineCell (family.block kind).grid rr.val c))
      else if c = 671 then
        some (borderGapToken rr.val)
      else none := by
  unfold blockRowChunk blockRowTokens
  rw [List.getElem?_append]
  have hlen : (List.ofFn fun c : Fin blockFineExtent =>
      tokenOfCell (fineCell (family.block kind).grid rr.val c.val)).length = 671 :=
    blockRowTokens_length family kind rr
  by_cases h : c < 671
  · have hc : c < (List.ofFn fun c : Fin blockFineExtent =>
        tokenOfCell (fineCell (family.block kind).grid rr.val c.val)).length := by
      rw [hlen]; exact h
    rw [if_pos hc, dif_pos h]
    rw [List.getElem?_ofFn]
    rw [dif_pos (by simpa [blockFineExtent] using h)]
  · have hc : ¬ c < (List.ofFn fun c : Fin blockFineExtent =>
        tokenOfCell (fineCell (family.block kind).grid rr.val c.val)).length := by
      rw [hlen]; exact h
    rw [if_neg hc, dif_neg h]
    rw [if_pos (rfl : (true = true))]
    by_cases heq : c = 671
    · subst heq
      rw [if_pos rfl, hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq]
    · rw [if_neg heq]
      have hsub : c - 671 ≠ 0 := by omega
      rw [hlen]
      simp only [List.getElem?_singleton]
      rw [if_neg hsub]

private theorem blockRowChunk_getElem (family : ScanBlockFamily) (kind : ScanKind)
    (rr : Fin blockFineExtent) (c : ℕ) (hc : c < (blockRowChunk family kind rr true).length) :
    (blockRowChunk family kind rr true)[c]'hc =
      if h : c < 671 then
        tokenOfCell (fineCell (family.block kind).grid rr.val c)
      else borderGapToken rr.val := by
  by_cases h : c < 671
  · rw [dif_pos h]
    apply getElem_eq_of_getElem?_eq hc
    rw [blockRowChunk_getElem? family kind rr c, dif_pos h]
  · rw [dif_neg h]
    apply getElem_eq_of_getElem?_eq hc
    rw [blockRowChunk_getElem? family kind rr c, dif_neg h]
    have hc7 : c = 671 := by
      have hlen := blockRowChunk_length' family kind rr
      omega
    rw [if_pos hc7]

private theorem fineRowChunks_getElem? (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) (c : ℕ) :
    (fineRowChunks family ks rr)[c]? =
      if h : c < 672 * ks.length then
        (blockRowChunk family (ks[c / 672]'(by omega)) rr true)[c % 672]?
      else none := by
  unfold fineRowChunks
  by_cases h : c < 672 * ks.length
  · rw [dif_pos h]
    have hdiv : c / 672 < ks.length := by
      have hpos : 0 < 672 := by decide
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using h)
    have hmod : c % 672 < 672 := Nat.mod_lt _ (by decide)
    have hdecomp : c / 672 * 672 + c % 672 = c := by
      have := Nat.div_add_mod c 672
      omega
    have hget := getElem?_flatMap_uniform' ks
      (fun k => blockRowChunk family k rr true) 672
      (fun k => blockRowChunk_length' family k rr)
      (c / 672) (c % 672) hdiv hmod
    rw [hdecomp] at hget
    rw [hget]
  · rw [dif_neg h]
    rw [List.getElem?_eq_none]
    change (fineRowChunks family ks rr).length ≤ c
    rw [fineRowChunks_length]
    exact Nat.le_of_not_gt h

private theorem fineRowTokens_getElem? (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) (c : ℕ) :
    (fineRowTokens family ks rr)[c]? =
      if h : c < 672 * ks.length - 1 then
        (blockRowChunk family (ks[c / 672]'(by omega)) rr true)[c % 672]?
      else none := by
  unfold fineRowTokens
  rw [List.getElem?_dropLast]
  rw [fineRowChunks_length]
  by_cases h : c < 672 * ks.length - 1
  · rw [if_pos h, dif_pos h]
    have h' : c < 672 * ks.length := by omega
    rw [fineRowChunks_getElem? family ks rr c, dif_pos h']
  · rw [if_neg h, dif_neg h]

private theorem fineRowTokens_getElem_interior (family : ScanBlockFamily) (ks : List ScanKind)
    (rr : Fin blockFineExtent) (bc cc : ℕ) (hbc : bc < ks.length) (hcc : cc < 671)
    (hc : 672 * bc + cc < (fineRowTokens family ks rr).length) :
    (fineRowTokens family ks rr)[672 * bc + cc]'hc =
      tokenOfCell (fineCell (family.block (ks[bc]'hbc)).grid rr.val cc) := by
  have hcc672 : cc < 672 := by omega
  have hdiv : (672 * bc + cc) / 672 = bc := by
    rw [show 672 * bc + cc = cc + 672 * bc by ring]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 672)]
    rw [Nat.div_eq_of_lt hcc672]; simp
  have hmod : (672 * bc + cc) % 672 = cc := by
    rw [show 672 * bc + cc = cc + 672 * bc by ring]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hcc672
  have hlt : 672 * bc + cc < 672 * ks.length - 1 := by
    rw [fineRowTokens_length] at hc; exact hc
  have hget :
      (fineRowTokens family ks rr)[672 * bc + cc]'hc =
        (blockRowChunk family (ks[bc]'hbc) rr true)[cc]'(
          by rw [blockRowChunk_length']; exact hcc672) := by
    apply getElem_eq_of_getElem?_eq hc
    rw [fineRowTokens_getElem?, dif_pos hlt]
    simp only [hdiv, hmod]
    exact List.getElem?_eq_getElem
      (by rw [blockRowChunk_length']; exact hcc672)
  rw [hget, blockRowChunk_getElem family (ks[bc]'hbc) rr cc _]
  rw [dif_pos hcc]

/-! ## Row equality against the flattened grid -/

/-- The emitted `fineRowTokens` for one macro row equals the row of
`tokenOfCell ∘ fineCell` read off the flattened grid. -/
theorem fineRowTokens_eq_ofFn (family : ScanBlockFamily) {rows cols : ℕ}
    (kindAt : Fin rows → Fin cols → ScanKind) (br : Fin rows) (rr : Fin blockFineExtent) :
    fineRowTokens family (List.ofFn fun bc : Fin cols => kindAt br bc) rr =
      List.ofFn fun c : Fin (672 * cols - 1) =>
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + rr.val) c.val) := by
  have hrr : rr.val < 671 := by simpa [blockFineExtent] using rr.isLt
  have hlenRows : (List.ofFn fun bc : Fin cols => kindAt br bc).length = cols := by
    simp
  apply List.ext_getElem
  · rw [fineRowTokens_length, hlenRows]
    simp
  · intro c hc₁ hc₂
    have hlt : c < 672 * cols - 1 := by
      rw [fineRowTokens_length, hlenRows] at hc₁; exact hc₁
    have hdec : c / 672 < cols := by
      have hpos : 0 < 672 := by decide
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hcc : c % 672 < 672 := Nat.mod_lt _ (by decide)
    have hR : (List.ofFn fun c : Fin (672 * cols - 1) =>
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + rr.val) c.val))[c]'hc₂ =
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + rr.val) c) := by
      rw [List.getElem_ofFn]
    rw [hR]
    have hlt' : c < 672 * (List.ofFn fun bc : Fin cols => kindAt br bc).length - 1 := by
      simpa [hlenRows] using hlt
    apply getElem_eq_of_getElem?_eq hc₁
    rw [fineRowTokens_getElem?, dif_pos hlt']
    have hsplit : c = 672 * (c / 672) + c % 672 := by
      have := Nat.div_add_mod c 672; omega
    simp only [List.getElem_ofFn]
    rw [blockRowChunk_getElem?]
    by_cases hcc7 : c % 672 < 671
    · rw [dif_pos hcc7]
      simp only [ite_true, Option.some.injEq]
      calc tokenOfCell (fineCell (family.block (kindAt br ⟨c / 672, hdec⟩)).grid
              rr.val (c % 672))
          = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + rr.val)
              (672 * (c / 672) + c % 672)) := by
            rw [fineCell_flatten_window_eq family kindAt br ⟨c / 672, hdec⟩ rr.val
              (c % 672) (by simpa [blockFineExtent] using rr.isLt) hcc7]
        _ = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + rr.val) c) := by
            conv_rhs => rw [hsplit]
    · have hccEq : c % 672 = 671 := by omega
      rw [dif_neg hcc7, hccEq]
      simp only [ite_true, Option.some.injEq]
      calc (borderGapToken rr.val : MinesweeperStatement.Token)
          = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + rr.val)
              (672 * (c / 672) + 671)) :=
            (fineCell_flatten_vgap_eq family kindAt br ⟨c / 672, hdec⟩ rr.val
              (by simpa [blockFineExtent] using rr.isLt) (by omega : c / 672 + 1 < cols)).symm
        _ = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + rr.val) c) := by
            conv_rhs => rw [hsplit, hccEq]

/-- The emitted `gapRowTokens` for a horizontal macro-gap row equals the row of
`tokenOfCell ∘ fineCell` read off the flattened grid. -/
theorem gapRowTokens_eq_ofFn (family : ScanBlockFamily) {rows cols : ℕ}
    (kindAt : Fin rows → Fin cols → ScanKind) (br : Fin rows) (hbr : br.val + 1 < rows) :
    gapRowTokens cols =
      List.ofFn fun c : Fin (672 * cols - 1) =>
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + 671) c.val) := by
  apply List.ext_getElem
  · rw [gapRowTokens_length]
    simp
  · intro c hc₁ hc₂
    have hlt : c < 672 * cols - 1 := by
      rw [gapRowTokens_length] at hc₁; exact hc₁
    have hcc : c % 672 < 672 := Nat.mod_lt _ (by decide)
    have hsplit : c = 672 * (c / 672) + c % 672 := by
      have := Nat.div_add_mod c 672; omega
    have hbc : c / 672 < cols := by
      have hpos : 0 < 672 := by decide
      have h1 : c < 672 * cols := by omega
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using h1)
    have hR : (List.ofFn fun c : Fin (672 * cols - 1) =>
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + 671) c.val))[c]'hc₂ =
        tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + 671) c) := by
      rw [List.getElem_ofFn]
    rw [hR]
    unfold gapRowTokens
    rw [List.getElem_dropLast]
    have hlenGap : (gapRowChunk true).length = 672 := by
      rw [gapRowChunk_length]; rfl
    have hchunk : (gapRowChunk true)[c % 672]? = some (borderGapToken (c % 672)) := by
      unfold gapRowChunk
      rw [if_pos rfl, List.getElem?_ofFn, dif_pos (by simpa [gapRowChunk_length] using hcc)]
    have hq : ((List.replicate cols (gapRowChunk true)).flatten)[c]? =
        some (borderGapToken (c % 672)) := by
      rw [rep_flatten_getElem?, hlenGap]
      rw [if_pos (by omega : c < cols * 672)]
      exact hchunk
    have hflat : (List.replicate cols (gapRowChunk true)).flatten[c]'(
        by rw [repeat_gapRowChunk_flatten_length]; omega) =
        borderGapToken (c % 672) := by
      apply getElem_eq_of_getElem?_eq _ hq
    refine Eq.trans hflat ?_
    by_cases hcc7 : c % 672 < 671
    · calc borderGapToken (c % 672)
          = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + 671)
              (672 * (c / 672) + c % 672)) :=
            (fineCell_flatten_hgap_eq family kindAt br ⟨c / 672, hbc⟩ (c % 672)
              hcc7 (by omega)).symm
        _ = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + 671) c) := by
            conv_rhs => rw [hsplit]
    · have hccEq : c % 672 = 671 := by omega
      have hbcSucc : c / 672 + 1 < cols := by
        have h1 : c < 672 * cols - 1 := hlt
        rw [hsplit, hccEq] at h1
        have hpos : 0 < 672 := by decide
        omega
      have hcell := fineCell_points_eq (family.flatten kindAt)
        (84 * br.val + 83) (84 * (c / 672) + 83)
      have hrowEq : 672 * br.val + 671 = 8 * (84 * br.val + 83) + 7 := by ring
      have hcolEq : 672 * (c / 672) + 671 = 8 * (84 * (c / 672) + 83) + 7 := by ring
      have htg : tokenOfCell (fineCell (family.flatten kindAt)
          (672 * br.val + 671) (672 * (c / 672) + 671)) = borderGapToken 671 := by
        rw [hrowEq, hcolEq, hcell]
        congr 1
      calc borderGapToken (c % 672)
          = borderGapToken 671 := by rw [hccEq]
        _ = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + 671)
              (672 * (c / 672) + 671)) := htg.symm
        _ = tokenOfCell (fineCell (family.flatten kindAt) (672 * br.val + 671) c) := by
            conv_rhs => rw [hsplit, hccEq]

/-! ## Lengths -/

private theorem sum_map_length_ofFn {α : Type} (n w : ℕ) (f : Fin n → List α)
    (hf : ∀ r : Fin n, (f r).length = w) :
    ((List.ofFn f).map List.length).sum = n * w := by
  have hmap : (List.ofFn f).map List.length = List.replicate n w := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
      exact hf ⟨i, by simpa using h1⟩
  rw [hmap, List.sum_replicate, nsmul_eq_mul]
  simp

private theorem flatten_eq_flatMap_id {α : Type} (L : List (List α)) :
    L.flatten = L.flatMap id := by
  rw [List.flatMap_def, List.map_id]

theorem flatten_getElem?_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (k : ℕ) :
    L.flatten[k]? =
      if h : k < L.length * w then (L.getD (k / w) [])[k % w]? else none := by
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
        rw [dif_pos hk', List.flatten_cons, List.getElem?_append_left (by omega)]
        have hdiv : k / w = 0 := Nat.div_eq_of_lt hk
        have hmod : k % w = k := Nat.mod_eq_of_lt hk
        simp only [hdiv, hmod, List.getD_cons_zero, List.getElem?_cons_zero, Option.some.injEq]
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
          rw [dif_pos hkbig, List.flatten_cons, List.getElem?_append_right (by omega)]
          have hsub : k - head.length = k - w := by rw [hhead]
          rw [hsub]
          have hgetD : (head :: tail).getD (k / w) [] = tail.getD ((k - w) / w) [] := by
            rw [hdiv]
            simp
          rw [hgetD, hmod]
          have ih' := ih htail (k - w)
          rw [dif_pos hkl] at ih'
          rw [ih']
        · have hkbig : ¬ k < (head :: tail).length * w := by
            intro hh; exact hkl (hbig.mp hh)
          rw [dif_neg hkbig]
          rw [List.flatten_cons]
          rw [List.getElem?_append_right (by omega)]
          have hsub : k - head.length = k - w := by rw [hhead]
          rw [hsub]
          have ih' := ih htail (k - w)
          rw [dif_neg hkl] at ih'
          rw [ih']

theorem macroFineRows_length (family : ScanBlockFamily) (ks : List ScanKind) :
    (macroFineRows family ks).length = 671 * (672 * ks.length - 1) := by
  unfold macroFineRows
  rw [List.length_flatten,
    sum_map_length_ofFn blockFineExtent (672 * ks.length - 1)
      (fun r : Fin blockFineExtent => fineRowTokens family ks r)
      (fun r => fineRowTokens_length family ks r)]
  simp [blockFineExtent]

theorem macroFineRows_getElem (family : ScanBlockFamily) (ks : List ScanKind)
    (r c : ℕ) (hr : r < blockFineExtent)
    (hc : c < (fineRowTokens family ks ⟨r, hr⟩).length) :
    (macroFineRows family ks)[r * (672 * ks.length - 1) + c]'(
      by
        rw [macroFineRows_length]
        have hbf : blockFineExtent = 671 := rfl
        have h := fineRowTokens_length family ks ⟨r, hr⟩
        have hr' : r + 1 ≤ blockFineExtent := by omega
        have h1 : r * (672 * ks.length - 1) + c <
            r * (672 * ks.length - 1) + (672 * ks.length - 1) := by omega
        have h2 : r * (672 * ks.length - 1) + (672 * ks.length - 1) =
            (r + 1) * (672 * ks.length - 1) := by ring
        have h3 : (r + 1) * (672 * ks.length - 1) ≤
            blockFineExtent * (672 * ks.length - 1) :=
          Nat.mul_le_mul_right _ hr'
        calc r * (672 * ks.length - 1) + c
            < (r + 1) * (672 * ks.length - 1) := by omega
          _ ≤ blockFineExtent * (672 * ks.length - 1) := h3
          _ = 671 * (672 * ks.length - 1) := by rw [hbf]) =
      (fineRowTokens family ks ⟨r, hr⟩)[c]'hc := by
  have hmul : (672 * ks.length - 1) = (fineRowTokens family ks ⟨r, hr⟩).length := by
    rw [fineRowTokens_length]
  have hlen : (macroFineRows family ks)[r * (672 * ks.length - 1) + c]? =
      (fineRowTokens family ks ⟨r, hr⟩)[c]? := by
    unfold macroFineRows
    have hw : ∀ r' : Fin blockFineExtent,
        (fineRowTokens family ks r').length = 672 * ks.length - 1 :=
      fun r' => fineRowTokens_length family ks r'
    have hlt : r * (672 * ks.length - 1) + c <
        (List.ofFn fun r' : Fin blockFineExtent =>
          fineRowTokens family ks r').length * (672 * ks.length - 1) := by
      rw [List.length_ofFn]
      have hr' : r + 1 ≤ blockFineExtent := by omega
      have h1 : r * (672 * ks.length - 1) + c <
          r * (672 * ks.length - 1) + (672 * ks.length - 1) := by omega
      have h2 : r * (672 * ks.length - 1) + (672 * ks.length - 1) =
          (r + 1) * (672 * ks.length - 1) := by ring
      have h3 : (r + 1) * (672 * ks.length - 1) ≤
          blockFineExtent * (672 * ks.length - 1) :=
        Nat.mul_le_mul_right _ hr'
      omega
    have hcin : c < 672 * ks.length - 1 := by
      rw [← hw ⟨r, hr⟩]; exact hc
    rw [flatten_getElem?_uniform _ (672 * ks.length - 1) (fun l hl => by
      rw [List.mem_ofFn] at hl
      obtain ⟨r', rfl⟩ := hl
      exact fineRowTokens_length family ks r')]
    rw [dif_pos hlt]
    have hdiv : (r * (672 * ks.length - 1) + c) / (672 * ks.length - 1) = r := by
      have hpos : 0 < 672 * ks.length - 1 := by
        have h1 : 1 ≤ 672 * ks.length - 1 := by
          have hk := ks.length
          omega
        omega
      rw [show r * (672 * ks.length - 1) + c =
          c + (672 * ks.length - 1) * r by ring]
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hcin]
      simp
    have hmod : (r * (672 * ks.length - 1) + c) % (672 * ks.length - 1) = c := by
      rw [show r * (672 * ks.length - 1) + c =
          c + (672 * ks.length - 1) * r by ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcin]
    rw [hdiv, hmod]
    have hgetD : (List.ofFn fun r' : Fin blockFineExtent =>
        fineRowTokens family ks r').getD r [] = fineRowTokens family ks ⟨r, hr⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by simpa [blockFineExtent] using hr)]
      rfl
    rw [hgetD]
  exact getElem_eq_of_getElem?_eq _ (by
    rw [hlen, List.getElem?_eq_getElem hc])

/-! ## Panel and board level list identities -/

private theorem emittedList_length_generic {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) :
    L.flatten.length = L.length * w := by
  rw [List.length_flatten]
  have hmap : L.map List.length = List.replicate L.length w := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_replicate]
      have hi : i < L.length := by
        have := List.length_map (f := List.length) (as := L)
        simpa using h1
      exact hw L[i] (List.getElem_mem hi)
  rw [hmap, List.sum_replicate, nsmul_eq_mul]
  simp

theorem allNoneScanKinds_length (formula : Formula ℕ) :
    (allNoneScanKinds formula).length = scanMacroCols formula := by
  unfold allNoneScanKinds scanMacroCols
  simp
  ring

theorem formulaScanKinds_odd_row_all (formula : Formula ℕ) (i : Fin formula.length) :
    List.ofFn (fun bc : Fin (scanMacroCols formula) =>
        formulaScanKinds formula ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ bc) =
      allNoneScanKinds formula := by
  have hlen : (List.ofFn (fun bc : Fin (scanMacroCols formula) =>
      formulaScanKinds formula ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ bc)).length =
      (allNoneScanKinds formula).length := by
    simp [allNoneScanKinds]
  apply List.ext_getElem
  · exact hlen
  · intro k hk₁ hk₂
    have hk : k < scanMacroCols formula := by
      rw [allNoneScanKinds_length] at hk₂; exact hk₂
    have hleft : (List.ofFn (fun bc : Fin (scanMacroCols formula) =>
        formulaScanKinds formula ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ bc))[k]'hk₁ =
        formulaScanKinds formula ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ ⟨k, hk⟩ := by
      rw [List.getElem_ofFn]
    rw [hleft]
    have hright : (allNoneScanKinds formula)[k]'hk₂ = ScanKind.none := by
      unfold allNoneScanKinds
      rw [List.getElem_ofFn]
    rw [hright]
    have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
    exact get_formulaScanKinds_odd_row formula _ hodd ⟨k, hk⟩

theorem macroFineRows_getElem? (family : ScanBlockFamily) (ks : List ScanKind)
    (r c : ℕ) (hr : r < 671) (hc : c < 672 * ks.length - 1) :
    (macroFineRows family ks)[r * (672 * ks.length - 1) + c]? =
      (fineRowTokens family ks ⟨r, by simpa [blockFineExtent] using hr⟩)[c]? := by
  unfold macroFineRows
  have hw : ∀ l ∈ (List.ofFn fun r' : Fin blockFineExtent => fineRowTokens family ks r'),
      l.length = 672 * ks.length - 1 := by
    intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨r', rfl⟩ := hl
    exact fineRowTokens_length family ks r'
  rw [flatten_getElem?_uniform _ (672 * ks.length - 1) hw]
  have hlen : (List.ofFn fun r' : Fin blockFineExtent => fineRowTokens family ks r').length =
      blockFineExtent := List.length_ofFn
  by_cases hW : 1 ≤ 672 * ks.length - 1
  · have hk : r * (672 * ks.length - 1) + c <
        (List.ofFn fun r' : Fin blockFineExtent => fineRowTokens family ks r').length *
          (672 * ks.length - 1) := by
      rw [hlen]
      have hr' : r + 1 ≤ blockFineExtent := by
        have h : r < blockFineExtent := by simpa [blockFineExtent] using hr
        omega
      have h1 : r * (672 * ks.length - 1) + c <
          r * (672 * ks.length - 1) + (672 * ks.length - 1) := by omega
      have h2 : r * (672 * ks.length - 1) + (672 * ks.length - 1) =
          (r + 1) * (672 * ks.length - 1) := by ring
      have h3 : (r + 1) * (672 * ks.length - 1) ≤
          blockFineExtent * (672 * ks.length - 1) :=
        Nat.mul_le_mul_right _ hr'
      omega
    rw [dif_pos hk]
    have hdiv : (r * (672 * ks.length - 1) + c) / (672 * ks.length - 1) = r := by
      rw [show r * (672 * ks.length - 1) + c =
          c + (672 * ks.length - 1) * r by ring]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc]
      simp
    have hmod : (r * (672 * ks.length - 1) + c) % (672 * ks.length - 1) = c := by
      rw [show r * (672 * ks.length - 1) + c =
          c + (672 * ks.length - 1) * r by ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [hdiv, hmod]
    have hgetD : (List.ofFn fun r' : Fin blockFineExtent =>
        fineRowTokens family ks r').getD r [] =
        fineRowTokens family ks ⟨r, by simpa [blockFineExtent] using hr⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dif_pos (by simpa [blockFineExtent] using hr)]
      rfl
    rw [hgetD]
  · have hzero : 672 * ks.length - 1 = 0 := by omega
    rw [dif_neg (by rw [hlen]; omega)]
    have hnone : (fineRowTokens family ks ⟨r, by simpa [blockFineExtent] using hr⟩)[c]? = none := by
      rw [List.getElem?_eq_none]
      rw [fineRowTokens_length, hzero]
      omega
    rw [hnone]

theorem gapRowTokens_getElem?_at (W c : ℕ) (hc : c < 672 * W - 1) :
    (gapRowTokens W)[c]? = some (borderGapToken (c % 672)) := by
  unfold gapRowTokens
  rw [List.getElem?_dropLast, repeat_gapRowChunk_flatten_length]
  rw [if_pos hc]
  have hlen : (gapRowChunk true).length = 672 := by
    rw [gapRowChunk_length]; rfl
  have hchunk : (gapRowChunk true)[c % 672]? = some (borderGapToken (c % 672)) := by
    unfold gapRowChunk
    rw [if_pos rfl, List.getElem?_ofFn]
    have hcc : c % 672 < 672 := Nat.mod_lt _ (by decide)
    rw [dif_pos (by simpa [gapRowChunk_length] using hcc)]
  have hcW : c < 672 * W := by omega
  have hrep : ((List.replicate W (gapRowChunk true)).flatten)[c]? =
      (gapRowChunk true)[c % (gapRowChunk true).length]? := by
    rw [rep_flatten_getElem?, hlen]
    rw [if_pos (by omega)]
  rw [hrep, hlen, hchunk]

theorem emittedClausePrefix_length (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (emittedClausePrefix family formula i).length =
      1343 * (672 * scanMacroCols formula - 1) := by
  unfold emittedClausePrefix
  rw [List.length_append, List.length_append, macroFineRows_length, macroFineRows_length,
    gapRowTokens_length, allNoneScanKinds_length, clauseScanKinds_length]
  have hpos : 0 < 672 * scanMacroCols formula - 1 := by
    unfold scanMacroCols; omega
  omega

/-! ## Row-level presentation of clause panels -/

/-- The `671` fine rows of one macro row. -/
def macroRowsOf (family : ScanBlockFamily) (ks : List ScanKind) : List (List Token) :=
  List.ofFn fun r : Fin blockFineExtent => fineRowTokens family ks r

theorem macroRowsOf_length (family : ScanBlockFamily) (ks : List ScanKind) :
    (macroRowsOf family ks).length = 671 := by
  rw [macroRowsOf, List.length_ofFn]; rfl

theorem macroRowsOf_flatten (family : ScanBlockFamily) (ks : List ScanKind) :
    (macroRowsOf family ks).flatten = macroFineRows family ks := rfl

/-- One full clause panel, including its optional trailing gap row. -/
def clausePanelRows (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : List (List Token) :=
  macroRowsOf family (clauseScanKinds formula i) ++
    [gapRowTokens (scanMacroCols formula)] ++
      macroRowsOf family (allNoneScanKinds formula) ++
        (if i.val + 1 < formula.length then [gapRowTokens (scanMacroCols formula)] else [])

theorem clausePanelRows_length (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (clausePanelRows family formula i).length =
      if i.val + 1 < formula.length then 1344 else 1343 := by
  unfold clausePanelRows
  rw [List.length_append, List.length_append, List.length_append,
    macroRowsOf_length, macroRowsOf_length]
  by_cases h : i.val + 1 < formula.length <;> simp [h]

theorem clausePanelRows_flatten (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (clausePanelRows family formula i).flatten = emittedClausePanel family formula i := by
  unfold clausePanelRows emittedClausePanel emittedClausePrefix
  rw [List.flatten_append, List.flatten_append, List.flatten_append,
    macroRowsOf_flatten, macroRowsOf_flatten, List.flatten_singleton]
  by_cases h : i.val + 1 < formula.length <;> simp [h, List.append_assoc]

/-- All emitted rows, indexed by clause then by reduced row. -/
def boardRowList (family : ScanBlockFamily) (formula : Formula ℕ) : List (List Token) :=
  (List.ofFn fun i : Fin formula.length => clausePanelRows family formula i).flatten

private theorem sum_ite_last (n : ℕ) :
    (List.ofFn fun i : Fin n => if i.val + 1 < n then (1344 : ℕ) else 1343).sum =
      1344 * n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append, List.sum_append, List.sum_singleton]
      have hcast : (List.ofFn fun i : Fin n =>
          (fun i : Fin (n + 1) => if i.val + 1 < n + 1 then (1344 : ℕ) else 1343)
            i.castSucc) = List.replicate n 1344 := by
        apply List.ext_getElem
        · simp
        · intro j h1 h2
          rw [List.getElem_ofFn, List.getElem_replicate]
          have hj : j < n := by simpa using h1
          simp
          omega
      rw [hcast, List.sum_replicate]
      have hns : n • (1344 : ℕ) = n * 1344 := nsmul_eq_mul n 1344
      rw [hns]
      have hlastun : ¬((Fin.last n).val + 1 < n + 1) := by
        simp [Fin.last]
      rw [if_neg hlastun]
      have hsucc : 1344 * (n + 1) = 1344 * n + 1344 := by ring
      rw [hsucc]
      have hmul : 1344 * n = n * 1344 := Nat.mul_comm 1344 n
      rw [hmul]
      omega

theorem boardRowList_length (family : ScanBlockFamily) (formula : Formula ℕ) :
    (boardRowList family formula).length = 1344 * formula.length - 1 := by
  unfold boardRowList
  rw [List.length_flatten]
  have hmap : ((List.ofFn fun i : Fin formula.length =>
      clausePanelRows family formula i).map List.length) =
      (List.ofFn fun i : Fin formula.length =>
        if i.val + 1 < formula.length then 1344 else 1343) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact clausePanelRows_length family formula i
  rw [hmap, sum_ite_last]

theorem boardRowList_flatten (family : ScanBlockFamily) (formula : Formula ℕ) :
    (boardRowList family formula).flatten = emittedFormulaChunks family formula := by
  have hEq : List.ofFn (fun i : Fin formula.length => emittedClausePanel family formula i) =
      List.map List.flatten
        (List.ofFn fun i : Fin formula.length => clausePanelRows family formula i) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact (clausePanelRows_flatten family formula i).symm
  unfold boardRowList emittedFormulaChunks
  rw [hEq, List.flatten_flatten]

theorem boardRowList_uniform (family : ScanBlockFamily) (formula : Formula ℕ) :
    ∀ l ∈ boardRowList family formula, l.length = 672 * scanMacroCols formula - 1 := by
  intro l hl
  rw [boardRowList, List.mem_flatten] at hl
  obtain ⟨panel, hpanel, hlpanel⟩ := hl
  rw [List.mem_ofFn] at hpanel
  obtain ⟨i, rfl⟩ := hpanel
  unfold clausePanelRows at hlpanel
  by_cases hmore : i.val + 1 < formula.length
  · rw [if_pos hmore] at hlpanel
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, List.mem_singleton,
      not_false_eq_true, true_and] at hlpanel
    rcases hlpanel with ((h | h) | h) | h
    · rw [macroRowsOf, List.mem_ofFn] at h
      obtain ⟨r, rfl⟩ := h
      rw [fineRowTokens_length, clauseScanKinds_length]
    · have hl : l = gapRowTokens (scanMacroCols formula) := h.resolve_right (by simp)
      subst hl; exact gapRowTokens_length _
    · rw [macroRowsOf, List.mem_ofFn] at h
      obtain ⟨r, rfl⟩ := h
      rw [fineRowTokens_length, allNoneScanKinds_length]
    · have hl : l = gapRowTokens (scanMacroCols formula) := h.resolve_right (by simp)
      subst hl; exact gapRowTokens_length _
  · rw [if_neg hmore] at hlpanel
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, List.mem_singleton] at hlpanel
    rcases hlpanel with ((h | h) | h) | h
    · rw [macroRowsOf, List.mem_ofFn] at h
      obtain ⟨r, rfl⟩ := h
      rw [fineRowTokens_length, clauseScanKinds_length]
    · have hl : l = gapRowTokens (scanMacroCols formula) := h.resolve_right (by simp)
      subst hl; exact gapRowTokens_length _
    · rw [macroRowsOf, List.mem_ofFn] at h
      obtain ⟨r, rfl⟩ := h
      rw [fineRowTokens_length, allNoneScanKinds_length]
    · cases h

/-! ## Flattening the reduced row list into `fineCell` -/

end MinesweeperReductionMachine
