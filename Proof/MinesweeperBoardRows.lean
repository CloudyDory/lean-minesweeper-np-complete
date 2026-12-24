import Proof.MinesweeperFormulaRows

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace MinesweeperReductionMachine
open LeanNPHardness.CNF
open MinesweeperGrid
open LeanNPHardness.MinesweeperRender
open MinesweeperStatement

/-! ## The padded row rectangle -/

theorem flatten_length_uniform' {α : Type} (L : List (List α)) (w : ℕ)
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
  simp

theorem flatten_getElem_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (hpos : 0 < w)
    (k : ℕ) (hk : k < L.flatten.length) :
    let hdiv : k / w < L.length := by
      rw [flatten_length_uniform' L w hw] at hk
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using hk)
    let hmod : k % w < (L[k / w]'hdiv).length := by
      rw [hw L[k / w] (List.getElem_mem hdiv)]
      exact Nat.mod_lt _ hpos
    L.flatten[k]'hk = (L[k / w]'hdiv)[k % w]'hmod := by
  intro hdiv hmod
  have hlen : L.flatten.length = L.length * w := flatten_length_uniform' L w hw
  have hklt : k < L.length * w := by rw [hlen] at hk; exact hk
  have hq := flatten_getElem?_uniform L w hw k
  have hget : L.flatten[k]? = some (L.flatten[k]'hk) := List.getElem?_eq_getElem hk
  have hgetD : L.getD (k / w) [] = L[k / w]'hdiv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv]; rfl
  have hval : (L.getD (k / w) [])[k % w]? = some ((L[k / w]'hdiv)[k % w]'hmod) := by
    rw [hgetD, List.getElem?_eq_getElem hmod]
  have hstep : L.flatten[k]? = (L.getD (k / w) [])[k % w]? := by
    rw [hq, dif_pos hklt]
  rw [hget, hval] at hstep
  exact Option.some.inj hstep

/-! ## A padded panel rectangle -/

/-- Pad each clause panel with a trailing gap row so every panel has `1344`
rows; the last row is then dropped at the end. -/
def fullRowList (family : ScanBlockFamily) (formula : Formula ℕ) : List (List Token) :=
  (List.ofFn fun i : Fin formula.length =>
    macroRowsOf family (clauseScanKinds formula i) ++
      [gapRowTokens (scanMacroCols formula)] ++
        macroRowsOf family (allNoneScanKinds formula) ++
          [gapRowTokens (scanMacroCols formula)]).flatten

theorem fullPanel_length (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (macroRowsOf family (clauseScanKinds formula i) ++
      [gapRowTokens (scanMacroCols formula)] ++
        macroRowsOf family (allNoneScanKinds formula) ++
          [gapRowTokens (scanMacroCols formula)]).length = 1344 := by
  rw [List.length_append, List.length_append, List.length_append,
    macroRowsOf_length, macroRowsOf_length]
  simp

theorem fullRowList_length (family : ScanBlockFamily) (formula : Formula ℕ) :
    (fullRowList family formula).length = 1344 * formula.length := by
  unfold fullRowList
  rw [List.length_flatten]
  have hmap : (List.map List.length
      (List.ofFn fun i : Fin formula.length =>
        macroRowsOf family (clauseScanKinds formula i) ++
          [gapRowTokens (scanMacroCols formula)] ++
            macroRowsOf family (allNoneScanKinds formula) ++
              [gapRowTokens (scanMacroCols formula)])) =
      List.replicate formula.length 1344 := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      rw [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
      exact fullPanel_length family formula ⟨j, by simpa using h1⟩
  rw [hmap, List.sum_replicate, nsmul_eq_mul]
  simp [Nat.mul_comm]

/-- The full panel expression as a function of the clause index. -/
abbrev fullPanel (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : List (List Token) :=
  macroRowsOf family (clauseScanKinds formula i) ++
    [gapRowTokens (scanMacroCols formula)] ++
      macroRowsOf family (allNoneScanKinds formula) ++
        [gapRowTokens (scanMacroCols formula)]

theorem fullPanel_length' (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) : (fullPanel family formula i).length = 1344 :=
  fullPanel_length family formula i

theorem fullRowList_uniform (family : ScanBlockFamily) (formula : Formula ℕ) :
    ∀ l ∈ fullRowList family formula, l.length = 672 * scanMacroCols formula - 1 := by
  intro l hl
  unfold fullRowList at hl
  rw [List.mem_flatten] at hl
  obtain ⟨panel, hpanel, hlpanel⟩ := hl
  rw [List.mem_ofFn] at hpanel
  obtain ⟨i, rfl⟩ := hpanel
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, List.mem_singleton] at hlpanel
  rcases hlpanel with ((h | h) | h) | h
  · rw [macroRowsOf, List.mem_ofFn] at h
    obtain ⟨r, rfl⟩ := h
    rw [fineRowTokens_length, clauseScanKinds_length]
  · have hl' : l = gapRowTokens (scanMacroCols formula) := h.resolve_right (by simp)
    subst hl'; exact gapRowTokens_length _
  · rw [macroRowsOf, List.mem_ofFn] at h
    obtain ⟨r, rfl⟩ := h
    rw [fineRowTokens_length, allNoneScanKinds_length]
  · have hl' : l = gapRowTokens (scanMacroCols formula) := h.resolve_right (by simp)
    subst hl'; exact gapRowTokens_length _

theorem fullRowList_getElem? (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (r : Fin 1344) :
    (fullRowList family formula)[1344 * i.val + r.val]? =
      (fullPanel family formula i)[r.val]? := by
  unfold fullRowList
  have hpos : 0 < 1344 := by decide
  have hw : ∀ l ∈ (List.ofFn fun i : Fin formula.length => fullPanel family formula i),
      l.length = 1344 := by
    intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i', rfl⟩ := hl
    exact fullPanel_length family formula i'
  have hlt : 1344 * i.val + r.val <
      (List.ofFn fun i : Fin formula.length => fullPanel family formula i).length * 1344 := by
    rw [List.length_ofFn]
    have h1 : i.val + 1 ≤ formula.length := by omega
    have h2 : (i.val + 1) * 1344 ≤ formula.length * 1344 :=
      Nat.mul_le_mul_right 1344 h1
    have h3 : 1344 * i.val + r.val < (i.val + 1) * 1344 := by
      have : r.val < 1344 := r.isLt
      nlinarith
    omega
  rw [flatten_getElem?_uniform _ 1344 hw (1344 * i.val + r.val), dif_pos hlt]
  have hdiv : (1344 * i.val + r.val) / 1344 = i.val := by
    rw [show 1344 * i.val + r.val = r.val + 1344 * i.val by ring]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt r.isLt]
    simp
  have hmod : (1344 * i.val + r.val) % 1344 = r.val := by
    rw [show 1344 * i.val + r.val = r.val + 1344 * i.val by ring]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  rw [hdiv, hmod]
  have hgetD : (List.ofFn fun i' : Fin formula.length => fullPanel family formula i').getD i.val [] =
      fullPanel family formula i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by simpa using i.isLt)]
    rfl
  rw [hgetD]

/-! ## The row identity against `fineCell` -/

/-- One rendered board row: the `fineCell` row read off the flattened grid. -/
def rowOf (family : ScanBlockFamily) (formula : Formula ℕ) (r : ℕ) : List Token :=
  List.ofFn fun c : Fin (672 * scanMacroCols formula - 1) =>
    tokenOfCell (fineCell (family.flatten (formulaScanKinds formula)) r c.val)

theorem rowOf_length (family : ScanBlockFamily) (formula : Formula ℕ) (r : ℕ) :
    (rowOf family formula r).length = 672 * scanMacroCols formula - 1 := by
  unfold rowOf
  exact List.length_ofFn

private theorem fullPanel_len_parts (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (macroRowsOf family (clauseScanKinds formula i)).length = 671 ∧
      (macroRowsOf family (allNoneScanKinds formula)).length = 671 :=
  ⟨macroRowsOf_length family _, macroRowsOf_length family _⟩

/-- Panel row lookup, split into its four regions.  The result is a
`List Token` (a whole rendered row). -/
theorem fullPanel_row1 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (s : ℕ) (hs : s < 671) :
    (fullPanel family formula i)[s]? =
      some (fineRowTokens family (clauseScanKinds formula i)
        ⟨s, by simpa [blockFineExtent] using hs⟩) := by
  obtain ⟨hlenA, hlenC⟩ := fullPanel_len_parts family formula i
  have hchunk : fullPanel family formula i =
      macroRowsOf family (clauseScanKinds formula i) ++
        ([gapRowTokens (scanMacroCols formula)] ++
          (macroRowsOf family (allNoneScanKinds formula) ++
            [gapRowTokens (scanMacroCols formula)])) := by
    unfold fullPanel
    simp [List.append_assoc]
  rw [hchunk]
  rw [List.getElem?_append, if_pos (by rw [hlenA]; exact hs)]
  unfold macroRowsOf
  rw [List.getElem?_ofFn, dif_pos (by simpa [blockFineExtent] using hs)]

theorem fullPanel_gap1 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (fullPanel family formula i)[671]? = some (gapRowTokens (scanMacroCols formula)) := by
  obtain ⟨hlenA, hlenC⟩ := fullPanel_len_parts family formula i
  have hchunk : fullPanel family formula i =
      macroRowsOf family (clauseScanKinds formula i) ++
        ([gapRowTokens (scanMacroCols formula)] ++
          (macroRowsOf family (allNoneScanKinds formula) ++
            [gapRowTokens (scanMacroCols formula)])) := by
    unfold fullPanel
    simp [List.append_assoc]
  rw [hchunk]
  rw [List.getElem?_append, if_neg (by simp [hlenA])]
  rw [List.getElem?_append, if_pos (by simp [hlenA])]
  rw [hlenA, Nat.sub_self, List.getElem?_cons_zero]

theorem fullPanel_row2 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (s : ℕ) (h1 : 671 < s) (h2 : s < 1343) :
    (fullPanel family formula i)[s]? =
      some (fineRowTokens family (allNoneScanKinds formula)
        ⟨s - 672, by simpa [blockFineExtent] using (by omega : s - 672 < 671)⟩) := by
  obtain ⟨hlenA, hlenC⟩ := fullPanel_len_parts family formula i
  have hchunk : fullPanel family formula i =
      macroRowsOf family (clauseScanKinds formula i) ++
        ([gapRowTokens (scanMacroCols formula)] ++
          (macroRowsOf family (allNoneScanKinds formula) ++
            [gapRowTokens (scanMacroCols formula)])) := by
    unfold fullPanel
    simp [List.append_assoc]
  rw [hchunk]
  rw [List.getElem?_append, if_neg (by simp [hlenA]; omega)]
  rw [List.getElem?_append, if_neg (by simp [hlenA]; omega)]
  rw [List.getElem?_append]
  have hg : [gapRowTokens (scanMacroCols formula)].length = 1 := rfl
  rw [hg]
  have hsub : s - (macroRowsOf family (clauseScanKinds formula i)).length -
      1 = s - 672 := by
    rw [hlenA]; omega
  rw [hsub]
  rw [if_pos (by rw [hlenC]; omega : s - 672 < (macroRowsOf family (allNoneScanKinds formula)).length)]
  unfold macroRowsOf
  rw [List.getElem?_ofFn, dif_pos (by simpa [blockFineExtent] using (by omega : s - 672 < 671))]

theorem fullPanel_gap2 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    (fullPanel family formula i)[1343]? = some (gapRowTokens (scanMacroCols formula)) := by
  obtain ⟨hlenA, hlenC⟩ := fullPanel_len_parts family formula i
  have hchunk : fullPanel family formula i =
      macroRowsOf family (clauseScanKinds formula i) ++
        ([gapRowTokens (scanMacroCols formula)] ++
          (macroRowsOf family (allNoneScanKinds formula) ++
            [gapRowTokens (scanMacroCols formula)])) := by
    unfold fullPanel
    simp [List.append_assoc]
  rw [hchunk]
  rw [List.getElem?_append, if_neg (by simp [hlenA])]
  rw [List.getElem?_append, if_neg (by simp [hlenA])]
  rw [List.getElem?_append]
  have hg : [gapRowTokens (scanMacroCols formula)].length = 1 := rfl
  rw [hg]
  have hsub : 1343 - (macroRowsOf family (clauseScanKinds formula i)).length -
      1 = 671 := by
    rw [hlenA]
  rw [hsub]
  rw [if_neg (by rw [hlenC]; omega)]
  have hz : 671 - (macroRowsOf family (allNoneScanKinds formula)).length = 0 := by
    rw [hlenC]
  rw [hz, List.getElem?_cons_zero]

/-! ## The panel rows equal `rowOf` -/

/-- The even clause macro row of clause `i` is `rowOf` at row `1344 i`. -/
private theorem rowOf_even (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (s : Fin blockFineExtent) :
    fineRowTokens family (clauseScanKinds formula i) s =
      rowOf family formula (1344 * i.val + s.val) := by
  have hkind : clauseScanKinds formula i =
      List.ofFn fun bc : Fin (scanMacroCols formula) =>
        formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ bc :=
    emittedRowKinds_even formula i
  rw [hkind, fineRowTokens_eq_ofFn family (formulaScanKinds formula)
    ⟨2 * i.val, by unfold scanMacroRows; omega⟩ s]
  unfold rowOf
  congr 1
  rw [show 672 * (2 * i.val) + s.val = 1344 * i.val + s.val by ring]

/-- The first gap row after clause `i`'s even row is `rowOf` at `1344 i + 671`. -/
private theorem rowOf_gap1 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) :
    gapRowTokens (scanMacroCols formula) =
      rowOf family formula (1344 * i.val + 671) := by
  have hbr : 2 * i.val + 1 < scanMacroRows formula := by
    simp [scanMacroRows]; omega
  rw [gapRowTokens_eq_ofFn family (formulaScanKinds formula)
    ⟨2 * i.val, by unfold scanMacroRows; omega⟩ (by simpa using hbr)]
  unfold rowOf
  congr 1
  rw [show 672 * (2 * i.val) + 671 = 1344 * i.val + 671 by ring]

/-- The all-`none` spacer row is `rowOf` at `1344 i + 672 + s`. -/
private theorem rowOf_odd (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (s : Fin blockFineExtent) :
    fineRowTokens family (allNoneScanKinds formula) s =
      rowOf family formula (1344 * i.val + 672 + s.val) := by
  have hkind : allNoneScanKinds formula =
      List.ofFn fun bc : Fin (scanMacroCols formula) =>
        formulaScanKinds formula ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ bc :=
    (formulaScanKinds_odd_row_all formula i).symm
  rw [hkind, fineRowTokens_eq_ofFn family (formulaScanKinds formula)
    ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩ s]
  unfold rowOf
  congr 1
  rw [show 672 * (2 * i.val + 1) + s.val = 1344 * i.val + 672 + s.val by ring]

/-- The final gap row is present only when a further clause follows. -/
private theorem rowOf_gap2 (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (hnext : i.val + 1 < formula.length) :
    gapRowTokens (scanMacroCols formula) =
      rowOf family formula (1344 * i.val + 1343) := by
  have hbr : 2 * i.val + 1 + 1 < scanMacroRows formula := by
    unfold scanMacroRows; omega
  let br : Fin (scanMacroRows formula) :=
    ⟨2 * i.val + 1, by unfold scanMacroRows; omega⟩
  rw [gapRowTokens_eq_ofFn family (formulaScanKinds formula) br (by simpa [br] using hbr)]
  unfold rowOf
  congr 1
  rw [show 672 * (2 * i.val + 1) + 671 = 1344 * i.val + 1343 by ring]

/-- A row of a padded panel that lies inside the board range is `rowOf`. -/
theorem fullPanel_row_eq_rowOf (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (s : ℕ) (hs : s < 1344)
    (hboard : 1344 * i.val + s < 1344 * formula.length - 1) :
    (fullPanel family formula i)[s]'hs =
      rowOf family formula (1344 * i.val + s) := by
  by_cases h1 : s < 671
  · have hq := fullPanel_row1 family formula i s h1
    rw [List.getElem?_eq_getElem hs] at hq
    have hval := Option.some.inj hq
    have hrow := rowOf_even family formula i ⟨s, by simpa [blockFineExtent] using h1⟩
    exact hval.trans (by simpa using hrow)
  · by_cases h2 : s = 671
    · subst h2
      have hq := fullPanel_gap1 family formula i
      rw [List.getElem?_eq_getElem hs] at hq
      exact (Option.some.inj hq).trans (rowOf_gap1 family formula i)
    · by_cases h3 : s < 1343
      · have hq := fullPanel_row2 family formula i s (by omega) h3
        rw [List.getElem?_eq_getElem hs] at hq
        have hval := Option.some.inj hq
        have hidx : 1344 * i.val + 672 + (s - 672) = 1344 * i.val + s := by omega
        have hrow := rowOf_odd family formula i
          ⟨s - 672, by simpa [blockFineExtent] using (by omega : s - 672 < 671)⟩
        rw [hidx] at hrow
        exact hval.trans hrow
      · have hs1343 : s = 1343 := by omega
        subst hs1343
        have hnext : i.val + 1 < formula.length := by
          have := i.isLt
          omega
        have hq := fullPanel_gap2 family formula i
        rw [List.getElem?_eq_getElem hs] at hq
        exact (Option.some.inj hq).trans (rowOf_gap2 family formula i hnext)

/-! ### The full row list is the board row list plus one final gap row -/

private theorem flatten_ofFn_last_append {α : Type} (n : ℕ) (f : Fin n → List α)
    (g : List α) :
    (List.ofFn fun i : Fin n => f i ++ (if i.val + 1 < n then [] else g)).flatten =
      (List.ofFn f).flatten ++ (if 0 < n then g else []) := by
  cases n with
  | zero => simp
  | succ n =>
      have hpos : 0 < n + 1 := by omega
      rw [if_pos hpos]
      rw [List.ofFn_succ']
      rw [List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      have hcast : (List.ofFn fun i : Fin n =>
          (fun i : Fin (n + 1) =>
            f i ++ (if i.val + 1 < n + 1 then ([] : List α) else g)) i.castSucc) =
          List.ofFn fun i : Fin n => f i.castSucc := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro j h1 h2
          rw [List.length_ofFn] at h1 h2
          rw [List.getElem_ofFn, List.getElem_ofFn]
          have hlt : j + 1 < n + 1 := by omega
          simp only [Fin.val_castSucc]
          rw [if_pos hlt, List.append_nil]
      rw [hcast]
      have hlastun : ¬ ((Fin.last n).val + 1 < n + 1) := by
        simp [Fin.last]
      rw [if_neg hlastun]
      rw [List.ofFn_succ', List.concat_eq_append,
        List.flatten_append, List.flatten_singleton]
      simp [List.append_assoc]

theorem fullRowList_eq_boardRowList_append (family : ScanBlockFamily)
    (formula : Formula ℕ) :
    fullRowList family formula =
      boardRowList family formula ++
        (if 0 < formula.length then [gapRowTokens (scanMacroCols formula)] else []) := by
  unfold fullRowList boardRowList
  have hrow : (List.ofFn fun i : Fin formula.length => fullPanel family formula i) =
      List.ofFn fun i : Fin formula.length =>
        clausePanelRows family formula i ++
          (if i.val + 1 < formula.length then []
            else [gapRowTokens (scanMacroCols formula)]) := by
    rw [List.ofFn_inj]
    funext i
    unfold fullPanel clausePanelRows
    by_cases hmore : i.val + 1 < formula.length
    · simp [hmore, List.append_assoc]
    · simp [hmore, List.append_assoc]
  rw [hrow]
  rw [flatten_ofFn_last_append formula.length
    (fun i : Fin formula.length => clausePanelRows family formula i)
    [gapRowTokens (scanMacroCols formula)]]

theorem boardRowList_eq_fullRowList_dropLast (family : ScanBlockFamily)
    (formula : Formula ℕ) :
    boardRowList family formula = (fullRowList family formula).dropLast := by
  rw [fullRowList_eq_boardRowList_append]
  by_cases hz : 0 < formula.length
  · rw [if_pos hz]
    rw [List.dropLast_concat]
  · rw [if_neg hz]
    rw [List.append_nil]
    have h0 : formula.length = 0 := by omega
    have hlen0 : (boardRowList family formula).length = 0 := by
      rw [boardRowList_length, h0]
    rw [List.eq_nil_of_length_eq_zero hlen0]
    simp


/-! ### The board row identity -/

theorem boardRowList_getElem_eq_rowOf (family : ScanBlockFamily) (formula : Formula ℕ)
    (r : ℕ) (hr : r < (boardRowList family formula).length) :
    (boardRowList family formula)[r]'hr = rowOf family formula r := by
  have hlenb : (boardRowList family formula).length = 1344 * formula.length - 1 :=
    boardRowList_length family formula
  have hrlen : r < 1344 * formula.length - 1 := by rw [hlenb] at hr; exact hr
  have hrf : r < (fullRowList family formula).length := by
    rw [fullRowList_eq_boardRowList_append, List.length_append]
    rw [hlenb]
    split_ifs with hpos
    · simp; omega
    · simp; omega
  have hpos : 0 < 1344 := by decide
  have hn : 0 < formula.length := by
    by_contra h0
    have hz : formula.length = 0 := by omega
    rw [hz] at hrlen
    simp at hrlen
  have hi : r / 1344 < formula.length := by
    have h1 : r < 1344 * formula.length := by omega
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using h1)
  have hs : r % 1344 < 1344 := Nat.mod_lt _ hpos
  have hdecomp : r = 1344 * (r / 1344) + r % 1344 := by
    have := Nat.div_add_mod r 1344; omega
  let i : Fin formula.length := ⟨r / 1344, hi⟩
  let s : Fin 1344 := ⟨r % 1344, hs⟩
  have hfullr : r < (fullRowList family formula).length := by
    rw [fullRowList_eq_boardRowList_append, List.length_append, hlenb]
    by_cases hpp : 0 < formula.length
    · rw [if_pos hpp]
      simp only [List.length_singleton]
      have : formula.length - 1 + 1 = formula.length := by omega
      omega
    · rw [if_neg hpp]
      simp only [List.length_nil, add_zero]
      omega
  have hd : (boardRowList family formula)[r]'hr =
      (fullRowList family formula)[r]'hfullr := by
    have hlen_drop : r < (fullRowList family formula).dropLast.length := by
      rw [List.length_dropLast, fullRowList_length]
      omega
    have hq : (boardRowList family formula)[r]? = (fullRowList family formula)[r]? := by
      rw [boardRowList_eq_fullRowList_dropLast]
      rw [List.getElem?_dropLast]
      rw [if_pos (by rw [fullRowList_length]; omega)]
    apply getElem_eq_of_getElem?_eq hr
    rw [hq, List.getElem?_eq_getElem hfullr]
  rw [hd]
  have hfullr' : 1344 * i.val + s.val < (fullRowList family formula).length := by
    rw [fullRowList_length]; rw [← hdecomp]; omega
  have hgeteq : (fullRowList family formula)[r]'hfullr =
      (fullRowList family formula)[1344 * i.val + s.val]'hfullr' := by
    congr 1
  rw [hgeteq]
  have hq1 : (fullRowList family formula)[1344 * i.val + s.val]? =
      (fullPanel family formula i)[s.val]? :=
    fullRowList_getElem? family formula i s
  have hq2 : (fullPanel family formula i)[s.val]? =
      some ((fullPanel family formula i)[s.val]'(by rw [fullPanel_length]; exact s.isLt)) :=
    List.getElem?_eq_getElem (by rw [fullPanel_length]; exact s.isLt)
  have hboard : 1344 * i.val + s.val < 1344 * formula.length - 1 := by
    rw [← hdecomp]; exact hrlen
  have hrow := fullPanel_row_eq_rowOf family formula i s.val s.isLt hboard
  have hleft : (fullRowList family formula)[1344 * i.val + s.val]'hfullr' =
      (fullPanel family formula i)[s.val]'(by rw [fullPanel_length]; exact s.isLt) := by
    apply getElem_eq_of_getElem?_eq hfullr'
    rw [hq1, hq2]
  rw [hleft, hrow]
  congr 1
  exact hdecomp.symm

/-! ### The emitted list is the flattened `fineCell` matrix -/

theorem emittedFormulaChunks_eq_ofFn (family : ScanBlockFamily) (formula : Formula ℕ) :
    emittedFormulaChunks family formula =
      List.ofFn fun k : Fin ((1344 * formula.length - 1) *
          (672 * scanMacroCols formula - 1)) =>
        tokenOfCell (fineCell (family.flatten (formulaScanKinds formula))
          (k.val / (672 * scanMacroCols formula - 1))
          (k.val % (672 * scanMacroCols formula - 1))) := by
  rw [← boardRowList_flatten]
  have hrows : boardRowList family formula =
      List.ofFn fun r : Fin (1344 * formula.length - 1) =>
        rowOf family formula r.val := by
    apply List.ext_getElem
    · rw [boardRowList_length, List.length_ofFn]
    · intro r h1 h2
      rw [List.getElem_ofFn]
      exact boardRowList_getElem_eq_rowOf family formula r h1
  rw [hrows]
  unfold rowOf
  rw [matrix_flatten_eq_ofFn (1344 * formula.length - 1)
    (672 * scanMacroCols formula - 1)
    (fun r c => tokenOfCell (fineCell (family.flatten (formulaScanKinds formula)) r c))]

end MinesweeperReductionMachine
