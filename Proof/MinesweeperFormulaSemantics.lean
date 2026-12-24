import Proof.MinesweeperFormulaEmitter
import Proof.MinesweeperFlattenEquiv
import Proof.MinesweeperRenderSemantic
import Proof.LeanNPHardness.MachineTableauCodes
import Mathlib.Algebra.Polynomial.Basic

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

namespace MinesweeperReductionMachine
open LeanNPHardness.CNF
open LeanNPHardness.CNF.Unary
open LeanNPHardness.Routines
open MinesweeperGrid
open LeanNPHardness.MinesweeperRender
open LeanNPHardness.MachineTableau


private theorem flatten_length_uniform {α : Type} (L : List (List α)) (w : ℕ)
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

private theorem getD_flatten_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (hw : ∀ l ∈ L, l.length = w) (k : ℕ) (d : α) :
    L.flatten.getD k d =
      if h : k < L.length * w then (L.getD (k / w) []).getD (k % w) d else d := by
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
        rw [List.flatten_cons, List.getD_append _ _ d k hkh, dif_pos hbig, hdiv, hmod]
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
          rw [List.flatten_cons, dif_pos hkbig, hstep]
          rw [List.getD_append_right _ _ d _ (by omega)]
          have hsub : head.length + k' - head.length = k' := by omega
          rw [hsub]
          have hi := ih htail k'
          rw [dif_pos hkl] at hi
          have hdiv' : (head.length + k') / w = k' / w + 1 := by
            rw [← hstep]; exact hdiv
          have hmod' : (head.length + k') % w = k' % w := by
            rw [← hstep]; exact hmod
          rw [hdiv', hmod', List.getD_cons_succ, hi]
        · have hkbig : ¬ k < (head :: tail).length * w := by
            intro h; exact hkl (hbig.mp h)
          rw [dif_neg hkbig]
          have hlen_tail : tail.flatten.length = tail.length * w :=
            flatten_length_uniform tail w htail
          rw [List.flatten_cons]
          have hge : (head ++ tail.flatten).length ≤ k := by
            rw [List.length_append, hh, hlen_tail]
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          simp

theorem matrix_flatten_eq_ofFn {α : Type} (rows cols : ℕ) (f : ℕ → ℕ → α) :
    ((List.ofFn fun r : Fin rows => List.ofFn fun c : Fin cols => f r.val c.val).flatten) =
      List.ofFn (fun k : Fin (rows * cols) => f (k.val / cols) (k.val % cols)) := by
  apply List.ext_getElem
  · have hlen := flatten_length_uniform
      (List.ofFn fun r : Fin rows => List.ofFn fun c : Fin cols => f r.val c.val) cols
      (by
        intro l hl
        rw [List.mem_ofFn] at hl
        obtain ⟨r, rfl⟩ := hl
        simp)
    rw [hlen]
    simp only [List.length_ofFn]

  · intro k hk hk'
    let L : List (List α) := List.ofFn fun r : Fin rows => List.ofFn fun c : Fin cols => f r.val c.val
    have hLlen : L.length = rows := by simp [L]
    have hw : ∀ l ∈ L, l.length = cols := by
      intro l hl
      rw [List.mem_ofFn] at hl
      obtain ⟨r, rfl⟩ := hl
      simp [L]
    have hklt : k < rows * cols := by
      have hlen : L.flatten.length = rows * cols := by
        rw [flatten_length_uniform L cols hw, hLlen]
      rw [hlen] at hk
      exact hk
    have hpos : 0 < cols := by
      by_cases hz : cols = 0
      · subst hz; simp at hklt
      · omega
    have hklt' : k < L.length * cols := by simpa [hLlen] using hklt
    have hget := getD_flatten_uniform L cols hw k (f 0 0)
    rw [dif_pos hklt'] at hget
    have hr : k / cols < L.length := by
      have := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using hklt')
      simpa [hLlen] using this
    have hc : k % cols < cols := Nat.mod_lt _ hpos
    have hrow : L.getD (k / cols) [] = L[k / cols] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      rfl
    rw [hrow] at hget
    have hleft : L.flatten[k]'hk = L.flatten.getD k (f 0 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    have hc' : k % cols < L[k / cols].length := by
      rw [hw L[k / cols] (List.getElem_mem hr)]
      exact hc
    have hright : L[k / cols][k % cols]'hc' = (L[k / cols]).getD (k % cols) (f 0 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
      rfl
    rw [hleft, hget, ← hright]
    simp [L, List.getElem_ofFn]




private theorem div8_672 (m x : ℕ) : (672 * m + x) / 8 = 84 * m + x / 8 := by
  rw [show 672 * m = 8 * (84 * m) by ring]
  exact Nat.mul_add_div (by decide : 0 < 8) (84 * m) x

private theorem mod8_672 (m x : ℕ) : (672 * m + x) % 8 = x % 8 := by
  rw [show 672 * m = 8 * (84 * m) by ring]
  exact Nat.mul_add_mod 8 (84 * m) x

private theorem lt84_of_lt671 {x : ℕ} (h : x < 671) : x / 8 < 84 :=
  Nat.div_lt_of_lt_mul (by omega)

private theorem lt83_of_mod7 {x : ℕ} (h : x < 671) (h7 : x % 8 = 7) : x / 8 < 83 := by
  have hd : x = 8 * (x / 8) + x % 8 := (Nat.div_add_mod x 8).symm
  rw [h7] at hd
  omega

private theorem mul84_lt_of_fin {n : ℕ} (b : Fin n) (l : Fin scanBlockStride) :
    84 * b.val + l.val < scanBlockStride * n := by
  have h1 : b.val + 1 ≤ n := by omega
  have hl : l.val < 84 := l.isLt
  have h2 : 84 * b.val + l.val < 84 * (b.val + 1) := by omega
  have h3 : 84 * (b.val + 1) ≤ scanBlockStride * n := by
    show 84 * (b.val + 1) ≤ 84 * n
    exact Nat.mul_le_mul_left 84 h1
  exact lt_of_lt_of_le h2 h3

private theorem macroRow_val {n : ℕ} (b : Fin n) (l : Fin scanBlockStride) :
    (macroRowCell b l).val = 84 * b.val + l.val := by
  simp [macroRowCell, scanBlockStride, Nat.mul_comm]

private theorem macroCol_val {n : ℕ} (b : Fin n) (l : Fin scanBlockStride) :
    (macroColCell b l).val = 84 * b.val + l.val := by
  simp [macroColCell, scanBlockStride, Nat.mul_comm]

theorem flat_tile_at_84
    (family : ScanBlockFamily) {rows cols : ℕ} (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) (lr' lc' : Fin scanBlockStride) :
    (family.flatten kindAt).tile
        ⟨84 * br.val + lr'.val, mul84_lt_of_fin br lr'⟩
        ⟨84 * bc.val + lc'.val, mul84_lt_of_fin bc lc'⟩ =
      (family.block (kindAt br bc)).grid.tile lr' lc' := by
  have hrEq : (⟨84 * br.val + lr'.val, mul84_lt_of_fin br lr'⟩ :
      Fin (scanBlockStride * rows)) = macroRowCell br lr' := by
    apply Fin.ext; exact (macroRow_val br lr').symm
  have hcEq : (⟨84 * bc.val + lc'.val, mul84_lt_of_fin bc lc'⟩ :
      Fin (scanBlockStride * cols)) = macroColCell bc lc' := by
    apply Fin.ext; exact (macroCol_val bc lc').symm
  rw [hrEq, hcEq]
  exact flatten_tile_at kindAt br bc lr' lc'

theorem flat_tile_at_bottom
    (family : ScanBlockFamily) {rows cols : ℕ} (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) {lr : ℕ} (hlr : lr < scanBlockStride)
    (hR : 84 * br.val + lr < scanBlockStride * rows) (lc' : Fin scanBlockStride) :
    (family.flatten kindAt).tile
        ⟨84 * br.val + lr, hR⟩
        ⟨84 * bc.val + lc'.val, mul84_lt_of_fin bc lc'⟩ =
      (family.block (kindAt br bc)).grid.tile ⟨lr, hlr⟩ lc' := by
  have hrEq : (⟨84 * br.val + lr, hR⟩ : Fin (scanBlockStride * rows)) =
      macroRowCell br ⟨lr, hlr⟩ := by
    apply Fin.ext; exact (macroRow_val br ⟨lr, hlr⟩).symm
  have hcEq : (⟨84 * bc.val + lc'.val, mul84_lt_of_fin bc lc'⟩ :
      Fin (scanBlockStride * cols)) = macroColCell bc lc' := by
    apply Fin.ext; exact (macroCol_val bc lc').symm
  rw [hrEq, hcEq]
  exact flatten_tile_at kindAt br bc ⟨lr, hlr⟩ lc'

theorem flat_tile_at_bottom_left
    (family : ScanBlockFamily) {rows cols : ℕ} (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) {lr lc : ℕ} (hlr : lr < scanBlockStride)
    (hlc : lc < scanBlockStride) (hR : 84 * br.val + lr < scanBlockStride * rows)
    (hC : 84 * bc.val + lc < scanBlockStride * cols) :
    (family.flatten kindAt).tile ⟨84 * br.val + lr, hR⟩ ⟨84 * bc.val + lc, hC⟩ =
      (family.block (kindAt br bc)).grid.tile ⟨lr, hlr⟩ ⟨lc, hlc⟩ := by
  have hrEq : (⟨84 * br.val + lr, hR⟩ : Fin (scanBlockStride * rows)) =
      macroRowCell br ⟨lr, hlr⟩ := by
    apply Fin.ext; exact (macroRow_val br ⟨lr, hlr⟩).symm
  have hcEq : (⟨84 * bc.val + lc, hC⟩ : Fin (scanBlockStride * cols)) =
      macroColCell bc ⟨lc, hlc⟩ := by
    apply Fin.ext; exact (macroCol_val bc ⟨lc, hlc⟩).symm
  rw [hrEq, hcEq]
  exact flatten_tile_at kindAt br bc ⟨lr, hlr⟩ ⟨lc, hlc⟩

theorem fineCell_flatten_window_eq
    (family : ScanBlockFamily) {rows cols : ℕ} (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) (rr cc : ℕ) (hrr : rr < 671) (hcc : cc < 671) :
    fineCell (family.flatten kindAt) (672 * br.val + rr) (672 * bc.val + cc) =
      fineCell (family.block (kindAt br bc)).grid rr cc := by
  let lr := rr / 8
  let dr := rr % 8
  let lc := cc / 8
  let dc := cc % 8
  have hlr : lr < 84 := lt84_of_lt671 hrr
  have hlc : lc < 84 := lt84_of_lt671 hcc
  have hdr : dr < 8 := Nat.mod_lt rr (by decide)
  have hdc : dc < 8 := Nat.mod_lt cc (by decide)
  have hllr : lr < scanBlockStride := by simpa [scanBlockStride] using hlr
  have hllc : lc < scanBlockStride := by simpa [scanBlockStride] using hlc
  have hrr' : rr = 8 * lr + dr := (Nat.div_add_mod rr 8).symm
  have hcc' : cc = 8 * lc + dc := (Nat.div_add_mod cc 8).symm
  have hRm : 672 * br.val + rr = 8 * (84 * br.val + lr) + dr := by
    rw [hrr']; ring
  have hCm : 672 * bc.val + cc = 8 * (84 * bc.val + lc) + dc := by
    rw [hcc']; ring
  have hRnil : 84 * br.val + lr < scanBlockStride * rows := by
    have h1 : br.val + 1 ≤ rows := by omega
    have h2 : 84 * br.val + lr < 84 * (br.val + 1) := by omega
    show 84 * br.val + lr < 84 * rows
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h1)
  have hCnil : 84 * bc.val + lc < scanBlockStride * cols := by
    have h1 : bc.val + 1 ≤ cols := by omega
    have h2 : 84 * bc.val + lc < 84 * (bc.val + 1) := by omega
    show 84 * bc.val + lc < 84 * cols
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h1)
  have hRedge : dr = 7 → 84 * br.val + lr + 1 < scanBlockStride * rows := by
    intro h7
    have hle := lt83_of_mod7 hrr h7
    have h2 : 84 * br.val + lr + 1 < 84 * (br.val + 1) := by omega
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 (by omega))
  have hCedge : dc = 7 → 84 * bc.val + lc + 1 < scanBlockStride * cols := by
    intro h7
    have hle := lt83_of_mod7 hcc h7
    have h2 : 84 * bc.val + lc + 1 < 84 * (bc.val + 1) := by omega
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 (by omega))
  have hbEdgeR : dr = 7 → lr + 1 < scanBlockStride := by
    intro h7; have := lt83_of_mod7 hrr h7; show lr + 1 < 84; omega
  have hbEdgeC : dc = 7 → lc + 1 < scanBlockStride := by
    intro h7; have := lt83_of_mod7 hcc h7; show lc + 1 < 84; omega
  rw [hRm, hCm, hrr', hcc']
  by_cases hrow : dr = 7
  · rw [hrow]
    by_cases hcol : dc = 7
    · rw [hcol, fineCell_points_eq (family.flatten kindAt) (84 * br.val + lr) (84 * bc.val + lc),
        fineCell_points_eq (family.block (kindAt br bc)).grid lr lc]
    · have hdc7 : dc < 7 := by omega
      by_cases hd : dc = 0 ∨ dc = 1 ∨ dc = 5 ∨ dc = 6
      · rw [fineCell_rowGap_fixed (family.flatten kindAt) (84 * br.val + lr)
            (84 * bc.val + lc) dc hd,
          fineCell_rowGap_fixed (family.block (kindAt br bc)).grid lr lc dc hd]
      · have hd234 : dc = 2 ∨ dc = 3 ∨ dc = 4 := by omega
        have hR1 : 84 * br.val + lr + 1 < scanBlockStride * rows := hRedge hrow
        have hB1 : lr + 1 < scanBlockStride := hbEdgeR hrow
        rw [fineCell_rowGap_active (family.flatten kindAt) hd234 hR1 hCnil,
            fineCell_rowGap_active (family.block (kindAt br bc)).grid hd234 hB1 hllc]
        have c1 : ((family.flatten kindAt).tile ⟨84 * br.val + lr, hRnil⟩ ⟨84 * bc.val + lc, hCnil⟩).active .bottom =
            ((family.block (kindAt br bc)).grid.tile ⟨lr, hllr⟩ ⟨lc, hllc⟩).active .bottom := by
          rw [flat_tile_at_bottom_left family kindAt br bc hllr hllc hRnil hCnil]
        have c2 : ((family.flatten kindAt).tile ⟨84 * br.val + lr + 1, hR1⟩ ⟨84 * bc.val + lc, hCnil⟩).active .top =
            ((family.block (kindAt br bc)).grid.tile ⟨lr + 1, hB1⟩ ⟨lc, hllc⟩).active .top := by
          have e := flat_tile_at_bottom_left family kindAt br bc hB1 hllc (lr := lr + 1)
            (show 84 * br.val + (lr + 1) < scanBlockStride * rows by omega) hCnil
          exact congrArg (fun t => t.active .top) e
        rw [c1, c2]
  · have hdr7 : dr < 7 := by omega
    by_cases hcol : dc = 7
    · rw [hcol]
      by_cases hd : dr = 0 ∨ dr = 1 ∨ dr = 5 ∨ dr = 6
      · rw [fineCell_colGap_fixed (family.flatten kindAt) (84 * br.val + lr)
            (84 * bc.val + lc) dr hd,
          fineCell_colGap_fixed (family.block (kindAt br bc)).grid lr lc dr hd]
      · have hd234 : dr = 2 ∨ dr = 3 ∨ dr = 4 := by omega
        have hC1 : 84 * bc.val + lc + 1 < scanBlockStride * cols := hCedge hcol
        have hB1 : lc + 1 < scanBlockStride := hbEdgeC hcol
        rw [fineCell_colGap_active (family.flatten kindAt) hd234 hRnil hC1,
            fineCell_colGap_active (family.block (kindAt br bc)).grid hd234 hllr hB1]
        have c1 : ((family.flatten kindAt).tile ⟨84 * br.val + lr, hRnil⟩ ⟨84 * bc.val + lc, hCnil⟩).active .right =
            ((family.block (kindAt br bc)).grid.tile ⟨lr, hllr⟩ ⟨lc, hllc⟩).active .right := by
          rw [flat_tile_at_bottom_left family kindAt br bc hllr hllc hRnil hCnil]
        have c2 : ((family.flatten kindAt).tile ⟨84 * br.val + lr, hRnil⟩ ⟨84 * bc.val + lc + 1, hC1⟩).active .left =
            ((family.block (kindAt br bc)).grid.tile ⟨lr, hllr⟩ ⟨lc + 1, hB1⟩).active .left := by
          have e := flat_tile_at_bottom_left family kindAt br bc hllr hB1 hRnil
            (lc := lc + 1) (show 84 * bc.val + (lc + 1) < scanBlockStride * cols by omega)
          exact congrArg (fun t => t.active .left) e
        rw [c1, c2]
    · have hdc7 : dc < 7 := by omega
      rw [fineCell_tile (grid := family.flatten kindAt) (tr := 84 * br.val + lr)
          (tc := 84 * bc.val + lc) (dr := dr) (dc := dc) hRnil hCnil hdr7 hdc7,
        fineCell_tile (grid := (family.block (kindAt br bc)).grid) (tr := lr) (tc := lc)
          (dr := dr) (dc := dc) hlr hlc hdr7 hdc7]
      congr 2
      exact flat_tile_at_bottom_left family kindAt br bc hllr hllc hRnil hCnil

private theorem fineCell_eq_gap_of_gap_row {rows cols : ℕ} (grid : Grid rows cols)
    (r c : ℕ) (hr : r % 8 = 7) :
    fineCell grid r c = .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩ := by
  have hpos : coarsePosition r c = none := by
    unfold coarsePosition
    simp only [hr]
    simp
  unfold fineCell
  rw [hpos]

private theorem fineCell_eq_gap_of_gap_col {rows cols : ℕ} (grid : Grid rows cols)
    (r c : ℕ) (hc : c % 8 = 7) :
    fineCell grid r c = .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩ := by
  have hpos : coarsePosition r c = none := by
    unfold coarsePosition
    simp only [hc]
    simp
  unfold fineCell
  rw [hpos]

private theorem gluesame_eq (b : Bool) :
    gluePairValue b b = if b then 5 else 6 := by
  cases b <;> rfl

private theorem glue_decide_eq (p : Prop) [Decidable p] :
    gluePairValue (decide p) (decide p) = if p then 5 else 6 := by
  by_cases h : p <;> simp [h, gluePairValue]

private theorem div8_render (m x : ℕ) (hx : x < 671) :
    (672 * m + x) / 8 = 84 * m + x / 8 := by
  rw [show 672 * m = 8 * (84 * m) by ring]
  exact Nat.mul_add_div (by decide : 0 < 8) (84 * m) x

private theorem mod8_render (m x : ℕ) :
    (672 * m + x) % 8 = x % 8 := by
  rw [show 672 * m = 8 * (84 * m) by ring]
  exact Nat.mul_add_mod 8 (84 * m) x

private theorem coarse_div_lt {n : ℕ} (a : Fin n) (l : Fin scanBlockStride) :
    84 * a.val + l.val < scanBlockStride * n := by
  have h : a.val + 1 ≤ n := by omega
  have hl : l.val < 84 := l.isLt
  have h2 : 84 * a.val + l.val < 84 * (a.val + 1) := by omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h)

theorem fineCell_flatten_vgap_eq
    (family : ScanBlockFamily) {rows cols : ℕ} (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) (rr : ℕ) (hrr : rr < 671)
    (hbc : bc.val + 1 < cols) :
    tokenOfCell (fineCell (family.flatten kindAt)
        (672 * br.val + rr) (672 * bc.val + 671)) =
      borderGapToken rr := by
  -- the coarse gap column sits between macro columns `bc` and `bc + 1`
  let coarseRow := 84 * br.val + rr / 8
  let lr := rr % 8
  let coarseGapCol := 84 * bc.val + 83
  have hr8 : (672 * br.val + rr) % 8 = lr := mod8_render _ _
  have hc8 : (672 * bc.val + 671) % 8 = 7 := by
    rw [show 672 * bc.val + 671 = 8 * (84 * bc.val + 83) + 7 by ring]
    exact Nat.mul_add_mod 8 _ _
  have hcell := fineCell_eq_gap_of_gap_col (family.flatten kindAt)
    (672 * br.val + rr) (672 * bc.val + 671) hc8
  rw [hcell]
  have hrow : coarseRow < scanBlockStride * rows := by
    have hk84 : rr / 8 < scanBlockStride := by
      have h := lt84_of_lt671 hrr
      simpa [scanBlockStride] using h
    have h := coarse_div_lt br ⟨rr / 8, hk84⟩
    simpa [coarseRow] using h
  have hcolgap : coarseGapCol + 1 < scanBlockStride * cols := by
    have h1 : bc.val + 1 < cols := hbc
    have h2 : 84 * (bc.val + 1) < 84 * cols :=
      Nat.mul_lt_mul_of_pos_left h1 (by decide)
    have h3 : 84 * bc.val + 83 + 1 = 84 * (bc.val + 1) := by ring
    simpa [coarseGapCol, scanBlockStride, h3]
  have hlr7sub : lr ≠ 7 → lr < 7 := by
    intro h7
    have hmod : lr < 8 := by
      unfold lr
      exact Nat.mod_lt _ (by decide)
    omega
  have hRdecomp : 672 * br.val + rr = 8 * coarseRow + lr := by
    calc
      672 * br.val + rr
          = 672 * br.val + (8 * (rr / 8) + rr % 8) := by
              rw [Nat.div_add_mod rr 8]
      _ = 8 * (84 * br.val + rr / 8) + lr := by
              unfold lr
              ring
      _ = 8 * coarseRow + lr := rfl
  have hCdecomp : 672 * bc.val + 671 = 8 * coarseGapCol + 7 := by
    unfold coarseGapCol
    ring
  rw [hRdecomp, hCdecomp]
  let k : Fin scanBlockStride := ⟨rr / 8, by
      have hk84 : rr / 8 < 84 := lt84_of_lt671 hrr
      simpa [scanBlockStride] using hk84⟩
  let cL : Fin cols := ⟨bc.val + 1, hbc⟩
  have hmidDecide : ∀ r : Fin scanBlockStride, r = blockMidRow ↔ r.val = scanBlockMid := by
    intro r
    constructor
    · intro h; subst h; rfl
    · intro h; apply Fin.ext; simpa [blockMidRow, scanBlockMid] using h
  have hRight := (family.block (kindAt br bc)).outer_ports_only
  have hLeft := (family.block (kindAt br cL)).outer_ports_only
  rcases hRight with ⟨_, hrightActive, _, _, _, _, _, hRightEdge⟩
  rcases hLeft with ⟨_, _, _, hleftActive, _, _, hLeftEdge, _⟩
  have hRa : ((family.flatten kindAt).tile
      ⟨coarseRow, hrow⟩ ⟨coarseGapCol, by omega⟩).active .right =
      decide (rr / 8 = scanBlockMid) := by
    have hk84 : rr / 8 < 84 := lt84_of_lt671 hrr
    have ht := flat_tile_at_bottom_left family kindAt br bc (lr := rr / 8) (lc := 83)
      (by simpa [scanBlockStride] using hk84) (by decide)
      (by
        have h : br.val + 1 ≤ rows := by omega
        have h2 : 84 * br.val + rr / 8 < 84 * (br.val + 1) := by omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h))
      (by
        have h : bc.val + 1 ≤ cols := by omega
        have h2 : 84 * bc.val + 83 < 84 * (bc.val + 1) := by omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h))
    have hk : (⟨rr / 8, by simpa [scanBlockStride] using hk84⟩ :
        Fin scanBlockStride) = k := rfl
    have hc : (⟨83, by decide⟩ : Fin scanBlockStride) = blockRightCol := by
      apply Fin.ext; rfl
    have ht' := congrArg (fun t => t.active .right) ht
    simp only [hk, hc] at ht'
    rw [ht', hRightEdge k]
    by_cases h : rr / 8 = scanBlockMid
    · have hkval : k = blockMidRow := Fin.ext (by simpa [k, blockMidRow, scanBlockMid] using h)
      simp [h, hkval, hrightActive]
    · have hkval : k ≠ blockMidRow := by
        intro hk'; apply h
        exact (hmidDecide k).mp hk'
      simp [h, hkval]
  have hLa : ((family.flatten kindAt).tile
      ⟨coarseRow, hrow⟩ ⟨coarseGapCol + 1, by omega⟩).active .left =
      decide (rr / 8 = scanBlockMid) := by
    have hk84 : rr / 8 < 84 := lt84_of_lt671 hrr
    have htmp := flat_tile_at_bottom_left family kindAt br cL (lr := rr / 8) (lc := 0)
      (by simpa [scanBlockStride] using hk84) (by decide)
      (by
        have h : br.val + 1 ≤ rows := by omega
        have h2 : 84 * br.val + rr / 8 < 84 * (br.val + 1) := by omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h))
      (by
        have h : cL.val + 1 ≤ cols := by omega
        have h2 : 84 * cL.val < 84 * (cL.val + 1) := by omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h))
    have hk : (⟨rr / 8, by simpa [scanBlockStride] using hk84⟩ :
        Fin scanBlockStride) = k := rfl
    have hc : (⟨0, by decide⟩ : Fin scanBlockStride) = blockLeftCol := by
      apply Fin.ext; rfl
    have ht' := congrArg (fun t => t.active .left) htmp
    simp only [hk, hc] at ht'
    have hrowshow : (⟨coarseRow, hrow⟩ : Fin (scanBlockStride * rows)) =
        ⟨84 * br.val + rr / 8, by simpa [coarseRow] using hrow⟩ := by
      apply Fin.ext
      simp [coarseRow]
    have hcolEq : (⟨coarseGapCol + 1, by omega⟩ : Fin (scanBlockStride * cols)) =
        ⟨84 * cL.val, by
          have h : cL.val + 1 ≤ cols := by omega
          have h2 : 84 * cL.val < 84 * (cL.val + 1) := by omega
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left 84 h)⟩ := by
      apply Fin.ext
      simp [cL, coarseGapCol]
      omega
    have ht'' : ((family.flatten kindAt).tile
        ⟨84 * br.val + rr / 8, by simpa [coarseRow] using hrow⟩
        ⟨84 * cL.val, by
          have h : cL.val + 1 ≤ cols := by omega
          have h2 : 84 * cL.val < 84 * (cL.val + 1) := by omega
          exact lt_of_lt_of_le h2 (by simpa [scanBlockStride] using Nat.mul_le_mul_left 84 h)⟩).active .left =
        ((family.block (kindAt br cL)).grid.tile k blockLeftCol).active .left := by
      exact ht'
    rw [hrowshow, hcolEq, ht'', hLeftEdge k]
    by_cases h : rr / 8 = scanBlockMid
    · have hkval : k = blockMidRow := Fin.ext (by simpa [k, blockMidRow, scanBlockMid] using h)
      simp [h, hkval, hleftActive]
    · have hkval : k ≠ blockMidRow := by
        intro hk'; apply h
        exact (hmidDecide k).mp hk'
      simp [h, hkval]
  have hclue : gapClueNat (family.flatten kindAt)
      (8 * coarseRow + lr) (8 * coarseGapCol + 7) = borderGapClue rr := by
    by_cases hlr7 : lr = 7
    · have hrm : rr % 8 = 7 := by simpa [lr] using hlr7
      have hleft : gapClueNat (family.flatten kindAt)
          (8 * coarseRow + lr) (8 * coarseGapCol + 7) = 4 := by
        unfold gapClueNat
        simp [hlr7]
      rw [hleft]
      unfold borderGapClue
      simp [hrm]
    · have hlr' : lr < 7 := hlr7sub hlr7
      rw [gapClueNat_vgap (family.flatten kindAt)
        (i := coarseRow) (j := coarseGapCol) (lr := lr)
        hrow (by simpa [coarseGapCol] using hcolgap) hlr']
      simp only [hRa, hLa]
      unfold borderGapClue
      have hglue : gluePairValue (decide (rr / 8 = scanBlockMid))
          (decide (rr / 8 = scanBlockMid)) =
          if rr / 8 = scanBlockMid then 5 else 6 :=
        glue_decide_eq (rr / 8 = scanBlockMid)
      have hglue' : gluePairValue (decide (rr / 8 = scanBlockMid))
          (decide (rr / 8 = scanBlockMid)) =
          if rr / 8 = scanBlockMid then 5 else 6 := hglue
      rw [hglue']
      have hrm : rr % 8 = lr := rfl
      interval_cases lr <;>
        simp [hlr7, hrm, scanBlockMid, borderGapClue]
  rw [hclue]
  unfold tokenOfCell borderGapToken
  simp only [MinesweeperStatement.Token.clue.injEq]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (borderGapClue rr).isLt

private theorem getElem?_flatMap_uniform {α β : Type} (L : List α)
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

private theorem flatMap_pair_getD (width : ℕ) (f : Fin width → ScanKind)
    (t : ℕ) (ht : t < 2 * width) :
    ((List.ofFn fun j : Fin width => [ScanKind.none, f j]).flatten).getD t
        ScanKind.none =
      if t % 2 = 0 then ScanKind.none else f ⟨t / 2, by omega⟩ := by
  let L : List (Fin width) := List.finRange width
  have hLlen : L.length = width := by simp [L]
  have hLget (m : ℕ) (hm : m < L.length) :
      L[m] = ⟨m, by simpa [hLlen] using hm⟩ := by
    simp [L]
  have hflat : L.flatMap (fun j : Fin width => [ScanKind.none, f j]) =
      (List.ofFn fun j : Fin width => [ScanKind.none, f j]).flatten := by
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [L]
    · intro i hi₁ hi₂
      simp [L]
  have hdiv : t / 2 < L.length := by
    rw [hLlen]
    omega
  have hmod : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hparity'' : t / 2 * 2 + t % 2 = t := by
    have h := Nat.div_add_mod t 2
    omega
  have hget := getElem?_flatMap_uniform L
    (fun j : Fin width => [ScanKind.none, f j]) 2 (by intro j; rfl)
    (m := t / 2) (i := t % 2) hdiv hmod
  have htable :
      (L.flatMap (fun j : Fin width => [ScanKind.none, f j]))[t / 2 * 2 + t % 2]? =
        ([ScanKind.none, f ⟨t / 2, by omega⟩] : List ScanKind)[t % 2]? := by
    rw [hget, hLget]
  have htable' :
      (List.ofFn fun j : Fin width => [ScanKind.none, f j]).flatten.getD t
          ScanKind.none =
        ([ScanKind.none, f ⟨t / 2, by omega⟩] : List ScanKind).getD (t % 2)
          ScanKind.none := by
    rw [List.getD_eq_getElem?_getD]
    conv_lhs => rw [← hparity'']
    rw [← hflat]
    rw [htable]
    rw [List.getD_eq_getElem?_getD]
  rw [htable']
  by_cases hpar : t % 2 = 0
  · simp [hpar]
  · have hidx : t % 2 = 1 := by omega
    simp [hpar, hidx]

private theorem scanMacroCols_shape (formula : Formula ℕ) :
    scanMacroCols formula = 2 * (formulaUnarySize formula + 1) + 3 := by
  unfold scanMacroCols
  omega

private theorem formulaScanKinds_even_interior (formula : Formula ℕ)
    (i : Fin formula.length) (j : Fin (scanMacroCols formula))
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ scanMacroCols formula - 1) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ j =
      if j.val % 2 = 0 then
        if hasMixedPolarity (formula.getD i.val []) = true then .none
        else scanKindAt (formula.getD i.val []) (j.val / 2 - 1)
      else .none := by
  unfold formulaScanKinds
  rw [if_pos (by omega : (2 * i.val) % 2 = 0)]
  rw [show (2 * i.val) / 2 = i.val by omega]
  rw [if_neg hj0, if_neg hjlast]

private theorem getD_append {α : Type} (l1 l2 : List α) (i : ℕ) (d : α) :
    (l1 ++ l2).getD i d =
      if i < l1.length then l1.getD i d else l2.getD (i - l1.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < l1.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

private theorem getD_replicate {α : Type} (n : ℕ) (a d : α) (i : ℕ) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i < n <;> simp [h]

private theorem getD_cons {α : Type} (a : α) (l : List α) (i : ℕ) (d : α) :
    (a :: l).getD i d = if i = 0 then a else l.getD (i - 1) d := by
  cases i with
  | zero => simp
  | succ i =>
      have h : ¬ (i + 1) = 0 := by omega
      simp [h, Nat.add_sub_cancel]

private theorem formulaScanKinds_even_anchor_or_scan (formula : Formula ℕ)
    (i : Fin formula.length) (j : Fin (scanMacroCols formula)) :
    formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ j =
      if j.val = 0 then .anchorFalse
      else if j.val = scanMacroCols formula - 1 then
        if hasMixedPolarity (formula.getD i.val []) = true then .none else .anchorTrue
      else if j.val % 2 = 0 then
        if hasMixedPolarity (formula.getD i.val []) = true then .none
        else scanKindAt (formula.getD i.val []) (j.val / 2 - 1)
      else .none := by
  rcases j with ⟨jv, hjv⟩
  by_cases h0 : jv = 0
  · have hj : (⟨jv, hjv⟩ : Fin (scanMacroCols formula)) =
        ⟨0, by unfold scanMacroCols; omega⟩ := Fin.ext h0
    rw [hj]
    have hif :
        (if (⟨0, by unfold scanMacroCols; omega⟩ :
            Fin (scanMacroCols formula)).val = 0 then
            ScanKind.anchorFalse
          else if (⟨0, by unfold scanMacroCols; omega⟩ :
              Fin (scanMacroCols formula)).val = scanMacroCols formula - 1 then
            if hasMixedPolarity (formula.getD i.val []) = true then ScanKind.none
            else ScanKind.anchorTrue
          else if (⟨0, by unfold scanMacroCols; omega⟩ :
              Fin (scanMacroCols formula)).val % 2 = 0 then
            if hasMixedPolarity (formula.getD i.val []) = true then ScanKind.none
            else scanKindAt (formula.getD i.val [])
              ((⟨0, by unfold scanMacroCols; omega⟩ :
                Fin (scanMacroCols formula)).val / 2 - 1)
          else ScanKind.none) = ScanKind.anchorFalse := by simp
    rw [hif]
    exact get_formulaScanKinds_even_zero formula i
  · by_cases hlast : jv = scanMacroCols formula - 1
    · have hj : (⟨jv, hjv⟩ : Fin (scanMacroCols formula)) =
          ⟨scanMacroCols formula - 1, by omega⟩ := Fin.ext hlast
      rw [hj]
      have hpos : scanMacroCols formula - 1 ≠ 0 := by
        unfold scanMacroCols; omega
      have hif :
          (if (⟨scanMacroCols formula - 1, by omega⟩ :
              Fin (scanMacroCols formula)).val = 0 then ScanKind.anchorFalse
            else if (⟨scanMacroCols formula - 1, by omega⟩ :
                Fin (scanMacroCols formula)).val = scanMacroCols formula - 1 then
              if hasMixedPolarity (formula.getD i.val []) = true then ScanKind.none
              else ScanKind.anchorTrue
            else if (⟨scanMacroCols formula - 1, by omega⟩ :
                Fin (scanMacroCols formula)).val % 2 = 0 then
              if hasMixedPolarity (formula.getD i.val []) = true then ScanKind.none
              else scanKindAt (formula.getD i.val [])
                ((⟨scanMacroCols formula - 1, by omega⟩ :
                  Fin (scanMacroCols formula)).val / 2 - 1)
            else ScanKind.none) =
            (if hasMixedPolarity (formula.getD i.val []) = true then ScanKind.none
              else ScanKind.anchorTrue) := by simp [hpos]
      rw [hif]
      exact get_formulaScanKinds_even_last formula i
    · have hinter := formulaScanKinds_even_interior formula i ⟨jv, hjv⟩ h0 hlast
      rw [if_neg h0, if_neg hlast]
      exact hinter

private theorem getD_mixed_zero (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = true) :
    (clauseScanKinds formula i).getD 0 .none = .anchorFalse := by
  rw [clauseScanKinds_eq_mixed formula i hm]
  simp [getD_cons]

private theorem getD_mixed_positive (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = true) (k : ℕ)
    (hk0 : k ≠ 0) (hk : k < scanMacroCols formula) :
    (clauseScanKinds formula i).getD k .none = .none := by
  rw [clauseScanKinds_eq_mixed formula i hm]
  let A : List ScanKind := [.anchorFalse, .none, .none]
  let B : List ScanKind :=
    List.replicate (2 * (formulaUnarySize formula + 1)) .none
  change (A ++ B).getD k .none = .none
  rw [getD_append]
  by_cases hk3 : k < 3
  · rw [if_pos (by simpa [A] using hk3)]
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl <;> simp [A, getD_cons]
  · rw [if_neg (by simpa [A] using hk3)]
    simp [B]

private theorem getD_nonmixed_zero (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = false) :
    (clauseScanKinds formula i).getD 0 .none = .anchorFalse := by
  rw [clauseScanKinds_eq_nonmixed formula i hm]
  simp [getD_cons]

private theorem getD_nonmixed_last (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = false) :
    (clauseScanKinds formula i).getD (scanMacroCols formula - 1) .none =
      .anchorTrue := by
  rw [clauseScanKinds_eq_nonmixed formula i hm]
  let P := (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
    [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).flatten
  have hpairLen : P.length = 2 * (formulaUnarySize formula + 1) := by
    dsimp [P]
    rw [List.length_flatten]
    have hmap :
        (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
          [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).map List.length =
          List.replicate (formulaUnarySize formula + 1) 2 := by
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        rw [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        rfl
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
    rw [Nat.mul_comm]
    simp
  change (([ScanKind.anchorFalse] : List ScanKind) ++ P ++
    ([ScanKind.none, ScanKind.anchorTrue] : List ScanKind)).getD
      (scanMacroCols formula - 1) .none = ScanKind.anchorTrue
  rw [getD_append]
  have hgePref :
      ¬ scanMacroCols formula - 1 <
        (([ScanKind.anchorFalse] : List ScanKind) ++ P).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hpairLen]
    have hshape := scanMacroCols_shape formula
    omega
  rw [if_neg hgePref]
  have hsub :
      scanMacroCols formula - 1 -
        (([ScanKind.anchorFalse] : List ScanKind) ++ P).length = 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hpairLen]
    have hshape := scanMacroCols_shape formula
    omega
  rw [hsub]
  simp

private theorem getD_nonmixed_interior (formula : Formula ℕ) (i : Fin formula.length)
    (hm : hasMixedPolarity (formula.getD i.val []) = false) (k : ℕ)
    (hk0 : k ≠ 0) (hk : k < scanMacroCols formula - 1) :
    (clauseScanKinds formula i).getD k .none =
      if k % 2 = 0 then
        scanKindAt (formula.getD i.val []) (k / 2 - 1)
      else .none := by
  rw [clauseScanKinds_eq_nonmixed formula i hm]
  let P := (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
    [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).flatten
  have hpairLen : P.length = 2 * (formulaUnarySize formula + 1) := by
    dsimp [P]
    rw [List.length_flatten]
    have hmap :
        (List.ofFn fun j : Fin (formulaUnarySize formula + 1) =>
          [ScanKind.none, scanKindAt (formula.getD i.val []) j.val]).map List.length =
          List.replicate (formulaUnarySize formula + 1) 2 := by
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        rw [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        rfl
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
    rw [Nat.mul_comm]
    simp
  change (([ScanKind.anchorFalse] : List ScanKind) ++ P ++
    ([ScanKind.none, ScanKind.anchorTrue] : List ScanKind)).getD k .none = _
  rw [getD_append]
  by_cases hkpref :
      k < (([ScanKind.anchorFalse] : List ScanKind) ++ P).length
  · rw [if_pos hkpref]
    rw [getD_append]
    have hk1 : ¬ k < 1 := by omega
    have hk1' : ¬ k < ([ScanKind.anchorFalse] : List ScanKind).length := by
      simpa using hk1
    have hkP : k - 1 < P.length := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        hpairLen] at hkpref
      omega
    rw [if_neg hk1']
    rw [show k - ([ScanKind.anchorFalse] : List ScanKind).length = k - 1 by simp]
    change P.getD (k - 1) ScanKind.none = _
    have hget := flatMap_pair_getD (formulaUnarySize formula + 1)
      (fun j => scanKindAt (formula.getD i.val []) j.val) (k - 1) (by
        rw [hpairLen] at hkP
        exact hkP)
    rw [hget]
    by_cases hpar : k % 2 = 0
    · rw [if_pos hpar]
      rw [if_neg (show ¬ (k - 1) % 2 = 0 by omega)]
      change scanKindAt (formula.getD i.val []) ((k - 1) / 2) =
        scanKindAt (formula.getD i.val []) (k / 2 - 1)
      congr 1
      omega
    · rw [if_neg hpar]
      rw [if_pos (show (k - 1) % 2 = 0 by omega)]
  · rw [if_neg hkpref]
    have hge : (([ScanKind.anchorFalse] : List ScanKind) ++ P).length ≤ k :=
      Nat.le_of_not_gt hkpref
    have hsub :
        k - (([ScanKind.anchorFalse] : List ScanKind) ++ P).length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        hpairLen] at hge ⊢
      have hshape := scanMacroCols_shape formula
      omega
    rw [hsub]
    have hpar : ¬ k % 2 = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        hpairLen] at hge
      have hshape := scanMacroCols_shape formula
      omega
    rw [if_neg hpar]
    simp

theorem clauseScanKinds_apply (formula : Formula ℕ) (i : Fin formula.length)
    (j : Fin (scanMacroCols formula)) :
    (clauseScanKinds formula i).getD j.val .none =
      if j.val = 0 then .anchorFalse
      else if j.val = scanMacroCols formula - 1 then
        if hasMixedPolarity (formula.getD i.val []) = true then .none else .anchorTrue
      else if j.val % 2 = 0 then
        if hasMixedPolarity (formula.getD i.val []) = true then .none
        else scanKindAt (formula.getD i.val []) (j.val / 2 - 1)
      else .none := by
  by_cases hm : hasMixedPolarity (formula.getD i.val []) = true
  · by_cases h0 : j.val = 0
    · rw [h0, if_pos rfl]
      exact getD_mixed_zero formula i hm
    · rw [if_neg h0]
      by_cases hlast : j.val = scanMacroCols formula - 1
      · rw [if_pos hlast, if_pos hm]
        exact getD_mixed_positive formula i hm j.val h0 j.isLt
      · rw [if_neg hlast]
        by_cases hpar : j.val % 2 = 0
        · rw [if_pos hpar, if_pos hm]
          exact getD_mixed_positive formula i hm j.val h0 j.isLt
        · rw [if_neg hpar]
          exact getD_mixed_positive formula i hm j.val h0 j.isLt
  · have hm' : hasMixedPolarity (formula.getD i.val []) = false := by
      cases h : hasMixedPolarity (formula.getD i.val []) <;> simp_all
    by_cases h0 : j.val = 0
    · rw [h0, if_pos rfl]
      exact getD_nonmixed_zero formula i hm'
    · rw [if_neg h0]
      by_cases hlast : j.val = scanMacroCols formula - 1
      · have hnot : ¬ hasMixedPolarity (formula.getD i.val []) = true := by
          rw [hm']; decide
        rw [if_pos hlast, if_neg hnot]
        have hj : j.val = scanMacroCols formula - 1 := hlast
        rw [hj]
        exact getD_nonmixed_last formula i hm'
      · have hlt : j.val < scanMacroCols formula - 1 := by
          have hpos : 0 < scanMacroCols formula := by
            unfold scanMacroCols; omega
          omega
        rw [if_neg hlast]
        rw [getD_nonmixed_interior formula i hm' j.val h0 hlt]
        have hnot : ¬ hasMixedPolarity (formula.getD i.val []) = true := by
          rw [hm']; decide
        by_cases hpar : j.val % 2 = 0
        · rw [if_pos hpar, if_pos hpar, if_neg hnot]
        · rw [if_neg hpar, if_neg hpar]

theorem emittedRowKinds_even (formula : Formula ℕ) (i : Fin formula.length) :
    clauseScanKinds formula i =
      List.ofFn fun j : Fin (scanMacroCols formula) =>
        formulaScanKinds formula ⟨2 * i.val, by unfold scanMacroRows; omega⟩ j := by
  apply List.ext_getElem
  · rw [clauseScanKinds_length]
    rw [List.length_ofFn]
  · intro k hk₁ hk₂
    rw [List.getElem_ofFn]
    have hk : k < scanMacroCols formula := by
      rw [List.length_ofFn] at hk₂
      exact hk₂
    have hleft := clauseScanKinds_apply formula i ⟨k, hk⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [clauseScanKinds_length]; exact hk)] at hleft
    simp only [Option.getD_some] at hleft
    rw [hleft]
    exact (formulaScanKinds_even_anchor_or_scan formula i ⟨k, hk⟩).symm


theorem fineCell_flatten_hgap_eq
    (family : ScanBlockFamily) {rows cols : ℕ}
    (kindAt : Fin rows → Fin cols → ScanKind)
    (br : Fin rows) (bc : Fin cols) (cc : ℕ)
    (hcc : cc < 671) (hbr : br.val + 1 < rows) :
    tokenOfCell (fineCell (family.flatten kindAt)
        (672 * br.val + 671) (672 * bc.val + cc)) =
      borderGapToken cc := by
  let lc := cc / 8
  let dc := cc % 8
  let coarseRow := 84 * br.val + 83
  let coarseCol := 84 * bc.val + lc
  let brNext : Fin rows := ⟨br.val + 1, hbr⟩
  have hccEq : cc = 8 * lc + dc := (Nat.div_add_mod cc 8).symm
  have hlc84 : lc < 84 := Nat.div_lt_of_lt_mul (by omega)
  have hlc : lc < scanBlockStride := by simpa [scanBlockStride] using hlc84
  have hRow : coarseRow < scanBlockStride * rows := by
    have hbrSucc : br.val + 1 ≤ rows := by omega
    have h2 : coarseRow < 84 * (br.val + 1) := by dsimp [coarseRow]; omega
    exact lt_of_lt_of_le h2 (by
      simpa [scanBlockStride] using Nat.mul_le_mul_left 84 hbrSucc)
  have hRowNext : coarseRow + 1 < scanBlockStride * rows := by
    have h2 : coarseRow + 1 < 84 * rows := by dsimp [coarseRow]; omega
    simpa [scanBlockStride] using h2
  have hCol : coarseCol < scanBlockStride * cols := by
    have h2 : coarseCol < 84 * cols := by dsimp [coarseCol, lc]; omega
    exact lt_of_lt_of_le h2 (by
      simpa [scanBlockStride] using Nat.mul_le_mul_left 84 (Nat.le_refl cols))
  have hrowEq : 672 * br.val + 671 = 8 * coarseRow + 7 := by
    dsimp [coarseRow]; ring
  have hcolEq : 672 * bc.val + cc = 8 * coarseCol + dc := by
    dsimp [coarseCol]
    rw [hccEq]
    ring
  have hRow7 : (672 * br.val + 671) % 8 = 7 := by
    rw [show 672 * br.val + 671 = 8 * coarseRow + 7 by exact hrowEq,
      Nat.mul_add_mod]
  have hcell : fineCell (family.flatten kindAt)
      (672 * br.val + 671) (672 * bc.val + cc) =
      .clue ⟨gapClueNat (family.flatten kindAt)
        (672 * br.val + 671) (672 * bc.val + cc) % 9,
        Nat.mod_lt _ (by decide)⟩ :=
    fineCell_gap_eq (family.flatten kindAt) _ _
      (by
        have hnot : ¬((672 * br.val + 671) % 8 < 7 ∧
            (672 * bc.val + cc) % 8 < 7) := by
          rw [hRow7]; omega
        exact hnot)
  rw [hcell]
  have hBottomTile :
      (family.flatten kindAt).tile
          ⟨coarseRow, hRow⟩ ⟨coarseCol, hCol⟩ =
        (family.block (kindAt br bc)).grid.tile
          blockBottomRow ⟨lc, hlc⟩ := by
    let lr : Fin scanBlockStride := ⟨83, by decide⟩
    have ht := flat_tile_at_bottom_left family kindAt br bc
      (lr := 83) (lc := lc) (by decide) hlc
      (by simpa [coarseRow] using hRow) hCol
    have hi : (⟨84 * br.val + 83,
        by simpa [coarseRow] using hRow⟩ : Fin (scanBlockStride * rows)) =
        ⟨coarseRow, hRow⟩ := by apply Fin.ext; rfl
    have hj : (⟨84 * bc.val + lc, hCol⟩ :
        Fin (scanBlockStride * cols)) = ⟨coarseCol, hCol⟩ := by
      apply Fin.ext; rfl
    simpa [hi, hj, blockBottomRow, scanBlockLast] using ht
  have hTopTile :
      (family.flatten kindAt).tile
          ⟨coarseRow + 1, hRowNext⟩ ⟨coarseCol, hCol⟩ =
        (family.block (kindAt brNext bc)).grid.tile
          blockTopRow ⟨lc, hlc⟩ := by
    have ht := flat_tile_at_bottom_left family kindAt brNext bc
      (lr := 0) (lc := lc) (by decide) hlc
      (by
        have h2 : 84 * brNext.val < 84 * rows := by
          dsimp [brNext]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        simpa [scanBlockStride] using h2)
      (by
        have h2 : 84 * bc.val + lc < 84 * cols := by dsimp [coarseCol, lc]; omega
        simpa [scanBlockStride] using h2)
    have hi : (⟨84 * brNext.val + 0,
        by
          have h2 : 84 * brNext.val < 84 * rows := by
            dsimp [brNext]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
          simpa [scanBlockStride] using h2⟩ : Fin (scanBlockStride * rows)) =
        ⟨coarseRow + 1, hRowNext⟩ := by
      apply Fin.ext; dsimp [brNext, coarseRow]; ring
    have hj : (⟨84 * bc.val + lc,
        by
          have h2 : 84 * bc.val + lc < 84 * cols := by dsimp [coarseCol, lc]; omega
          simpa [scanBlockStride] using h2⟩ :
        Fin (scanBlockStride * cols)) = ⟨coarseCol, hCol⟩ := by
      apply Fin.ext; rfl
    have ht' : (family.flatten kindAt).tile
        ⟨84 * brNext.val + 0,
          by
            have h2 : 84 * brNext.val < 84 * rows := by
              dsimp [brNext]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            simpa [scanBlockStride] using h2⟩
        ⟨coarseCol, hCol⟩ =
        (family.block (kindAt brNext bc)).grid.tile blockTopRow ⟨lc, hlc⟩ := by
      simpa [hj, blockTopRow] using ht
    rw [← hi]
    exact ht'
  rcases (family.block (kindAt br bc)).outer_ports_only with
    ⟨_, _, hBottomCenter, _, _, hBottomEdge, _, _⟩
  rcases (family.block (kindAt brNext bc)).outer_ports_only with
    ⟨hTopCenter, _, _, _, hTopEdge, _, _, _⟩
  have hdec : decide ((⟨lc, hlc⟩ : Fin scanBlockStride) = blockMidCol) =
      decide (lc = scanBlockMid) := by
    by_cases h : lc = scanBlockMid
    · have hx : (⟨lc, hlc⟩ : Fin scanBlockStride) = blockMidCol := by
        apply Fin.ext; simpa [blockMidCol] using h
      rw [hx]; simp [h]
    · have hx : (⟨lc, hlc⟩ : Fin scanBlockStride) ≠ blockMidCol := by
        intro heq; apply h; exact congrArg Fin.val heq
      rw [decide_eq_false hx, decide_eq_false h]
  have hBottomActive :
      ((family.flatten kindAt).tile
          ⟨coarseRow, hRow⟩ ⟨coarseCol, hCol⟩).active .bottom =
        decide (lc = scanBlockMid) := by
    rw [hBottomTile, hBottomEdge ⟨lc, hlc⟩, hdec]
    by_cases h : lc = scanBlockMid
    · simp only [h, decide_true, Bool.true_and]
      exact hBottomCenter
    · simp only [h, decide_false, Bool.false_and]
  have hTopActive :
      ((family.flatten kindAt).tile
          ⟨coarseRow + 1, hRowNext⟩ ⟨coarseCol, hCol⟩).active .top =
        decide (lc = scanBlockMid) := by
    rw [hTopTile, hTopEdge ⟨lc, hlc⟩, hdec]
    by_cases h : lc = scanBlockMid
    · simp only [h, decide_true, Bool.true_and]
      exact hTopCenter
    · simp only [h, decide_false, Bool.false_and]
  have hclue : gapClueNat (family.flatten kindAt)
      (8 * coarseRow + 7) (8 * coarseCol + dc) = borderGapClue cc := by
    by_cases hdc7 : dc = 7
    · have hmodc : (8 * coarseCol + dc) % 8 = 7 := by
        rw [hdc7, Nat.mul_add_mod]
      have hmodr : (8 * coarseRow + 7) % 8 = 7 := Nat.mul_add_mod 8 coarseRow 7
      have hleft : gapClueNat (family.flatten kindAt)
          (8 * coarseRow + 7) (8 * coarseCol + dc) = 4 := by
        unfold gapClueNat
        simp [hmodr, hmodc]
      rw [hleft]
      unfold borderGapClue
      have hmod : cc % 8 = 7 := by simpa [dc] using hdc7
      simp [hmod]
    · have hdcLt : dc < 7 := by
        have h8 : dc < 8 := Nat.mod_lt cc (by decide)
        omega
      rw [gapClueNat_hgap (family.flatten kindAt)
        (i := coarseRow) (j := coarseCol) (lc := dc)
        hRowNext hCol hdcLt]
      simp only [hBottomActive, hTopActive]
      unfold borderGapClue
      have hglue : gluePairValue (decide (lc = scanBlockMid))
          (decide (lc = scanBlockMid)) =
          if lc = scanBlockMid then 5 else 6 := by
        by_cases h : lc = scanBlockMid <;> simp [h, gluePairValue]
      rw [hglue]
      have hmod : cc % 8 = dc := rfl
      have hdiv : cc / 8 = lc := rfl
      interval_cases dc <;> simp [hmod, hdiv, scanBlockMid, hdc7]
  have hrowEq' : 672 * br.val + 671 = 8 * coarseRow + 7 := hrowEq
  have hcolEq' : 672 * bc.val + cc = 8 * coarseCol + dc := hcolEq
  change tokenOfCell (.clue ⟨gapClueNat (family.flatten kindAt)
      (672 * br.val + 671) (672 * bc.val + cc) % 9, _⟩) =
    borderGapToken cc
  rw [hrowEq', hcolEq', hclue]
  unfold tokenOfCell borderGapToken
  simp only [MinesweeperStatement.Token.clue.injEq]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (borderGapClue cc).isLt


/-- A deliberately loose quartic polynomial upper bound for the formula-level
cell emitter and its final cleanup. -/
noncomputable def concreteCellEmitterBound : Polynomial ℕ :=
  Polynomial.C 1000000000 * (Polynomial.X + 1) ^ 4

private theorem loopSteps_le_const (c : ℕ → ℕ) (m B : ℕ)
    (hc : ∀ i < m, c i ≤ B) :
    loopSteps c m ≤ (m + 1) * (B + 1) := by
  rw [loopSteps_eq_sum]
  have hsum :
      ((List.range m).map fun i => c i + 1).sum ≤
        ((List.range m).map fun _ : ℕ => B + 1).sum := by
    apply List.sum_le_sum
    intro i hi
    have hi' : i < m := List.mem_range.mp hi
    have := hc i hi'
    omega
  calc
    ((List.range m).map fun i => c i + 1).sum + 1
        ≤ ((List.range m).map fun _ : ℕ => B + 1).sum + 1 := by omega
    _ = m * (B + 1) + 1 := by simp
    _ ≤ (m + 1) * (B + 1) := by nlinarith

private theorem parseClauseCost_le_source
    (clause : Clause ℕ) (N : ℕ)
    (hlen : clause.length ≤ N)
    (hvars : ∀ literal ∈ clause, literalVar literal < N) :
    parseClauseCost clause ≤ 6 * (N + 1) * (N + 1) := by
  rw [parseClauseCost_eq_sum]
  have hsum :
      (clause.map fun literal => 5 * literalVar literal + 6).sum ≤
        clause.length * (5 * N + 6) := by
    induction clause with
    | nil => simp
    | cons lit rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hlit : literalVar lit < N := hvars lit (by simp)
        have hlen' : rest.length + 1 ≤ N := by simpa using hlen
        have hrestLen : rest.length ≤ N := by omega
        have hrestVars : ∀ x ∈ rest, literalVar x < N := by
          intro x hx
          exact hvars x (by simp [hx])
        have hrest := ih hrestLen hrestVars
        nlinarith
  nlinarith [Nat.zero_le N, hlen, hsum]

private theorem flatMap_bitMixedMarker_length_le
    (bs : List WorkSymbol) :
    (bs.flatMap bitMixedMarker).length ≤ bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have hb : (bitMixedMarker b).length ≤ 1 := by
        cases b <;> simp [bitMixedMarker]
        all_goals (split <;> simp)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

private theorem mixedMarker_length_le_source (width : ℕ) (clause : Clause ℕ) :
    ((bitsOfClause width clause).flatMap bitMixedMarker).length ≤ width := by
  simpa [bitsOfClause_length] using flatMap_bitMixedMarker_length_le
    (bitsOfClause width clause)

private theorem clause_length_le_encodeClause_length (clause : Clause ℕ) :
    clause.length ≤ (encodeClause clause).length := by
  induction clause with
  | nil => simp [encodeClause]
  | cons literal rest ih =>
      have hpos : 1 ≤ (encodeLiteral literal).length := by
        cases literal <;> simp [encodeLiteral]
      simp only [encodeClause, List.flatMap_cons, List.length_append,
        List.length_cons] at ih ⊢
      omega

private theorem formula_length_le_N (formula : Formula ℕ) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    formula.length ≤ N := by
  have h1 := formula_length_le_unarySize formula
  simpa [formulaUnarySize] using le_trans h1 hN

private theorem formulaUnarySize_le_N (formula : Formula ℕ) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    formulaUnarySize formula ≤ N := by
  simpa [formulaUnarySize] using hN

private theorem scanMacroCols_bound (formula : Formula ℕ) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    scanMacroCols formula ≤ 2 * (N + 1) + 3 := by
  unfold scanMacroCols
  have hu := formulaUnarySize_le_N formula N hN
  omega

private theorem clausePanelCost_le_source
    (family : ScanBlockFamily) (formula : Formula ℕ)
    (i : Fin formula.length) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    clausePanelCost family formula i ≤ 400000 * (N + 1) ^ 2 := by
  let w := scanMacroCols formula
  let width := formulaUnarySize formula + 1
  let clause := formula[i.val]
  let bs := bitsOfClause width clause
  have hmem : clause ∈ formula := List.getElem_mem i.isLt
  have hw : w ≤ 2 * (N + 1) + 3 := by
    simpa [w] using scanMacroCols_bound formula N hN
  have hwidth : width ≤ N + 1 := by
    have hu := formulaUnarySize_le_N formula N hN
    omega
  have hclauseLen : clause.length ≤ N + 1 := by
    have hle := encodeClause_length_le_encode hmem
    have hcl := clause_length_le_encodeClause_length clause
    omega
  have hparse0 : parseClauseCost clause ≤ 6 * (N + 2) * (N + 2) := by
    have hp := parseClauseCost_le_source clause (N + 1) hclauseLen
      (fun literal hlit => by
        have hv := literalVar_lt_unarySize hmem hlit
        have hu := formulaUnarySize_le_N formula N hN
        omega)
    have hN1 : N + 1 + 1 = N + 2 := by omega
    simpa [hN1] using hp
  have hparse : parseClauseCost clause ≤ 24 * (N + 1) ^ 2 := by
    have hN0 : 0 ≤ N := Nat.zero_le N
    nlinarith
  have hmixed : (bs.flatMap bitMixedMarker).length ≤ width := by
    simpa [bs] using mixedMarker_length_le_source width clause
  have hN0 : 0 ≤ N := Nat.zero_le N
  have hNpos : 1 ≤ N + 1 := by omega
  have hw2 : w ≤ 5 * (N + 1) := by omega
  have hrow : loopSteps (fun _ : ℕ => 7 * w + 5) blockFineExtent + 1 ≤
      70000 * (N + 1) ^ 2 := by
    have hl := loopSteps_le_const (fun _ : ℕ => 7 * w + 5) blockFineExtent
      (7 * w + 5) (fun _ _ => le_rfl)
    have hB : 7 * w + 5 + 1 ≤ 50 * (N + 1) := by omega
    have hprod : (blockFineExtent + 1) * (7 * w + 5 + 1) ≤
        (blockFineExtent + 1) * (50 * (N + 1)) :=
      Nat.mul_le_mul_left (blockFineExtent + 1) hB
    have hbf : blockFineExtent + 1 = 672 := by rfl
    rw [hbf] at hprod
    nlinarith
  let S := (N + 1) ^ 2
  have hS1 : 1 ≤ S := by
    have hpos : 1 ≤ N + 1 := by omega
    exact Nat.one_le_pow 2 _ hpos
  have hA1 : N + 1 ≤ S := by
    have hpos : 1 ≤ N + 1 := by omega
    have h := pow_le_pow_right₀ hpos (by norm_num : 1 ≤ 2)
    simpa [S] using h
  have hgap : 7 * w + 4 ≤ 50 * S := by
    have h : 7 * w + 4 ≤ 50 * (N + 1) := by omega
    omega
  have hdrain : 2 * w + 1 ≤ 20 * S := by
    have h : 2 * w + 1 ≤ 20 * (N + 1) := by omega
    omega
  have hbuild : 7 * width + 4 ≤ 20 * S := by
    have h : 7 * width + 4 ≤ 20 * (N + 1) := by omega
    omega
  have htrail :
      (if i.val + 1 < formula.length then 7 * w + 5 else 2) ≤
        50 * S := by
    split_ifs
    · have h : 7 * w + 5 ≤ 50 * (N + 1) := by omega
      omega
    · have h : 2 ≤ 50 * (N + 1) := by omega
      omega
  have hprep :
      (if hasMixedPolarity clause = true then
        24 * width + parseClauseCost clause + 18 +
          2 * (bs.flatMap bitMixedMarker).length
      else
        13 * width + parseClauseCost clause + 9) ≤
        80000 * S := by
    split_ifs
    · have hw' : width ≤ S := by omega
      have hpar' : parseClauseCost clause ≤ 24 * S := by simpa [S] using hparse
      have hmb' : 2 * (bs.flatMap bitMixedMarker).length ≤ 2 * width := by omega
      have hwS : 24 * width + parseClauseCost clause + 18 +
          2 * (bs.flatMap bitMixedMarker).length ≤ 80000 * S := by omega
      exact hwS
    · have hpar' : parseClauseCost clause ≤ 24 * S := by simpa [S] using hparse
      have hw' : width ≤ S := by omega
      omega
  unfold clausePanelCost
  dsimp [w, width, clause, bs, S] at *
  omega

private theorem loop_bound_source
    (family : ScanBlockFamily) (formula : Formula ℕ) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    loopSteps (fun i : ℕ =>
      if h : i < formula.length then
        clausePanelCost family formula ⟨i, h⟩
      else 0) formula.length ≤
      800000 * (N + 1) ^ 3 := by
  have hlen := formula_length_le_N formula N hN
  have hl := loopSteps_le_const
    (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0)
    formula.length (400000 * (N + 1) ^ 2) (by
      intro i hi
      rw [dif_pos hi]
      exact clausePanelCost_le_source family formula ⟨i, hi⟩ N hN)
  have hlen' : formula.length + 1 ≤ N + 1 := by omega
  have hNpos : 1 ≤ N + 1 := by omega
  have hbound : (N + 1) * (400000 * (N + 1) ^ 2 + 1) ≤
      800000 * (N + 1) ^ 3 := by
    have hA : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := by
      simpa using pow_le_pow_right₀ hNpos (by norm_num : 2 ≤ 3)
    have hcoef : 1 ≤ (N + 1) * (N + 1) := by
      have hsq : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 _ hNpos
      simpa [pow_two] using hsq
    have hmul : (N + 1) * (400000 * (N + 1) ^ 2 + 1) =
        400000 * (N + 1) ^ 3 + (N + 1) := by ring
    rw [hmul]
    have hterm : N + 1 ≤ 400000 * (N + 1) ^ 3 := by
      have hN3 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 _ hNpos
      nlinarith
    omega
  exact le_trans hl (le_trans (Nat.mul_le_mul_right _ hlen') hbound)

private theorem cleanup_cost_le_source (formula : Formula ℕ) (N : ℕ)
    (hN : (encode formula).length ≤ N) :
    formulaCleanupCost formula ≤ 1000000 * (N + 1) := by
  have hlen := formula_length_le_N formula N hN
  have hu := formulaUnarySize_le_N formula N hN
  unfold formulaCleanupCost
  omega

/-- The exact formula-level cell-emitter polynomial step bound. -/
theorem concreteCellEmitterBound_bound
    (family : ScanBlockFamily) (formula : Formula ℕ) :
    (loopSteps (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0) formula.length +
      formulaCleanupCost formula) ≤
      concreteCellEmitterBound.eval (LeanNPHardness.CNF.Unary.encode formula).length := by
  unfold concreteCellEmitterBound
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hloop := loop_bound_source family formula
    (LeanNPHardness.CNF.Unary.encode formula).length le_rfl
  have hclean := cleanup_cost_le_source formula
    (LeanNPHardness.CNF.Unary.encode formula).length le_rfl
  let N := (LeanNPHardness.CNF.Unary.encode formula).length
  let A := N + 1
  have hA : 1 ≤ A := by omega
  have hA3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ hA (by norm_num : 3 ≤ 4)
  have hA1 : A ≤ A ^ 4 := by
    simpa using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 4)
  have hA4 : 0 ≤ A ^ 4 := by positivity
  have hsum : loopSteps (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0) formula.length +
      formulaCleanupCost formula ≤ 801000000 * A ^ 4 := by
    have hloopA : loopSteps (fun i : ℕ => if h : i < formula.length then
        clausePanelCost family formula ⟨i, h⟩ else 0) formula.length ≤
        800000 * A ^ 3 := by
      simpa [A, N] using hloop
    have hloop' : 800000 * A ^ 3 ≤ 800000000 * A ^ 4 := by
      have hmul : 800000 * A ^ 3 ≤ 800000000 * A ^ 3 :=
        Nat.mul_le_mul_right _ (by norm_num : 800000 ≤ 800000000)
      have hmul2 : 800000000 * A ^ 3 ≤ 800000000 * A ^ 4 :=
        Nat.mul_le_mul_left 800000000 hA3
      exact le_trans hmul hmul2
    have hloop'' : loopSteps (fun i : ℕ => if h : i < formula.length then
        clausePanelCost family formula ⟨i, h⟩ else 0) formula.length ≤
        800000000 * A ^ 4 := le_trans hloopA hloop'
    have hclean' : 1000000 * A ≤ 1000000 * A ^ 4 :=
      Nat.mul_le_mul_left 1000000 hA1
    have hclean'' : formulaCleanupCost formula ≤ 1000000 * A ^ 4 :=
      le_trans hclean hclean'
    have hadd := Nat.add_le_add hloop'' hclean''
    have hcoef : 800000000 * A ^ 4 + 1000000 * A ^ 4 ≤
        801000000 * A ^ 4 := by
      rw [← Nat.add_mul]
    exact le_trans hadd hcoef
  have hscalar : 801000000 * A ^ 4 ≤ 1000000000 * A ^ 4 :=
    Nat.mul_le_mul_right _ (by norm_num : 801000000 ≤ 1000000000)
  have hfinal : loopSteps (fun i : ℕ => if h : i < formula.length then
      clausePanelCost family formula ⟨i, h⟩ else 0) formula.length +
      formulaCleanupCost formula ≤
      1000000000 * ((LeanNPHardness.CNF.Unary.encode formula).length + 1) ^ 4 := by
    simpa [A, N] using le_trans hsum hscalar
  exact hfinal


end MinesweeperReductionMachine
