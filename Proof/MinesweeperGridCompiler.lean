import Proof.MinesweeperGridGadgets
import Proof.LeanNPHardness.UnaryCNF
import Proof.LeanNPHardness.CNFCertificate
import Mathlib.Tactic.Linarith

/-!
# Formula-to-coarse-grid compilation

This file fixes the polynomial-size planar layout used for the CNF reduction.
Variables occupy vertical columns and each clause owns one horizontal scan row.
At the intersection of clause `i` and variable column `j`, the local macro
relation passes the vertical variable bit through unchanged and updates the
clause state by

`state(i, j+1) = state(i, j) || literal(i, j, xⱼ)`.

All rows start with `false`; a clause is accepted exactly when its final state
is `true`.  This scan grid is manifestly planar (there are no crossings), has
`formula.length × (unary encoding length + 1)` intersections, and its
satisfiability is proved equivalent to `Formula.Satisfiable`.

`formulaGrid` is the concrete primitive-`Tile` rectangle with the reserved
macro dimensions and placeholder empty blocks.  The only remaining layout step
is replacing each `scanUpdate` macro block by its fixed primitive-tile
realization and composing the local boundary relations.
-/

namespace MinesweeperGrid

open LeanNPHardness
open LeanNPHardness.CNF

/-- Total number of unary encoding symbols of a CNF formula. -/
def formulaUnarySize (formula : Formula ℕ) : Nat :=
  (CNF.Unary.encode formula).length

/-- The variable of a literal. -/
abbrev literalVar (literal : Literal ℕ) : Nat := Literal.var literal

/-- Whether a clause contains a positive occurrence of variable `j`. -/
def hasPositiveAt (clause : Clause ℕ) (j : Nat) : Bool :=
  clause.any fun literal =>
    decide (literalVar literal = j) &&
      match literal with
      | .positive _ => true
      | .negative _ => false

/-- Whether a clause contains a negative occurrence of variable `j`. -/
def hasNegativeAt (clause : Clause ℕ) (j : Nat) : Bool :=
  clause.any fun literal =>
    decide (literalVar literal = j) &&
      match literal with
      | .positive _ => false
      | .negative _ => true

/-- Whether a clause contains both polarities of some variable.  Such a clause
is a tautology and imposes no scan-row acceptance condition. -/
def hasMixedPolarity (clause : Clause ℕ) : Bool :=
  clause.any fun literal =>
    match literal with
    | .positive v => hasNegativeAt clause v
    | .negative v => hasPositiveAt clause v

theorem exists_negative_of_hasNegativeAt {clause : Clause ℕ} {j : Nat}
    (h : hasNegativeAt clause j = true) :
    ∃ v, Literal.negative v ∈ clause ∧ v = j := by
  unfold hasNegativeAt at h
  rw [List.any_eq_true] at h
  obtain ⟨literal, hmem, hlit⟩ := h
  cases literal with
  | positive v => simp at hlit
  | negative v =>
      simp only [literalVar, Literal.var, Bool.and_eq_true, decide_eq_true_eq] at hlit
      exact ⟨v, hmem, of_decide_eq_true hlit.1⟩

theorem exists_positive_of_hasPositiveAt {clause : Clause ℕ} {j : Nat}
    (h : hasPositiveAt clause j = true) :
    ∃ v, Literal.positive v ∈ clause ∧ v = j := by
  unfold hasPositiveAt at h
  rw [List.any_eq_true] at h
  obtain ⟨literal, hmem, hlit⟩ := h
  cases literal with
  | positive v =>
      simp only [literalVar, Literal.var, Bool.and_eq_true, decide_eq_true_eq] at hlit
      exact ⟨v, hmem, of_decide_eq_true hlit.1⟩
  | negative v => simp at hlit

theorem mixed_clause_eval_true {clause : Clause ℕ} (h : hasMixedPolarity clause = true)
    (assignment : Nat → Bool) : clause.eval assignment = true := by
  unfold hasMixedPolarity at h
  rw [List.any_eq_true] at h
  obtain ⟨literal, hmem, hlit⟩ := h
  rw [Clause.eval_eq_true]
  cases literal with
  | positive v =>
      obtain ⟨w, hnegmem, hw⟩ := exists_negative_of_hasNegativeAt hlit
      subst w
      cases hv : assignment v
      · refine ⟨Literal.negative v, hnegmem, ?_⟩
        simp [Literal.Satisfied, hv]
      · refine ⟨Literal.positive v, hmem, ?_⟩
        simp [Literal.Satisfied, hv]
  | negative v =>
      obtain ⟨w, hposmem, hw⟩ := exists_positive_of_hasPositiveAt hlit
      subst w
      cases hv : assignment v
      · refine ⟨Literal.negative v, hmem, ?_⟩
        simp [Literal.Satisfied, hv]
      · refine ⟨Literal.positive v, hposmem, ?_⟩
        simp [Literal.Satisfied, hv]

theorem encodeLiteral_length (literal : Literal ℕ) :
    (CNF.Unary.encodeLiteral literal).length = literalVar literal + 1 := by
  cases literal <;> simp [CNF.Unary.encodeLiteral, literalVar, Literal.var]

theorem encodeLiteral_length_le_encodeClause {literal : Literal ℕ}
    {clause : Clause ℕ} (h : literal ∈ clause) :
    (CNF.Unary.encodeLiteral literal).length ≤
      (CNF.Unary.encodeClause clause).length := by
  induction clause with
  | nil => cases h
  | cons first rest ih =>
      rcases List.mem_cons.mp h with rfl | hrest
      · simp [CNF.Unary.encodeClause, List.flatMap_cons]
      · have hle := ih hrest
        simp only [CNF.Unary.encodeClause, List.flatMap_cons, List.append_assoc,
          List.length_append, List.length_cons] at hle ⊢
        omega

theorem encodeClause_length_le_encode {clause : Clause ℕ} {formula : Formula ℕ}
    (h : clause ∈ formula) :
    (CNF.Unary.encodeClause clause).length ≤
      (CNF.Unary.encode formula).length := by
  induction formula with
  | nil => cases h
  | cons first rest ih =>
      rcases List.mem_cons.mp h with rfl | hrest
      · simp [CNF.Unary.encode, List.flatMap_cons]
      · have hle := ih hrest
        simp only [CNF.Unary.encode, List.flatMap_cons, List.append_assoc,
          List.length_append, List.length_cons] at hle ⊢
        omega

theorem literalVar_lt_unarySize {formula : Formula ℕ} {clause : Clause ℕ}
    {literal : Literal ℕ} (hcl : clause ∈ formula) (hlit : literal ∈ clause) :
    literalVar literal < formulaUnarySize formula := by
  have h1 := encodeLiteral_length_le_encodeClause hlit
  have h2 := encodeClause_length_le_encode hcl
  have h3 := encodeLiteral_length literal
  unfold formulaUnarySize
  omega

theorem formula_length_le_unarySize (formula : Formula ℕ) :
    formula.length ≤ formulaUnarySize formula := by
  induction formula with
  | nil => simp [formulaUnarySize, CNF.Unary.encode]
  | cons clause rest ih =>
      have hpos : 0 < (CNF.Unary.encodeClause clause).length := by
        simp [CNF.Unary.encodeClause]
      simp only [List.length_cons, formulaUnarySize, CNF.Unary.encode,
        List.flatMap_cons, List.length_append] at ih ⊢
      omega

/-- Evaluate all literals on column `j` of one clause under assignment `a`. -/
def columnEval (clause : Clause ℕ) (j : Nat) (a : Nat → Bool) : Bool :=
  clause.any fun literal =>
    decide (literalVar literal = j) && literal.eval a

theorem list_any_or (l : List α) (p q : α → Bool) :
    l.any (fun x => p x || q x) = (l.any p || l.any q) := by
  cases hp : l.any p with
  | true =>
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp hp
      simp only [Bool.true_or]
      rw [List.any_eq_true]
      exact ⟨x, hx, by simp [hpx]⟩
  | false =>
      cases hq : l.any q with
      | true =>
          obtain ⟨x, hx, hqx⟩ := List.any_eq_true.mp hq
          simp only [Bool.false_or, Bool.true_or]
          rw [List.any_eq_true]
          exact ⟨x, hx, by simp [hqx]⟩
      | false =>
          simp only [Bool.false_or]
          rw [List.any_eq_false] at hp hq
          rw [List.any_eq_false]
          intro x hx
          have hpx : p x = false := by
            cases h : p x <;> simp_all
          have hqx : q x = false := by
            cases h : q x <;> simp_all
          simp [hpx, hqx]

theorem clause_eval_eq_any_range (clause : Clause ℕ) (a : Nat → Bool) (bound : Nat)
    (h : ∀ literal ∈ clause, literalVar literal < bound) :
    (List.range bound).any (fun j => columnEval clause j a) = clause.eval a := by
  induction clause with
  | nil =>
      simp [columnEval, Clause.eval]
  | cons literal rest ih =>
      have hlit : literalVar literal < bound := h literal (by simp)
      have hrest : ∀ l ∈ rest, literalVar l < bound := by
        intro l hl
        exact h l (by simp [hl])
      have hdist :
          (List.range bound).any (fun j => columnEval (literal :: rest) j a) =
            (List.range bound).any
              (fun j => (decide (literalVar literal = j) && literal.eval a) ||
                columnEval rest j a) := by
        apply List.any_congr rfl
        intro j
        simp only [columnEval, List.any_cons]
      rw [hdist]
      rw [list_any_or, ih hrest]
      have hsingle :
          (List.range bound).any
              (fun j => decide (literalVar literal = j) && literal.eval a) =
            literal.eval a := by
        cases hv : literal.eval a with
        | false => simp [hv]
        | true =>
          rw [List.any_eq_true]
          refine ⟨literalVar literal, List.mem_range.mpr hlit, ?_⟩
          simp [hv]
      rw [hsingle]
      simp [Clause.eval]

theorem getD_mem_of_lt {α : Type} (l : List α) {i : Nat} (hi : i < l.length)
    (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi

/-- A macro tile in the planar clause-scan grid. -/
inductive ScanTile
  | scanUpdate
  deriving DecidableEq, Repr

/-- A rectangular grid of abstract scan cells. -/
structure ScanGrid (rows cols : Nat) where
  tile : Fin rows → Fin cols → ScanTile

/-- The planar scan layout of a CNF formula: one row per clause and one column
per possible variable index plus a final identity column. -/
def formulaScanGrid (formula : Formula ℕ) :
    ScanGrid formula.length (formulaUnarySize formula + 1) where
  tile := fun _ _ => .scanUpdate

/-- Boundary column assignment and internal row states of a scan grid. -/
structure ScanWitness (formula : Formula ℕ) where
  vars : Fin (formulaUnarySize formula + 1) → Bool
  state : (i : Fin formula.length) →
    Fin (formulaUnarySize formula + 2) → Bool

namespace ScanWitness

variable {formula : Formula ℕ}

/-- Extend a finite column assignment to all natural variables. -/
def assign (w : ScanWitness formula) : Nat → Bool :=
  fun v =>
    if h : v < formulaUnarySize formula + 1 then w.vars ⟨v, h⟩ else false

/-- The scan update recurrence for a cell in row `i` and column `j`. -/
def UpdateHolds (w : ScanWitness formula) (i : Fin formula.length)
    (j : Fin (formulaUnarySize formula + 1)) : Prop :=
  w.state i ⟨j.val + 1, by omega⟩ =
    (w.state i ⟨j.val, by omega⟩ ||
      columnEval (formula.getD i.val []) j.val w.assign)

/-- All clause rows start at `false`, apply every column update, and end at
`true`. -/
def Holds (w : ScanWitness formula) : Prop :=
  ∀ i : Fin formula.length,
    w.state i ⟨0, by omega⟩ = false ∧
    (hasMixedPolarity (formula.getD i.val []) = true ∨
      (w.state i ⟨formulaUnarySize formula + 1, by omega⟩ = true ∧
        ∀ j : Fin (formulaUnarySize formula + 1), w.UpdateHolds i j))

theorem state_eq_any_range (w : ScanWitness formula) (i : Fin formula.length)
    (h0 : w.state i ⟨0, by omega⟩ = false)
    (hupd : ∀ j : Fin (formulaUnarySize formula + 1), w.UpdateHolds i j) :
    ∀ k (hk : k ≤ formulaUnarySize formula + 1),
      w.state i ⟨k, by omega⟩ =
        (List.range k).any
          (fun j => columnEval (formula.getD i.val []) j w.assign) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact h0
  | succ k ih =>
      intro hk
      have hkprev : k ≤ formulaUnarySize formula + 1 := by omega
      have hrec := hupd (⟨k, by omega⟩ : Fin (formulaUnarySize formula + 1))
      have hstep : w.state i ⟨k + 1, by omega⟩ =
          (w.state i ⟨k, by omega⟩ ||
            columnEval (formula.getD i.val []) k w.assign) := by
        simpa [UpdateHolds] using hrec
      rw [hstep, ih hkprev]
      rw [List.range_succ, List.any_append]
      simp

/-- Build a scan witness from an ordinary CNF assignment. -/
def ofAssignment (formula : Formula ℕ) (a : Nat → Bool) : ScanWitness formula where
  vars := fun j => a j.val
  state := fun i k =>
    (List.range k.val).any
      (fun j => columnEval (formula.getD i.val []) j
        (fun v => if h : v < formulaUnarySize formula + 1 then a v else false))

theorem assign_ofAssignment (formula : Formula ℕ) (a : Nat → Bool) :
    (ofAssignment formula a).assign =
      fun v => if h : v < formulaUnarySize formula + 1 then a v else false := by
  funext v
  simp only [assign, ofAssignment]

theorem all_literal_vars_lt {formula : Formula ℕ} {clause : Clause ℕ}
    (hcl : clause ∈ formula) :
    ∀ literal ∈ clause, literalVar literal < formulaUnarySize formula + 1 := by
  intro literal hlit
  have := literalVar_lt_unarySize hcl hlit
  omega

theorem holds_ofAssignment (formula : Formula ℕ) (a : Nat → Bool)
    (ha : formula.eval a = true) :
    (ofAssignment formula a).Holds := by
  intro i
  have hmem : formula.getD i.val [] ∈ formula := by
    have hi : i.val < formula.length := i.isLt
    exact getD_mem_of_lt formula hi []
  have hvars := all_literal_vars_lt hmem
  let aExt : Nat → Bool :=
    fun v => if h : v < formulaUnarySize formula + 1 then a v else false
  have hassign : (ofAssignment formula a).assign = aExt :=
    assign_ofAssignment formula a
  have hget : formula.getD i.val [] = formula[i.val] :=
    List.getD_eq_getElem formula [] i.isLt
  have hmemEval : (formula.getD i.val []).eval a = true := by
    rw [hget]
    exact (List.all_eq_true.mp ha) formula[i.val] (List.getElem_mem i.isLt)
  have heq : (formula.getD i.val []).eval aExt =
      (formula.getD i.val []).eval a := by
    apply Clause.eval_congr
    intro v hv
    rw [Clause.vars, List.mem_map] at hv
    obtain ⟨literal, hlit, rfl⟩ := hv
    have hvlt : literal.var < formulaUnarySize formula + 1 := hvars literal hlit
    simp [aExt, hvlt]
  refine ⟨?_, ?_⟩
  · simp [ofAssignment]
  · apply Or.inr
    constructor
    · simp only [ofAssignment]
      have hclause := clause_eval_eq_any_range (formula.getD i.val [])
        aExt (formulaUnarySize formula + 1) hvars
      rw [hclause, heq]
      exact hmemEval
    · intro j
      change (List.range (j.val + 1)).any
          (fun k => columnEval (formula.getD i.val []) k (ofAssignment formula a).assign) =
        ((List.range j.val).any
            (fun k => columnEval (formula.getD i.val []) k (ofAssignment formula a).assign) ||
          columnEval (formula.getD i.val []) j.val (ofAssignment formula a).assign)
      rw [List.range_succ, List.any_append]
      simp

end ScanWitness

/-- Satisfiability of the planar scan-grid macro layout. -/
def FormulaScanSatisfiable (formula : Formula ℕ) : Prop :=
  ∃ w : ScanWitness formula, w.Holds

/-- The planar scan-grid compiler preserves CNF satisfiability. -/
theorem formulaScan_satisfiable_iff (formula : Formula ℕ) :
    FormulaScanSatisfiable formula ↔ formula.Satisfiable := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.assign, (Formula.eval_eq_true w.assign formula).1 ?_⟩
    rw [Formula.eval]
    apply List.all_eq_true.mpr
    intro clause hcl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcl
    let i : Fin formula.length := ⟨idx, hidx⟩
    have hget : formula.getD idx [] = formula[idx]'hidx := by
      exact List.getD_eq_getElem formula [] hidx
    have hvars : ∀ literal ∈ formula[idx]'hidx,
        literalVar literal < formulaUnarySize formula + 1 :=
      ScanWitness.all_literal_vars_lt (List.getElem_mem hidx)
    have hclause := clause_eval_eq_any_range (formula[idx]'hidx) w.assign
      (formulaUnarySize formula + 1) hvars
    rcases (hw i).2 with hmixed | ⟨hfin, hupd⟩
    · rw [hget] at hmixed
      exact mixed_clause_eval_true hmixed w.assign
    · have hstate := ScanWitness.state_eq_any_range w i (hw i).1 hupd
        (formulaUnarySize formula + 1) (by omega)
      rw [hstate] at hfin
      rw [hget] at hfin
      rw [← hclause, hfin]
  · rintro ⟨a, ha⟩
    have heval : formula.eval a = true := (Formula.eval_eq_true a formula).2 ha
    exact ⟨ScanWitness.ofAssignment formula a,
      ScanWitness.holds_ofAssignment formula a heval⟩

/-- Named form of the compiler correctness theorem for `formulaScanGrid`. -/
theorem formulaScanGrid_satisfiable_iff (formula : Formula ℕ) :
    FormulaScanSatisfiable formula ↔ formula.Satisfiable :=
  formulaScan_satisfiable_iff formula

/-- Fixed stride of one scan-macro realization block in primitive tiles. -/
def formulaGridStride : Nat := 128

/-- Reserved primitive-grid height of the formula compiler. -/
def formulaGridRows (formula : Formula ℕ) : Nat :=
  formulaGridStride * (formula.length + 1)

/-- Reserved primitive-grid width of the formula compiler. -/
def formulaGridCols (formula : Formula ℕ) : Nat :=
  formulaGridStride * (formulaUnarySize formula + 2)

/-- Concrete rectangular primitive-tile grid for a formula.  The dimensions
already reserve one fixed-size block for every scan cell; blocks are currently
filled with `empty` until the fixed scan-cell macro is substituted. -/
def formulaGrid (formula : Formula ℕ) :
    Grid (formulaGridRows formula) (formulaGridCols formula) where
  tile := fun _ _ => .empty

/-- The all-inactive assignment satisfies the placeholder primitive grid. -/
theorem formulaGrid_satisfiable (formula : Formula ℕ) :
    (formulaGrid formula).Satisfiable := by
  refine ⟨fun _ _ => { top := false, right := false, bottom := false, left := false }, ?_⟩
  simp [Grid.Satisfies, Grid.LocalOK, Grid.GapsOK, Grid.HGapOK, Grid.VGapOK,
    formulaGrid, Tile.rel, Tile.active]

theorem formulaGrid_rows_le (formula : Formula ℕ) :
    formulaGridRows formula ≤ 128 * (formulaUnarySize formula + 1) := by
  have hlen := formula_length_le_unarySize formula
  unfold formulaGridRows formulaGridStride
  omega

theorem formulaGrid_cols_eq (formula : Formula ℕ) :
    formulaGridCols formula = 128 * (formulaUnarySize formula + 2) := rfl

/-- Explicit quadratic bound in the unary input size. -/
theorem formulaGrid_size_le_polynomial (formula : Formula ℕ) :
    formulaGridRows formula * formulaGridCols formula ≤
      32768 * (formulaUnarySize formula + 1) ^ 2 := by
  have hlen := formula_length_le_unarySize formula
  unfold formulaGridRows formulaGridCols formulaGridStride
  nlinarith [Nat.zero_le (formulaUnarySize formula + 1)]

/-- The abstract scan layout also has quadratic area in the unary input size. -/
theorem formulaScanGrid_size_le_polynomial (formula : Formula ℕ) :
    formula.length * (formulaUnarySize formula + 1) ≤
      (formulaUnarySize formula + 1) ^ 2 := by
  have hlen := formula_length_le_unarySize formula
  nlinarith [Nat.zero_le (formulaUnarySize formula + 1)]

end MinesweeperGrid
