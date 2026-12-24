import Proof.MinesweeperRoutines
import Proof.MinesweeperSemantic
import Proof.LeanNPHardness.MachineRuntimeBounds
import Mathlib.Tactic.Linarith

set_option backward.isDefEq.respectTransparency false

/-!
# A polynomial-time verifier for Minesweeper consistency

The verifier parses the canonical pair encoding `(board, mine certificate)`.
It builds unary row and column counters, checks the two length equations,
and then traverses the board in row-major order.  For every clue it fetches
the four neighboring indices of the current cell by maintaining the indices
of the previous cell, the row above, and the row below as counters.  Thus
all arithmetic is unary addition, copying, and bounded dropping.

The file starts with the typed stack layout and reusable counter primitives.
The final section packages the resulting routine as a polynomial-time TM2
verifier and proves that it recognizes exactly `Board.Consistent`.
-/

namespace LeanNPHardness.MinesweeperVerifier

open LeanNPHardness.Routines
open MinesweeperStatement

/-- One symbol in a work stack. Counters use `one`, board cells use `tok`,
and Boolean flags or mine bits use `bit`. -/
inductive WorkSym
  | one
  | tok (token : Token)
  | bit (value : Bool)
  deriving DecidableEq, Fintype, Repr

/-- Named work stacks. -/
inductive Slot
  | tokens
  | tokensRev
  | tokenScratch
  | witness
  | witnessRev
  | witnessScratch
  | bitTemp
  | rows
  | rowsRemaining
  | cols
  | colsRemaining
  | cellCount
  | witCount
  | rowIndex
  | colIndex
  | index
  | aboveIndex
  | belowIndex
  | previousIndex
  | abovePrevious
  | belowPrevious
  | expectedCells
  | expectedScratch
  | tempCount
  | tempCount2
  | tempCount3
  | scratch
  | sum
  | clue
  | failed
  | condition
  deriving DecidableEq, Fintype, Repr

/-- All machine stacks. Input and output stacks have the exact alphabets
required by the pair and Boolean encodings; every scratch stack shares the
finite work alphabet. -/
inductive Stack where
  | input
  | output
  | work (slot : Slot)
  deriving DecidableEq, Fintype, Repr

abbrev Alphabet : Stack → Type
  | .input => Sum Token Bool
  | .output => Bool
  | .work _ => WorkSym

instance : ∀ k : Stack, Fintype (Alphabet k)
  | .input => inferInstance
  | .output => inferInstance
  | .work _ => inferInstance

instance : ∀ k : Stack, DecidableEq (Alphabet k)
  | .input => inferInstance
  | .output => inferInstance
  | .work _ => inferInstance

abbrev StackFamily := Stack → Type
abbrev VStacks := LeanNPHardness.Routines.Stacks Alphabet
abbrev VRoutine := LeanNPHardness.Routines.Routine Alphabet

namespace Slot

def stack (s : Slot) : Stack := .work s

end Slot

/-- Update one named work stack. -/
def setWork (S : VStacks) (s : Slot) (xs : List WorkSym) : VStacks :=
  Function.update S (.work s) xs

@[simp]
theorem setWork_self (S : VStacks) (s : Slot) (xs : List WorkSym) :
    setWork S s xs (.work s) = xs := by
  simp [setWork]

theorem setWork_of_ne {S : VStacks} {s t : Slot} (h : s ≠ t) (xs : List WorkSym) :
    setWork S s xs (.work t) = S (.work t) := by
  exact Function.update_of_ne
    (fun equality : Stack.work t = Stack.work s => h (Stack.work.inj equality.symm)) xs S

theorem setWork_input (S : VStacks) (s : Slot) (xs : List WorkSym) :
    setWork S s xs .input = S .input := by
  simp [setWork]

theorem setWork_output (S : VStacks) (s : Slot) (xs : List WorkSym) :
    setWork S s xs .output = S .output := by
  simp [setWork]

theorem update_input_same (S : VStacks) :
    Function.update S Stack.input (S Stack.input) = S :=
  Function.update_eq_self Stack.input S

theorem setWork_same (S : VStacks) (s : Slot) (xs : List WorkSym)
    (h : S (.work s) = xs) : setWork S s xs = S := by
  funext k
  rcases k with _ | _ | ⟨t⟩
  · simp [setWork]
  · simp [setWork]
  · by_cases ht : t = s
    · subst ht
      simp [setWork, h]
    · have hne : (Stack.work t : Stack) ≠ Stack.work s :=
        fun equality => ht (Stack.work.inj equality)
      simp only [setWork, Function.update_of_ne hne]

def setWork3 (S : VStacks) (a : Slot) (x : List WorkSym)
    (b : Slot) (y : List WorkSym) (c : Slot) (z : List WorkSym) : VStacks :=
  setWork (setWork (setWork S a x) b y) c z

theorem setWork_idem (S : VStacks) (s : Slot) (x y : List WorkSym) :
    setWork (setWork S s x) s y = setWork S s y := by
  simpa [setWork] using Function.update_idem x y S (.work s) (by rfl)

theorem setWork_comm {S : VStacks} {s t : Slot} (h : s ≠ t)
    (xs ys : List WorkSym) :
    setWork (setWork S s xs) t ys = setWork (setWork S t ys) s xs := by
  simpa [setWork] using Function.update_comm
    (fun equality : (Stack.work s : Stack) = Stack.work t =>
      h (Stack.work.inj equality)) xs ys S

theorem setWork3_a (S : VStacks) (a b c : Slot) (x y z : List WorkSym)
    (hab : a ≠ b) (hac : a ≠ c) :
    setWork3 S a x b y c z (.work a) = x := by
  unfold setWork3
  rw [setWork_of_ne (Ne.symm hac), setWork_of_ne (Ne.symm hab), setWork_self]

theorem setWork3_b (S : VStacks) (a b c : Slot) (x y z : List WorkSym)
    (hbc : b ≠ c) :
    setWork3 S a x b y c z (.work b) = y := by
  unfold setWork3
  rw [setWork_of_ne (Ne.symm hbc), setWork_self]

theorem setWork3_c (S : VStacks) (a b c : Slot) (x y z : List WorkSym) :
    setWork3 S a x b y c z (.work c) = z := by
  unfold setWork3
  rw [setWork_self]

theorem setWork3_self (S : VStacks) (a b c : Slot)
    (hac : a ≠ c) (hbc : b ≠ c)
    (hab : a ≠ b) :
    setWork3 S a (S (.work a)) b (S (.work b)) c (S (.work c)) = S := by
  unfold setWork3
  have hc : setWork (setWork S a (S (.work a))) b (S (.work b)) (.work c) =
      S (.work c) := by
    rw [setWork_of_ne hbc, setWork_of_ne hac]
  rw [setWork_same _ c (S (.work c)) hc]
  have hb : setWork S a (S (.work a)) (.work b) = S (.work b) :=
    setWork_of_ne hab _
  rw [setWork_same _ b (S (.work b)) hb]
  exact setWork_same _ a (S (.work a)) rfl

theorem setWork3_override12 (S : VStacks) (a b c : Slot)
    (x y x' y' z : List WorkSym)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setWork (setWork (setWork3 S a x b y c z) a x') b y' =
      setWork3 S a x' b y' c z := by
  funext k
  rcases k with _ | _ | ⟨s⟩
  · simp [setWork3, setWork, setWork_input]
  · simp [setWork3, setWork, setWork_output]
  · by_cases hsa : s = a
    · subst hsa
      simp [setWork3, setWork, setWork3_a, hab, hac, hbc, Ne.symm hab, Ne.symm hac]
    · by_cases hsb : s = b
      · subst hsb
        simp [setWork3, setWork, setWork3_b, hab, hac, hbc, hsa, Ne.symm hab, Ne.symm hbc]
      · by_cases hsc : s = c
        · subst hsc
          simp [setWork3, setWork, setWork3_c, hsa, hsb, hab, hac, hbc,
            Ne.symm hab, Ne.symm hac]
        · have hsba : b ≠ s := fun h => hsb h.symm
          have hsca : c ≠ s := fun h => hsc h.symm
          simp [setWork3, setWork, hsa, hsb, hsc, hsba, hsca, Function.update]

theorem setWork3_update_c (S : VStacks) (a b c : Slot)
    (x y z z' : List WorkSym) :
    setWork (setWork3 S a x b y c z) c z' = setWork3 S a x b y c z' := by
  unfold setWork3
  exact setWork_idem _ c z z'

theorem setWork3_update_a (S : VStacks) (a b c : Slot)
    (x x' y z : List WorkSym)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setWork (setWork3 S a x b y c z) a x' = setWork3 S a x' b y c z := by
  funext k
  rcases k with _ | _ | ⟨s⟩
  · simp [setWork3, setWork]
  · simp [setWork3, setWork]
  · by_cases hsa : s = a
    · subst hsa
      rw [setWork_self]
      exact (setWork3_a S s b c x' y z hab hac).symm
    · have has : a ≠ s := fun h => hsa h.symm
      rw [setWork_of_ne has]
      by_cases hsb : s = b
      · subst hsb
        rw [setWork3_b S a s c x y z hbc, setWork3_b S a s c x' y z hbc]
      · by_cases hsc : s = c
        · subst hsc
          rw [setWork3_c S a b s x y z, setWork3_c S a b s x' y z]
        · have hbs : b ≠ s := fun h => hsb h.symm
          have hcs : c ≠ s := fun h => hsc h.symm
          simp [setWork3, setWork, hsa, hsb, hsc, has, hbs, hcs, Function.update]

theorem finishStacks_eq (S : VStacks) (clueValue newFailed : List WorkSym) :
    setWork
        (setWork
          (setWork (setWork S .clue clueValue) .sum [])
          .clue [])
        .failed newFailed =
      setWork (setWork (setWork S .failed newFailed) .sum []) .clue [] := by
  funext k
  rcases k with _ | _ | ⟨s⟩
  · simp [setWork]
  · simp [setWork]
  · rcases s <;> simp [setWork, Function.update]

theorem finishStacks_right_eq (S : VStacks) (clueValue clueTail newFailed : List WorkSym) :
    setWork
        (setWork
          (setWork
            (setWork (setWork S .clue clueValue) .sum [])
            .clue clueTail)
          .failed newFailed)
        .clue [] =
      setWork (setWork (setWork S .failed newFailed) .sum []) .clue [] := by
  funext k
  rcases k with _ | _ | ⟨s⟩
  · simp [setWork]
  · simp [setWork]
  · rcases s <;> simp [setWork, Function.update]

@[simp]
theorem update_slot_ne {S : VStacks} {s t : Slot} (h : s ≠ t) (xs : List WorkSym) :
    Function.update S (.work s) xs (.work t) = S (.work t) :=
  Function.update_of_ne
    (fun equality : Stack.work t = Stack.work s => h (Stack.work.inj equality.symm)) xs S

@[simp]
theorem update_slot_self (S : VStacks) (s : Slot) (xs : List WorkSym) :
    Function.update S (.work s) xs (.work s) = xs :=
  Function.update_self _ _ _

theorem work_ne_of_slot_ne {s t : Slot} (h : s ≠ t) :
    (Stack.work s : Stack) ≠ Stack.work t :=
  fun equality => h (Stack.work.inj equality)

/-- Unary count consisting of `n` copies of `one`. -/
def unary (n : ℕ) : List WorkSym := List.replicate n .one

@[simp]
theorem unary_length (n : ℕ) : (unary n).length = n := by
  simp [unary]

theorem unary_append (m n : ℕ) : unary (m + n) = unary m ++ unary n := by
  exact List.replicate_add m n WorkSym.one

theorem unary_tail (n : ℕ) (hn : 0 < n) : (unary n).tail = unary (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [unary]

/-- A single work symbol for a Boolean. -/
def flag (b : Bool) : WorkSym := .bit b

theorem flag_injective : Function.Injective flag := by
  intro a b h
  cases a <;> cases b <;> simp [flag] at h ⊢

/-- Copy unary counter `src` onto `dst`, preserving `src`; `scratch` must be
empty and pairwise distinct from both. -/
def copyCount (src dst scratchSlot : Slot) : VRoutine :=
  copyAll (.work src) (.work dst) (.work scratchSlot) id id id .one .one .one

theorem copyCount_exits (src dst scratchSlot : Slot)
    (hsd : src ≠ dst) (hss : src ≠ scratchSlot) (hds : dst ≠ scratchSlot)
    (S : VStacks) (hscr : S (.work scratchSlot) = []) :
    (copyCount src dst scratchSlot).Exits S (4 * (S (.work src)).length + 2)
      (setWork S dst (S (.work src) ++ S (.work dst))) := by
  have := copyAll_exits (Γ := Alphabet) (.work src) (.work dst) (.work scratchSlot) id id id
    .one .one .one (work_ne_of_slot_ne hsd) (work_ne_of_slot_ne hss)
    (work_ne_of_slot_ne hds) (fun _ => rfl) S hscr
  simpa [copyCount, setWork] using this

/-- Push `n` unary symbols onto `dst`. -/
def pushCount (dst : Slot) (n : ℕ) : VRoutine :=
  pushList (.work dst) (unary n)

theorem pushCount_exits (dst : Slot) (n : ℕ) (S : VStacks) :
    (pushCount dst n).Exits S 1 (setWork S dst (unary n ++ S (.work dst))) := by
  simpa [pushCount, setWork] using
    pushList_exits (Γ := Alphabet) (.work dst) (unary n) S

/-- Pop one symbol from a work stack. -/
def popWork (s : Slot) : VRoutine :=
  popOne (.work s)

theorem popWork_exits (s : Slot) (S : VStacks) :
    (popWork s).Exits S 1 (setWork S s (S (.work s)).tail) := by
  simpa [popWork, setWork] using popOne_exits (Γ := Alphabet) (.work s) S

/-- Empty a work stack. -/
def drainWork (s : Slot) : VRoutine :=
  drain (.work s)

theorem drainWork_exits (s : Slot) (S : VStacks) :
    (drainWork s).Exits S (2 * (S (.work s)).length + 1) (setWork S s []) := by
  simpa [drainWork, setWork] using drain_exits (Γ := Alphabet) (.work s) S

/-- Exit immediately, in one step. -/
def vSkip : VRoutine := skip

theorem vSkip_exits (S : VStacks) : vSkip.Exits S 1 S :=
  skip_exits S

/-- Push `true` when `src` is nonempty and `false` otherwise onto `condition`. -/
def setConditionFrom (src : Slot) : VRoutine :=
  nonemptyToStack (.work src) (.work .condition) (.bit true) (.bit false)

theorem setConditionFrom_exits (src : Slot) (S : VStacks)
    (hcond : S (.work .condition) = []) :
    (setConditionFrom src).Exits S 1
      (setWork S .condition
        [.bit (if (S (.work src)).head?.isSome then true else false)]) := by
  have := nonemptyToStack_exits (.work src) (.work .condition) (.bit true) (.bit false) S
  rw [hcond] at this
  cases h : (S (.work src)).head?.isSome <;> simpa [setConditionFrom, setWork, h] using this

/-- Dispatch a Boolean stored at the head of `condition`. Any other symbol
takes the false branch; generated conditions always contain a Boolean. -/
def runCondition (onTrue onFalse : VRoutine) : VRoutine :=
  dispatch (.work .condition) fun
    | .bit true => onTrue
    | _ => onFalse

theorem runCondition_exits_true (onTrue onFalse : VRoutine)
    (S : VStacks) (tail : List WorkSym)
    (hcond : S (.work .condition) = .bit true :: tail)
    {n : ℕ} {S' : VStacks} (hrun : onTrue.Exits (setWork S .condition tail) n S') :
    (runCondition onTrue onFalse).Exits S (n + 1) S' := by
  have := dispatch_exits (Γ := Alphabet) (.work .condition)
    (fun
      | .bit true => onTrue
      | _ => onFalse)
    S (.bit true) tail hcond hrun
  simpa [runCondition] using this

theorem runCondition_exits_false (onTrue onFalse : VRoutine)
    (S : VStacks) (tail : List WorkSym)
    (hcond : S (.work .condition) = .bit false :: tail)
    {n : ℕ} {S' : VStacks} (hrun : onFalse.Exits (setWork S .condition tail) n S') :
    (runCondition onTrue onFalse).Exits S (n + 1) S' := by
  have := dispatch_exits (Γ := Alphabet) (.work .condition)
    (fun
      | .bit true => onTrue
      | _ => onFalse)
    S (.bit false) tail hcond hrun
  simpa [runCondition] using this

/-- Run `onTrue` when `src` is nonempty and `onFalse` otherwise. -/
def ifNonempty (src : Slot) (onTrue onFalse : VRoutine) : VRoutine :=
  seq (setConditionFrom src) (runCondition onTrue onFalse)

theorem ifNonempty_exits_true (src : Slot) (onTrue onFalse : VRoutine)
    (S : VStacks) (hsrc : S (.work src) ≠ [])
    (hcond : S (.work .condition) = [])
    {n : ℕ} {S' : VStacks}
    (hrun : onTrue.Exits (setWork S .condition []) n S') :
    (ifNonempty src onTrue onFalse).Exits S (n + 2) S' := by
  have hhead : (S (.work src)).head?.isSome = true := by
    cases h : S (.work src) with
    | nil => contradiction
    | cons _ _ => rfl
  have first := setConditionFrom_exits src S hcond
  rw [hhead] at first
  have second := runCondition_exits_true onTrue onFalse
    (setWork S .condition [.bit true]) [] (by simp)
    (by simpa [setWork] using hrun)
  have combined := seq_exits _ _ first second
  simpa [ifNonempty, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using combined

theorem ifNonempty_exits_false (src : Slot) (onTrue onFalse : VRoutine)
    (S : VStacks) (hsrc : S (.work src) = [])
    (hcond : S (.work .condition) = [])
    {n : ℕ} {S' : VStacks}
    (hrun : onFalse.Exits (setWork S .condition []) n S') :
    (ifNonempty src onTrue onFalse).Exits S (n + 2) S' := by
  have first := setConditionFrom_exits src S hcond
  rw [hsrc] at first
  simp [setWork] at first
  have second := runCondition_exits_false onTrue onFalse
    (setWork S .condition [.bit false]) [] (by simp)
    (by simpa [setWork] using hrun)
  have combined := seq_exits _ _ first second
  simpa [ifNonempty, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using combined

/-! ## Parsing the pair encoding -/

/-- Record a failed check. -/
def pushFailure : VRoutine := pushCount .failed 1

theorem pushFailure_exits (S : VStacks) :
    pushFailure.Exits S 1 (setWork S .failed (.one :: S (.work .failed))) := by
  simpa [pushFailure, pushCount, unary] using pushCount_exits .failed 1 S

/-- Consume one input symbol and put its token/bit in the appropriate work
stack. This helper is used only when the input head is known to be a covered
cell, clue, or certificate bit. -/
def inputToTokens : VRoutine :=
  dispatch .input fun
    | Sum.inl .covered => pushList (.work .tokensRev) [.tok .covered]
    | Sum.inl (.clue k) => pushList (.work .tokensRev) [.tok (.clue k)]
    | Sum.inr _ => vSkip
    | _ => pushFailure

def inputToWitness : VRoutine :=
  dispatch .input fun
    | Sum.inr b => pushList (.work .witnessRev) [.bit b]
    | _ => pushFailure

/-- Require the input head to be a separator and consume it. If the input is
empty or has another symbol, set `failed`. -/
def expectSeparator : VRoutine :=
  seq
    (nonemptyToStack Stack.input (.work .condition) (.bit true) (.bit false))
    (runCondition
      (dispatch .input fun
        | Sum.inl .separator => vSkip
        | _ => pushFailure)
      pushFailure)

/-- Pop `n` leading row marks and count them on `rows`. -/
def markHead? : Option (Sum Token Bool) → Bool
  | some (Sum.inl .mark) => true
  | _ => false

def takeMarks (dst : Slot) : VRoutine :=
  loopWhile .input markHead? (seq (popOne .input) (pushCount dst 1))

def takeRows : VRoutine := takeMarks .rows

def takeCols : VRoutine := takeMarks .cols

theorem takeMarks_exits (dst : Slot) (n : ℕ) (rest : List (Sum Token Bool)) (S : VStacks)
    (hrows : S (.work dst) = [])
    (hstop : markHead? rest.head? = false) :
    let T : ℕ → VStacks := fun i =>
      setWork (Function.update S Stack.input
        (List.replicate (n - i) (Sum.inl Token.mark) ++ rest)) dst (unary i)
    (takeMarks dst).Exits (T 0) (3 * n + 1) (T n) := by
  let T : ℕ → VStacks := fun i =>
    setWork (Function.update S Stack.input
      (List.replicate (n - i) (Sum.inl Token.mark) ++ rest)) dst (unary i)
  have hbody : ∀ i < n, (seq (popOne .input) (pushCount dst 1)).Exits (T i) 2 (T (i + 1)) := by
    intro i hi
    have hhead : (List.replicate (n - i) (Sum.inl Token.mark) ++ rest) =
        Sum.inl Token.mark :: (List.replicate (n - i - 1) (Sum.inl Token.mark) ++ rest) := by
      have hpos : n - i = (n - i - 1) + 1 := by omega
      conv_lhs => rw [hpos, List.replicate_succ]
      rw [List.cons_append]
    have hpop := popOne_exits (Γ := Alphabet) .input (T i)
    have hTi : (T i) Stack.input = (List.replicate (n - i) (Sum.inl Token.mark) ++ rest) := by
      simp [T, setWork]
    rw [hTi, hhead, List.tail_cons] at hpop
    set S₁ : VStacks := Function.update (T i) .input
      (List.replicate (n - i - 1) (Sum.inl Token.mark) ++ rest) with hS₁
    have hS₁rows : S₁ (.work dst) = unary i := by
      simp [hS₁, T, setWork]
    have hpush := pushCount_exits dst 1 S₁
    rw [hS₁rows] at hpush
    have htarget : T (i + 1) =
        setWork S₁ dst (unary 1 ++ unary i) := by
      have hsub : n - (i + 1) = n - i - 1 := by omega
      funext k
      rcases k with _ | _ | ⟨s⟩
      · simp only [T, S₁, setWork, hsub, Function.update]
        simp
      · simp only [T, S₁, setWork, Function.update]
        simp
      · by_cases hs : s = dst
        · subst hs
          simp only [T, S₁, setWork, hsub, Function.update_self]
          rw [← unary_append 1 i, Nat.add_comm 1 i, unary_append i 1]
        · simp [T, S₁, setWork, hsub, hs]
    rw [htarget]
    convert seq_exits _ _ hpop hpush using 1
  have htrue : ∀ i < n, markHead? ((T i) Stack.input).head? = true := by
    intro i hi
    have hlen : 0 < n - i := by omega
    rw [show (T i) Stack.input =
      (List.replicate (n - i) (Sum.inl Token.mark) ++ rest) by simp [T, setWork]]
    cases hni : n - i with
    | zero => omega
    | succ m =>
        have hrep : List.replicate (m + 1) (Sum.inl Token.mark : Sum Token Bool) =
            (Sum.inl Token.mark : Sum Token Bool) ::
              List.replicate m (Sum.inl Token.mark : Sum Token Bool) :=
          by rw [List.replicate_succ]
        rw [hrep]
        simp [markHead?]
  have hfalse : markHead? ((T n) Stack.input).head? = false := by
    have hTn : (T n) Stack.input = rest := by simp [T, setWork]
    rw [hTn]
    exact hstop
  have key := loopWhile_exits .input markHead? (seq (popOne .input) (pushCount dst 1))
    n T (fun _ => 2) hbody htrue hfalse
  have hsteps : loopSteps (fun _ : ℕ => 2) n = 3 * n + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at key
  simpa only [takeMarks] using key

theorem takeRows_exits (n : ℕ) (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = (List.replicate n (Sum.inl Token.mark)) ++ rest)
    (hrows : S (.work .rows) = [])
    (hstop : markHead? rest.head? = false) :
    let T : ℕ → VStacks := fun i =>
      setWork (Function.update S Stack.input
        (List.replicate (n - i) (Sum.inl Token.mark) ++ rest)) .rows (unary i)
    takeRows.Exits (T 0) (3 * n + 1) (T n) :=
  takeMarks_exits .rows n rest S hrows hstop

theorem takeCols_exits (n : ℕ) (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = (List.replicate n (Sum.inl Token.mark)) ++ rest)
    (hcols : S (.work .cols) = [])
    (hstop : markHead? rest.head? = false) :
    let T : ℕ → VStacks := fun i =>
      setWork (Function.update S Stack.input
        (List.replicate (n - i) (Sum.inl Token.mark) ++ rest)) .cols (unary i)
    takeCols.Exits (T 0) (3 * n + 1) (T n) :=
  takeMarks_exits .cols n rest S hcols hstop

theorem inputToTokens_cell_exits (t : Token) (hcell : t = .covered ∨ ∃ k, t = .clue k)
    (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = Sum.inl t :: rest) :
    inputToTokens.Exits S 2
      (setWork (Function.update S Stack.input rest) .tokensRev
        (.tok t :: S (.work .tokensRev))) := by
  rcases hcell with rfl | ⟨k, rfl⟩
  · have hhandler := pushList_exits (Γ := Alphabet) (.work .tokensRev) [.tok .covered]
      (Function.update S Stack.input rest)
    have := dispatch_exits (Γ := Alphabet) Stack.input
      (fun
        | Sum.inl .covered => pushList (.work .tokensRev) [.tok .covered]
        | Sum.inl (.clue k) => pushList (.work .tokensRev) [.tok (.clue k)]
        | Sum.inr _ => vSkip
        | _ => pushFailure)
      S (Sum.inl Token.covered) rest hinput hhandler
    simpa [inputToTokens, setWork] using this
  · have hhandler := pushList_exits (Γ := Alphabet) (.work .tokensRev) [.tok (.clue k)]
      (Function.update S Stack.input rest)
    have := dispatch_exits (Γ := Alphabet) Stack.input
      (fun
        | Sum.inl .covered => pushList (.work .tokensRev) [.tok .covered]
        | Sum.inl (.clue k) => pushList (.work .tokensRev) [.tok (.clue k)]
        | Sum.inr _ => vSkip
        | _ => pushFailure)
      S (Sum.inl (.clue k)) rest hinput hhandler
    simpa [inputToTokens, setWork] using this

theorem inputToWitness_bit_exits (b : Bool) (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = Sum.inr b :: rest) :
    inputToWitness.Exits S 2
      (setWork (Function.update S Stack.input rest) .witnessRev
        (.bit b :: S (.work .witnessRev))) := by
  have hhandler := pushList_exits (Γ := Alphabet) (.work .witnessRev) [.bit b]
    (Function.update S Stack.input rest)
  have := dispatch_exits (Γ := Alphabet) Stack.input
    (fun
      | Sum.inr b => pushList (.work .witnessRev) [.bit b]
      | _ => pushFailure)
    S (Sum.inr b) rest hinput hhandler
  simpa [inputToWitness, setWork] using this

/-- Pop the left-tagged board cells and record them in reverse order while
counting them. -/
def cellHead? : Option (Sum Token Bool) → Bool
  | some (Sum.inl .covered) => true
  | some (Sum.inl (.clue _)) => true
  | _ => false

def takeCells : VRoutine :=
  loopWhile .input cellHead? (seq inputToTokens (pushCount .cellCount 1))

theorem takeCells_exits (cells : List Token) (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = cells.map Sum.inl ++ rest)
    (htokens : S (.work .tokensRev) = [])
    (hcount : S (.work .cellCount) = [])
    (hcells : ∀ t ∈ cells, t = .covered ∨ ∃ k, t = .clue k)
    (hstop : cellHead? rest.head? = false) :
    let T : ℕ → VStacks := fun i =>
      setWork
        (setWork
          (Function.update S Stack.input ((cells.drop i).map Sum.inl ++ rest))
          .tokensRev
          ((cells.take i).reverse.map WorkSym.tok))
        .cellCount (unary i)
    takeCells.Exits (T 0) (4 * cells.length + 1) (T cells.length) := by
  let T : ℕ → VStacks := fun i =>
    setWork
      (setWork
        (Function.update S Stack.input ((cells.drop i).map Sum.inl ++ rest))
        .tokensRev
        ((cells.take i).reverse.map WorkSym.tok))
      .cellCount (unary i)
  have hbody : ∀ i < cells.length,
      (seq inputToTokens (pushCount .cellCount 1)).Exits (T i) 3 (T (i + 1)) := by
    intro i hi
    have hsplit : cells.drop i = cells[i] :: cells.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hTi : (T i) Stack.input = Sum.inl cells[i] :: ((cells.drop (i + 1)).map Sum.inl ++ rest) := by
      simp only [T, setWork, Function.update_of_ne (by decide : Stack.input ≠ Stack.work .tokensRev),
        Function.update_of_ne (by decide : Stack.input ≠ Stack.work .cellCount), Function.update_self]
      rw [hsplit, List.map_cons, List.cons_append]
    have hcell : cells[i] = .covered ∨ ∃ k, cells[i] = .clue k := by
      exact hcells cells[i] (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
    have htok := inputToTokens_cell_exits cells[i] hcell
      ((cells.drop (i + 1)).map Sum.inl ++ rest) (T i) hTi
    set S₁ : VStacks :=
      setWork (Function.update (T i) Stack.input
        ((cells.drop (i + 1)).map Sum.inl ++ rest))
        .tokensRev (.tok cells[i] :: (T i) (.work .tokensRev)) with hS₁
    have hS₁count : S₁ (.work .cellCount) = unary i := by
      simp [hS₁, T, setWork]
    have hpush := pushCount_exits .cellCount 1 S₁
    rw [hS₁count] at hpush
    have htarget : T (i + 1) = setWork S₁ .cellCount (unary 1 ++ unary i) := by
      have htake : (cells.take (i + 1)).reverse =
          cells[i] :: (cells.take i).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]
        simp
      funext k
      rcases k with _ | _ | ⟨s⟩
      · simp only [T, S₁, hS₁, setWork, Function.update]
        simp
      · simp only [T, S₁, hS₁, setWork, Function.update]
        simp
      · by_cases hs : s = .tokensRev
        · subst hs
          have hmapTake : List.take (i + 1) (cells.map WorkSym.tok) =
              List.take i (cells.map WorkSym.tok) ++ [WorkSym.tok cells[i]] := by
            rw [List.take_add_one]
            simp [List.getElem?_eq_getElem hi]
          simpa [T, S₁, hS₁, setWork] using hmapTake
        · by_cases hc : s = .cellCount
          · subst hc
            simp only [T, S₁, hS₁, setWork, Function.update_self]
            rw [← unary_append 1 i, Nat.add_comm 1 i, unary_append i 1]
          · simp [T, S₁, hS₁, setWork, hs, hc]
    rw [htarget]
    convert seq_exits _ _ htok hpush using 1
  have htrue : ∀ i < cells.length, cellHead? ((T i) Stack.input).head? = true := by
    intro i hi
    have hsplit : cells.drop i = cells[i] :: cells.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    rw [show (T i) Stack.input = (cells.drop i).map Sum.inl ++ rest by simp [T, setWork]]
    rw [hsplit, List.map_cons, List.cons_append]
    have hcell := hcells cells[i] (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
    rcases hcell with heq | ⟨k, heq⟩
    · rw [heq]; simp [cellHead?]
    · rw [heq]; simp [cellHead?]
  have hfalse : cellHead? ((T cells.length) Stack.input).head? = false := by
    have hTn : (T cells.length) Stack.input = rest := by simp [T, setWork]
    rw [hTn]
    exact hstop
  have key := loopWhile_exits .input cellHead?
    (seq inputToTokens (pushCount .cellCount 1)) cells.length T (fun _ => 3)
    hbody htrue hfalse
  have hsteps : loopSteps (fun _ : ℕ => 3) cells.length = 4 * cells.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at key
  simpa only [takeCells] using key

/-- Whether the input head is a right-tagged certificate bit. -/
def bitHead? : Option (Sum Token Bool) → Bool
  | some (Sum.inr _) => true
  | _ => false

/-- Pop the right-tagged certificate bits and record them in reverse order
while counting them. -/
def takeWitness : VRoutine :=
  loopWhile .input bitHead? (seq inputToWitness (pushCount .witCount 1))

theorem takeWitness_exits (bits : List Bool) (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S .input = bits.map Sum.inr ++ rest)
    (hwit : S (.work .witnessRev) = [])
    (hcount : S (.work .witCount) = [])
    (hstop : bitHead? rest.head? = false) :
    let T : ℕ → VStacks := fun i =>
      setWork
        (setWork
          (Function.update S Stack.input ((bits.drop i).map Sum.inr ++ rest))
          .witnessRev
          ((bits.take i).reverse.map WorkSym.bit))
        .witCount (unary i)
    takeWitness.Exits (T 0) (4 * bits.length + 1) (T bits.length) := by
  let T : ℕ → VStacks := fun i =>
    setWork
      (setWork
        (Function.update S Stack.input ((bits.drop i).map Sum.inr ++ rest))
        .witnessRev
        ((bits.take i).reverse.map WorkSym.bit))
      .witCount (unary i)
  have hbody : ∀ i < bits.length,
      (seq inputToWitness (pushCount .witCount 1)).Exits (T i) 3 (T (i + 1)) := by
    intro i hi
    have hsplit : bits.drop i = bits[i] :: bits.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hTi : (T i) Stack.input = Sum.inr bits[i] :: ((bits.drop (i + 1)).map Sum.inr ++ rest) := by
      simp only [T, setWork, Function.update_of_ne (by decide : Stack.input ≠ Stack.work .witnessRev),
        Function.update_of_ne (by decide : Stack.input ≠ Stack.work .witCount), Function.update_self]
      rw [hsplit, List.map_cons, List.cons_append]
    have hbit := inputToWitness_bit_exits bits[i]
      ((bits.drop (i + 1)).map Sum.inr ++ rest) (T i) hTi
    set S₁ : VStacks :=
      setWork (Function.update (T i) Stack.input
        ((bits.drop (i + 1)).map Sum.inr ++ rest))
        .witnessRev (.bit bits[i] :: (T i) (.work .witnessRev)) with hS₁
    have hS₁count : S₁ (.work .witCount) = unary i := by
      simp [hS₁, T, setWork]
    have hpush := pushCount_exits .witCount 1 S₁
    rw [hS₁count] at hpush
    have htarget : T (i + 1) = setWork S₁ .witCount (unary 1 ++ unary i) := by
      have htake : (bits.take (i + 1)).reverse =
          bits[i] :: (bits.take i).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]
        simp
      funext k
      rcases k with _ | _ | ⟨s⟩
      · simp only [T, S₁, hS₁, setWork, Function.update]
        simp
      · simp only [T, S₁, hS₁, setWork, Function.update]
        simp
      · by_cases hs : s = .witnessRev
        · subst hs
          have hmapTake : List.take (i + 1) (bits.map WorkSym.bit) =
              List.take i (bits.map WorkSym.bit) ++ [WorkSym.bit bits[i]] := by
            rw [List.take_add_one]
            simp [List.getElem?_eq_getElem hi]
          simpa [T, S₁, hS₁, setWork] using hmapTake
        · by_cases hc : s = .witCount
          · subst hc
            simp only [T, S₁, hS₁, setWork, Function.update_self]
            rw [← unary_append 1 i, Nat.add_comm 1 i, unary_append i 1]
          · simp [T, S₁, hS₁, setWork, hs, hc]
    rw [htarget]
    convert seq_exits _ _ hbit hpush using 1
  have htrue : ∀ i < bits.length, bitHead? ((T i) Stack.input).head? = true := by
    intro i hi
    have hsplit : bits.drop i = bits[i] :: bits.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    rw [show (T i) Stack.input = (bits.drop i).map Sum.inr ++ rest by simp [T, setWork]]
    rw [hsplit, List.map_cons, List.cons_append]
    simp [bitHead?]
  have hfalse : bitHead? ((T bits.length) Stack.input).head? = false := by
    have hTn : (T bits.length) Stack.input = rest := by simp [T, setWork]
    rw [hTn]
    exact hstop
  have key := loopWhile_exits .input bitHead?
    (seq inputToWitness (pushCount .witCount 1)) bits.length T (fun _ => 3)
    hbody htrue hfalse
  have hsteps : loopSteps (fun _ : ℕ => 3) bits.length = 4 * bits.length + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at key
  simpa only [takeWitness] using key

/-- Move every symbol of `src` to `dst`, reversing the source order. -/
def moveWork (src dst : Slot) : VRoutine :=
  moveAll (.work src) (.work dst) id .one

theorem moveWork_exits (src dst : Slot) (hsd : src ≠ dst) (S : VStacks) :
    (moveWork src dst).Exits S (2 * (S (.work src)).length + 1)
      (setWork (Function.update S (.work src) []) dst
        ((S (.work src)).reverse ++ S (.work dst))) := by
  have := moveAll_exits (Γ := Alphabet) (.work src) (.work dst) (work_ne_of_slot_ne hsd)
    id .one S
  simpa [moveWork, setWork] using this

/-- On a well-formed input whose head is the required separator, consume the
separator in four counted steps and leave the remaining input. -/
theorem expectSeparator_exits (rest : List (Sum Token Bool)) (S : VStacks)
    (hinput : S Stack.input = Sum.inl Token.separator :: rest)
    (hcond : S (.work .condition) = []) :
    expectSeparator.Exits S 4 (Function.update S Stack.input rest) := by
  have hpush := nonemptyToStack_exits Stack.input (.work .condition)
    (.bit true) (.bit false) S
  rw [hinput, hcond] at hpush
  simp at hpush
  set S₁ : VStacks := setWork S .condition [.bit true] with hS₁
  have hS₁cond : S₁ (.work .condition) = [.bit true] := by simp [hS₁]
  have hUeq : setWork S₁ .condition [] = S := by
    simp [S₁, setWork, hcond]
  have hsepHandler := vSkip_exits (Function.update S Stack.input rest)
  have hdispatch := dispatch_exits (Γ := Alphabet) Stack.input
    (fun
      | Sum.inl .separator => vSkip
      | _ => pushFailure)
    S (Sum.inl Token.separator) rest hinput hsepHandler
  have hdispatch' :
      (dispatch Stack.input (fun
        | Sum.inl .separator => vSkip
        | _ => pushFailure)).Exits
          (setWork S₁ .condition [])
          2
          (Function.update S Stack.input rest) := by
    simpa [hUeq] using hdispatch
  have hpopCond := runCondition_exits_true
    (dispatch Stack.input (fun
      | Sum.inl .separator => vSkip
      | _ => pushFailure))
    pushFailure S₁ [] hS₁cond hdispatch'
  have combined := seq_exits _ _ hpush hpopCond
  simpa [expectSeparator] using combined

/-! ## Complete parse phase -/

/-- Token used for a board cell in the canonical board encoding. -/
def cellToken : Cell → Token
  | .covered => .covered
  | .clue k => .clue k

theorem cellToken_proper (c : Cell) :
    cellToken c = .covered ∨ ∃ k, cellToken c = .clue k := by
  cases c <;> simp [cellToken]

theorem cellToken_injective : Function.Injective cellToken := by
  intro a b h
  cases a <;> cases b <;> simp_all [cellToken]

theorem board_encode_eq (b : Board) :
    b.encode = List.replicate b.rows Token.mark ++ [Token.separator] ++
      List.replicate b.cols Token.mark ++ [Token.separator] ++
      b.cells.map cellToken := by
  cases b
  simp [Board.encode, encodeUnary, cellToken, List.append_assoc, Function.comp_def]
  intro a _
  cases a <;> rfl

theorem verifier_input_eq (b : Board) (mines : List Bool) :
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines) =
      (List.replicate b.rows Token.mark ++ [Token.separator] ++
        List.replicate b.cols Token.mark ++ [Token.separator] ++
        b.cells.map cellToken).map Sum.inl ++ mines.map Sum.inr := by
  change (Board.finEncoding.encode b).map Sum.inl ++
      (EncodedLanguage.certificateEncoding.encode mines).map Sum.inr = _
  simp [Board.finEncoding, EncodedLanguage.certificateEncoding, board_encode_eq,
    List.map_append, List.append_assoc]

def reverseParsed : VRoutine :=
  seq (moveWork .tokensRev .tokens)
      (moveWork .witnessRev .witness)

def parseBoardAndWitness : VRoutine :=
  seq takeRows <| seq expectSeparator <| seq takeCols <| seq expectSeparator <|
  seq takeCells <| seq takeWitness reverseParsed

/-- The work stacks after parsing `(b, mines)`. -/
def parsedStacks (b : Board) (mines : List Bool) : VStacks
  | .input => []
  | .output => []
  | .work .tokens => (b.cells.map cellToken).map WorkSym.tok
  | .work .witness => mines.map WorkSym.bit
  | .work .rows => unary b.rows
  | .work .cols => unary b.cols
  | .work .cellCount => unary b.cells.length
  | .work .witCount => unary mines.length
  | .work _ => []

def emptyVerifierStacks (input : List (Sum Token Bool)) : VStacks
  | .input => input
  | _ => []

@[simp] theorem emptyVerifierStacks_input (input : List (Sum Token Bool)) :
    emptyVerifierStacks input .input = input := rfl

@[simp] theorem emptyVerifierStacks_output (input : List (Sum Token Bool)) :
    emptyVerifierStacks input .output = [] := rfl

@[simp] theorem emptyVerifierStacks_work (input : List (Sum Token Bool)) (s : Slot) :
    emptyVerifierStacks input (.work s) = [] := rfl

def parseCost (b : Board) (mines : List Bool) : ℕ :=
  let cells := b.cells.length
  let bits := mines.length
  (3 * b.rows + 1) + 4 + (3 * b.cols + 1) + 4 +
    (4 * cells + 1) + (4 * bits + 1) + (2 * cells + 1) + (2 * bits + 1)

theorem parseBoardAndWitness_exits (b : Board) (mines : List Bool) :
    parseBoardAndWitness.Exits
      (emptyVerifierStacks
        ((PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding).encode (b, mines)))
      (parseCost b mines)
      (parsedStacks b mines) := by
  let cellList := b.cells.map cellToken
  let restWitness : List (Sum Token Bool) := mines.map Sum.inr
  let restAfterRows :=
    Sum.inl Token.separator ::
      (List.replicate b.cols (Sum.inl Token.mark) ++
        (Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness)))
  let restAfterCols := Sum.inl Token.separator ::
    (cellList.map Sum.inl ++ restWitness)
  let input := (List.replicate b.rows (Sum.inl Token.mark) ++ restAfterRows)
  let S0 := emptyVerifierStacks input
  have hinput0 : S0 Stack.input = input := rfl
  have hrows0 : S0 (.work .rows) = [] := rfl
  have hrowsStop : markHead? restAfterRows.head? = false := by
    simp [restAfterRows, markHead?]
  have stepRows := takeRows_exits b.rows restAfterRows S0 hinput0 hrows0 hrowsStop
  let S1 : VStacks := setWork (Function.update S0 Stack.input restAfterRows) .rows
    (unary b.rows)
  have hstepRows : takeRows.Exits S0 (3 * b.rows + 1) S1 := by
    have hstart :
        setWork (Function.update S0 Stack.input
          (List.replicate b.rows (Sum.inl Token.mark) ++ restAfterRows)) .rows (unary 0) = S0 := by
      rw [show List.replicate b.rows (Sum.inl Token.mark) ++ restAfterRows = S0 Stack.input by rfl]
      rw [update_input_same]
      exact setWork_same S0 .rows [] (by rfl)
    have hend :
        setWork (Function.update S0 Stack.input restAfterRows) .rows (unary b.rows) = S1 := rfl
    have := stepRows
    dsimp only at this
    simp only [Nat.sub_zero, Nat.sub_self, List.replicate_zero, List.nil_append] at this
    rw [hstart, hend] at this
    exact this
  have hS1input : S1 Stack.input = restAfterRows := by
    simp [S1, setWork]
  have hS1cond : S1 (.work .condition) = [] := by
    simp [S1, setWork, S0, emptyVerifierStacks]
  have stepSep1 := expectSeparator_exits
    (List.replicate b.cols (Sum.inl Token.mark) ++
      (Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness)))
    S1
    (by simpa [restAfterRows] using hS1input) hS1cond
  let S2 : VStacks := Function.update S1 Stack.input
    (List.replicate b.cols (Sum.inl Token.mark) ++
      (Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness)))
  have hstepSep1 : expectSeparator.Exits S1 4 S2 := by
    simpa [S2] using stepSep1
  have hcols2 : S2 (.work .cols) = [] := by
    simp [S2, S1, setWork, S0, emptyVerifierStacks]
  have hcolsStop : markHead?
      (Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness) |>.head?) = false := by
    simp [markHead?]
  have stepCols := takeCols_exits b.cols
    (Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness))
    S2 (by simp [S2, S1, setWork, S0, emptyVerifierStacks, restAfterRows]) hcols2 hcolsStop
  let S3 : VStacks := setWork (Function.update S2 Stack.input restAfterCols) .cols
    (unary b.cols)
  have hstepCols : takeCols.Exits S2 (3 * b.cols + 1) S3 := by
    have hcolsInput :
        S2 Stack.input =
          List.replicate b.cols (Sum.inl Token.mark) ++
            Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness) := by
      simp [S2, S1, setWork, S0, input, restAfterRows]
    have hstart :
        setWork (Function.update S2 Stack.input
          (List.replicate b.cols (Sum.inl Token.mark) ++
            Sum.inl Token.separator :: (cellList.map Sum.inl ++ restWitness)))
          .cols (unary 0) = S2 := by
      rw [← hcolsInput, update_input_same]
      exact setWork_same S2 .cols [] (by simp [S2, S1, setWork, S0])
    have hend :
        setWork (Function.update S2 Stack.input restAfterCols) .cols (unary b.cols) = S3 := rfl
    have := stepCols
    dsimp only at this
    simp only [Nat.sub_zero, Nat.sub_self, List.replicate_zero, List.nil_append] at this
    rw [hstart, hend] at this
    exact this
  have hS3input : S3 Stack.input = restAfterCols := by simp [S3, setWork]
  have hS3cond : S3 (.work .condition) = [] := by
    simp [S3, S2, S1, setWork, S0, emptyVerifierStacks]
  have stepSep2 := expectSeparator_exits (cellList.map Sum.inl ++ restWitness) S3
    (by simpa [restAfterCols] using hS3input) hS3cond
  let S4 : VStacks := Function.update S3 Stack.input
    (cellList.map Sum.inl ++ restWitness)
  have hstepSep2 : expectSeparator.Exits S3 4 S4 := by simpa [S4] using stepSep2
  have hcellsProp : ∀ t ∈ cellList, t = .covered ∨ ∃ k, t = .clue k := by
    intro t ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    exact cellToken_proper c
  have hS4tokens : S4 (.work .tokensRev) = [] := by
    simp [S4, S3, S2, S1, setWork, S0, emptyVerifierStacks]
  have hS4count : S4 (.work .cellCount) = [] := by
    simp [S4, S3, S2, S1, setWork, S0, emptyVerifierStacks]
  have hcellsStop : cellHead? restWitness.head? = false := by
    simp [restWitness, cellHead?]
  have stepCells := takeCells_exits cellList restWitness S4
    (by simp [S4, S3, S2, S1, setWork, S0, emptyVerifierStacks, input, restAfterRows,
      restAfterCols, restWitness, cellList])
    hS4tokens hS4count hcellsProp hcellsStop
  let S5 : VStacks :=
    setWork
      (setWork (Function.update S4 Stack.input restWitness) .tokensRev
        (cellList.reverse.map WorkSym.tok))
      .cellCount (unary cellList.length)
  have hstepCells : takeCells.Exits S4 (4 * cellList.length + 1) S5 := by
    have hcellsInput : S4 Stack.input = cellList.map Sum.inl ++ restWitness := by
      simp [S4, S3, S2, S1, setWork, S0]
    have hstart :
        setWork
          (setWork (Function.update S4 Stack.input (cellList.map Sum.inl ++ restWitness))
            .tokensRev [])
          .cellCount (unary 0) = S4 := by
      rw [← hcellsInput, update_input_same]
      rw [setWork_same S4 .tokensRev [] (by simp [S4, S3, S2, S1, setWork, S0])]
      exact setWork_same S4 .cellCount [] (by simp [S4, S3, S2, S1, setWork, S0])
    have hend :
        setWork
          (setWork (Function.update S4 Stack.input restWitness) .tokensRev
            (cellList.reverse.map WorkSym.tok))
          .cellCount (unary cellList.length) = S5 := rfl
    have := stepCells
    dsimp only at this
    simp only [List.drop_zero, List.take_zero, List.drop_length, List.take_length,
      List.map_nil, List.reverse_nil, List.nil_append] at this
    rw [hstart, hend] at this
    exact this
  have hS5witnessRev : S5 (.work .witnessRev) = [] := by
    simp [S5, S4, S3, S2, S1, setWork, S0, emptyVerifierStacks]
  have hS5witCount : S5 (.work .witCount) = [] := by
    simp [S5, S4, S3, S2, S1, setWork, S0, emptyVerifierStacks]
  have hbitStop : bitHead? (([] : List (Sum Token Bool)).head?) = false := by simp [bitHead?]
  have stepWitness := takeWitness_exits mines [] S5
    (by simp [S5, S4, S3, S2, S1, setWork, S0, emptyVerifierStacks, input, restAfterRows,
      restAfterCols, restWitness, cellList])
    hS5witnessRev hS5witCount hbitStop
  let S6 : VStacks :=
    setWork
      (setWork (Function.update S5 Stack.input []) .witnessRev
        (mines.reverse.map WorkSym.bit))
      .witCount (unary mines.length)
  have hstepWitness : takeWitness.Exits S5 (4 * mines.length + 1) S6 := by
    have hwitInput : S5 Stack.input = mines.map Sum.inr := by
      simp [S5, S4, S3, S2, S1, S0, restWitness, setWork, Function.update]
    have hstart :
        setWork
          (setWork (Function.update S5 Stack.input (mines.map Sum.inr)) .witnessRev [])
          .witCount (unary 0) = S5 := by
      rw [← hwitInput]
      rw [update_input_same]
      rw [setWork_same S5 .witnessRev [] (by simp [S5, S4, S3, S2, S1, setWork, S0])]
      exact setWork_same S5 .witCount [] (by simp [S5, S4, S3, S2, S1, setWork, S0])
    have hend :
        setWork
          (setWork (Function.update S5 Stack.input []) .witnessRev
            (mines.reverse.map WorkSym.bit))
          .witCount (unary mines.length) = S6 := rfl
    have := stepWitness
    dsimp only at this
    simp only [List.drop_zero, List.take_zero, List.drop_length, List.take_length,
      List.map_nil, List.reverse_nil, List.append_nil] at this
    rw [hstart, hend] at this
    exact this
  have hS6tokensRev : S6 (.work .tokensRev) = cellList.reverse.map WorkSym.tok := by
    simp [S6, S5, setWork]
  have hS6tokDest : S6 (.work .tokens) = [] := by
    simp [S6, S5, setWork, S4, S3, S2, S1, S0, emptyVerifierStacks]
  have hS6scratch : S6 (.work .tokenScratch) = [] := by
    simp [S6, S5, setWork, S4, S3, S2, S1, S0, emptyVerifierStacks]
  have hmoveTokens := moveWork_exits .tokensRev .tokens (by decide) S6
  rw [hS6tokensRev, List.map_reverse, List.reverse_reverse, hS6tokDest, List.append_nil]
    at hmoveTokens
  let S7 : VStacks := setWork (Function.update S6 (.work .tokensRev) []) .tokens
    (cellList.map WorkSym.tok)
  have hmoveTokens' : (moveWork .tokensRev .tokens).Exits S6
      (2 * cellList.length + 1) S7 := by
    simpa [S7, hS6tokensRev, List.map_reverse, List.reverse_reverse, List.length_map]
      using hmoveTokens
  have hS7witnessRev : S7 (.work .witnessRev) = mines.reverse.map WorkSym.bit := by
    simp [S7, S6, setWork]
  have hS7witDest : S7 (.work .witness) = [] := by
    simp [S7, S6, S5, setWork, S4, S3, S2, S1, S0, emptyVerifierStacks]
  have hmoveWitness := moveWork_exits .witnessRev .witness (by decide) S7
  rw [hS7witnessRev, List.map_reverse, List.reverse_reverse, hS7witDest, List.append_nil]
    at hmoveWitness
  let S8 : VStacks := setWork (Function.update S7 (.work .witnessRev) []) .witness
    (mines.map WorkSym.bit)
  have hmoveWitness' : (moveWork .witnessRev .witness).Exits S7
      (2 * mines.length + 1) S8 := by
    simpa [S8, hS7witnessRev, List.map_reverse, List.reverse_reverse, List.length_map]
      using hmoveWitness
  have hreverse : reverseParsed.Exits S6
      ((2 * cellList.length + 1) + (2 * mines.length + 1)) S8 := by
    simpa [reverseParsed, S7] using
      seq_exits _ _ hmoveTokens' hmoveWitness'
  have hS8 : S8 = parsedStacks b mines := by
    funext k
    rcases k with _ | _ | ⟨s⟩
    · simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, parsedStacks, setWork_input,
        Function.update]
    · simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, parsedStacks, setWork_output,
        Function.update]
    · rcases s <;>
        simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, emptyVerifierStacks, parsedStacks, setWork,
          cellList]
  rw [← hS8]
  have hinit : emptyVerifierStacks
      ((PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding).encode (b, mines)) = S0 := by
    simp [S0, emptyVerifierStacks, input, restAfterRows, restAfterCols, restWitness,
      cellList, verifier_input_eq, List.map_append, List.append_assoc]
  rw [hinit]
  let combined := seq_exits _ _ hstepRows <|
    seq_exits _ _ hstepSep1 <|
    seq_exits _ _ hstepCols <|
    seq_exits _ _ hstepSep2 <|
    seq_exits _ _ hstepCells <|
    seq_exits _ _ hstepWitness hreverse
  have hcost : parseCost b mines =
      (3 * b.rows + 1) + (4 + ((3 * b.cols + 1) + (4 + ((4 * cellList.length + 1) +
        ((4 * mines.length + 1) + ((2 * cellList.length + 1) + (2 * mines.length + 1))))))) := by
    simp [parseCost, cellList]
    omega
  rw [hcost]
  simpa [parseBoardAndWitness, seq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using combined

/-! ## Unary count operations -/

def someWork : Option WorkSym → Bool
  | some _ => true
  | none => false

theorem someWork_unary_head {n : ℕ} (hn : 0 < n) :
    someWork ((unary n).head?) = true := by
  cases n with
  | zero => omega
  | succ n =>
      rw [unary, List.head?_replicate]
      simp [someWork]

theorem someWork_unary_zero : someWork ((unary 0).head?) = false := rfl

/-- Consume one symbol of `a` and, when present, one of `b`; otherwise record
a failure. -/
def compareBody (a b : Slot) : VRoutine :=
  seq (popWork a) (ifNonempty b (popWork b) pushFailure)

/-- Compare the lengths of two unary stacks. The first stack drives the loop,
so its elements are all consumed. A surplus on either side records a failure
and consumes any surplus of `b`. -/
def compareCounts (a b : Slot) : VRoutine :=
  seq
    (loopWhile (.work a) someWork (compareBody a b))
    (ifNonempty b pushFailure vSkip)

private theorem compareBody_exits_true (a b : Slot) (S : VStacks)
    (ha : S (.work a) ≠ []) (hb : S (.work b) ≠ [])
    (hcond : S (.work .condition) = [])
    (hab : a ≠ b) (hac : a ≠ .condition) (hbc : b ≠ .condition) :
    (compareBody a b).Exits S 4
      (setWork
        (setWork S a (S (.work a)).tail) b (S (.work b)).tail) := by
  have hpopA := popWork_exits a S
  let S₁ := setWork S a (S (.work a)).tail
  have hS₁b : S₁ (.work b) = S (.work b) := by
    change setWork S a (S (.work a)).tail (.work b) = S (.work b)
    exact setWork_of_ne hab _
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork S a (S (.work a)).tail (.work .condition) = []
    rw [setWork_of_ne hac, hcond]
  have hU : setWork S₁ .condition [] = S₁ := setWork_same _ _ _ hS₁cond
  have hpopB := popWork_exits b (setWork S₁ .condition [])
  have hS₁bne : S₁ (.work b) ≠ [] := by
    rw [hS₁b]
    exact hb
  have hif := ifNonempty_exits_true b (popWork b) pushFailure S₁ hS₁bne hS₁cond hpopB
  have combined := seq_exits _ _ hpopA hif
  rw [hU] at combined
  have hupdb : Function.update S (.work a) (S (.work a)).tail (.work b) =
      S (.work b) := by
    simpa [S₁, setWork] using hS₁b
  simp only [S₁, setWork] at combined
  rw [hupdb] at combined
  simpa [compareBody, setWork, Nat.add_assoc] using combined

private theorem compareBody_exits_false (a b : Slot) (S : VStacks)
    (ha : S (.work a) ≠ []) (hb : S (.work b) = [])
    (hcond : S (.work .condition) = [])
    (hab : a ≠ b) (haf : a ≠ .failed) (hbf : b ≠ .failed)
    (hac : a ≠ .condition) (hbc : b ≠ .condition) :
    (compareBody a b).Exits S 4
      (setWork
        (setWork S a (S (.work a)).tail)
        .failed
        (.one :: S (.work .failed))) := by
  have hpopA := popWork_exits a S
  let S₁ := setWork S a (S (.work a)).tail
  have hS₁b : S₁ (.work b) = [] := by
    change setWork S a (S (.work a)).tail (.work b) = []
    rw [setWork_of_ne hab, hb]
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork S a (S (.work a)).tail (.work .condition) = []
    rw [setWork_of_ne hac, hcond]
  have hS₁fail : S₁ (.work .failed) = S (.work .failed) := by
    change setWork S a (S (.work a)).tail (.work .failed) = S (.work .failed)
    exact setWork_of_ne haf _
  have hU : setWork S₁ .condition [] = S₁ := setWork_same _ _ _ hS₁cond
  have hfail := pushFailure_exits (setWork S₁ .condition [])
  have hif := ifNonempty_exits_false b (popWork b) pushFailure S₁ hS₁b hS₁cond hfail
  have combined := seq_exits _ _ hpopA hif
  rw [hU] at combined
  have hfailval : Function.update S (.work a) (S (.work a)).tail (.work .failed) =
      S (.work .failed) := by
    simpa [S₁, setWork] using hS₁fail
  simp only [S₁, setWork] at combined
  rw [hfailval] at combined
  simpa [compareBody, setWork, Nat.add_assoc] using combined

private theorem compareLoop_exits (a b : Slot) (m n : ℕ) (S : VStacks)
    (ha : S (.work a) = unary m) (hb : S (.work b) = unary n)
    (hcond : S (.work .condition) = [])
    (hab : a ≠ b) (haf : a ≠ .failed) (hbf : b ≠ .failed)
    (hac : a ≠ .condition) (hbc : b ≠ .condition)
    (hfc : Slot.failed ≠ Slot.condition) :
    let T : ℕ → VStacks := fun i =>
      setWork
        (setWork (setWork S a ((unary m).drop i)) b ((unary n).drop i))
        .failed
        (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed))
    (loopWhile (.work a) someWork (compareBody a b)).Exits S (5 * m + 1)
      (setWork
        (setWork (setWork S a []) b ((unary n).drop m))
        .failed
        (if n < m then unary (m - n) ++ S (.work .failed) else S (.work .failed))) := by
  let T : ℕ → VStacks := fun i =>
    setWork
      (setWork (setWork S a ((unary m).drop i)) b ((unary n).drop i))
      .failed
      (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed))
  have hbody : ∀ i < m, (compareBody a b).Exits (T i) 4 (T (i + 1)) := by
    intro i hi
    have hdropA : ((unary m).drop i) = .one :: ((unary m).drop (i + 1)) := by
      have hpos : m - i = (m - i - 1) + 1 := by omega
      have hm : m - i ≥ 1 := by omega
      simp only [unary, List.drop_replicate]
      have hsub : m - i = (m - i - 1) + 1 := by omega
      conv_lhs => rw [hsub, List.replicate_succ]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
      rw [show m - i - 1 = m - (i + 1) by omega]
    have hTiA : (T i) (.work a) = unary (m - i) := by
      rw [show T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
        (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) from rfl]
      rw [setWork3_a _ _ _ _ _ _ _ hab haf]
      simp [unary, List.drop_replicate]
    have hTiB : (T i) (.work b) = unary (n - i) := by
      rw [show T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
        (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) from rfl]
      rw [setWork3_b _ _ _ _ _ _ _ hbf]
      simp [unary, List.drop_replicate]
    have hTiCond : (T i) (.work .condition) = [] := by
      rw [show T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
        (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) from rfl]
      unfold setWork3
      rw [setWork_of_ne hfc, setWork_of_ne hbc, setWork_of_ne hac, hcond]
    have hAne : (T i) (.work a) ≠ [] := by
      rw [hTiA]
      simp [unary]
      omega
    by_cases hin : i < n
    · have hBne : (T i) (.work b) ≠ [] := by
        rw [hTiB]
        simp [unary]
        omega
      have step := compareBody_exits_true a b (T i) hAne hBne hTiCond hab hac hbc
      have htailA : ((T i) (.work a)).tail = (unary m).drop (i + 1) := by
        rw [show (T i) (.work a) = unary (m - i) by simpa [unary, List.drop_replicate] using hTiA]
        simp only [unary, List.drop_replicate, List.tail_replicate]
        congr 1
      have htailB : ((T i) (.work b)).tail = (unary n).drop (i + 1) := by
        rw [show (T i) (.work b) = unary (n - i) by simpa [unary, List.drop_replicate] using hTiB]
        simp only [unary, List.drop_replicate, List.tail_replicate]
        congr 1
      have htarget : T (i + 1) =
          setWork
            (setWork (T i) a ((T i) (.work a)).tail) b ((T i) (.work b)).tail := by
        have hTprev :
            T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
              (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) := rfl
        have hTnext :
            T (i + 1) = setWork3 S a ((unary m).drop (i + 1))
              b ((unary n).drop (i + 1)) .failed
              (if n < i + 1 then unary (i + 1 - n) ++ S (.work .failed)
                else S (.work .failed)) := rfl
        have hsameFail :
            (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) =
            (if n < i + 1 then unary (i + 1 - n) ++ S (.work .failed)
              else S (.work .failed)) := by
          have hlt : i + 1 ≤ n := by omega
          have h1 : ¬ n < i := by omega
          have h2 : ¬ n < i + 1 := by omega
          simp [h1, h2]
        rw [htailA, htailB]
        rw [hTprev]
        rw [setWork3_override12 _ _ _ _ _ _ _ _ _ hab haf hbf]
        rw [hTnext]
        simp only [hsameFail]
      rw [htarget]
      simpa [compareBody] using step
    · have hBempty : (T i) (.work b) = [] := by
        rw [hTiB]
        simp [unary]
        omega
      have step := compareBody_exits_false a b (T i) hAne hBempty hTiCond
        hab haf hbf hac hbc
      have htailA : ((T i) (.work a)).tail = (unary m).drop (i + 1) := by
        rw [show (T i) (.work a) = unary (m - i) by simpa [unary, List.drop_replicate] using hTiA]
        simp only [unary, List.drop_replicate, List.tail_replicate]
        congr 1
      have hfailTarget :
          (if n < i + 1 then unary (i + 1 - n) ++ S (.work .failed)
            else S (.work .failed)) =
          .one :: (if n < i then unary (i - n) ++ S (.work .failed)
            else S (.work .failed)) := by
        have h1 : n < i + 1 := by omega
        simp only [h1, ite_true]
        by_cases h2 : n < i
        · simp only [h2, ite_true]
          rw [show i + 1 - n = 1 + (i - n) by omega, unary_append 1 (i - n)]
          simp [unary, List.append_assoc]
        · have heq : n = i := by omega
          subst heq
          simp [unary]
      have htarget : T (i + 1) =
          setWork
            (setWork (T i) a ((T i) (.work a)).tail)
            .failed (.one :: (T i) (.work .failed)) := by
        have hTprev :
            T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
              (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) := rfl
        have hTnext :
            T (i + 1) = setWork3 S a ((unary m).drop (i + 1))
              b ((unary n).drop (i + 1)) .failed
              (if n < i + 1 then unary (i + 1 - n) ++ S (.work .failed)
                else S (.work .failed)) := rfl
        have hdropB : (unary n).drop (i + 1) = [] := by
          simp [unary, List.drop_replicate]
          omega
        have hYempty : (unary n).drop i = [] := by
          have h := hBempty
          rw [hTiB] at h
          simpa [unary] using h
        have htailFail : (T i) (.work .failed) =
            (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) := rfl
        rw [hTnext, hdropB, hfailTarget, htailA, htailFail, hTprev, hYempty]
        rw [setWork3_update_a _ _ _ _ _ _ _ _ hab haf hbf]
        rw [setWork3_update_c]
      rw [htarget]
      simpa [compareBody] using step
  have htrue : ∀ i < m, someWork ((T i) (.work a)).head? = true := by
    intro i hi
    have : (T i) (.work a) = unary (m - i) := by
      rw [show T i = setWork3 S a ((unary m).drop i) b ((unary n).drop i) .failed
        (if n < i then unary (i - n) ++ S (.work .failed) else S (.work .failed)) from rfl]
      rw [setWork3_a _ _ _ _ _ _ _ hab haf]
      simp [unary, List.drop_replicate]
    rw [this]
    have hpos : m - i ≠ 0 := by omega
    simp [unary, List.head?_replicate, hpos, someWork]
  have hfalse : someWork ((T m) (.work a)).head? = false := by
    have : (T m) (.work a) = [] := by
      rw [show T m = setWork3 S a ((unary m).drop m) b ((unary n).drop m) .failed
        (if n < m then unary (m - n) ++ S (.work .failed) else S (.work .failed)) from rfl]
      rw [setWork3_a _ _ _ _ _ _ _ hab haf]
      simp [unary]
    rw [this]
    rfl
  have key := loopWhile_exits (.work a) someWork (compareBody a b) m T
    (fun _ => 4) hbody htrue hfalse
  have hsteps : loopSteps (fun _ : ℕ => 4) m = 5 * m + 1 := by
    rw [loopSteps_eq_sum]
    simp
    omega
  rw [hsteps] at key
  have hT0 : T 0 = S := by
    have hA : (unary m).drop 0 = S (.work a) := by rw [List.drop_zero, ha]
    have hB : (unary n).drop 0 = S (.work b) := by rw [List.drop_zero, hb]
    have hF :
        (if n < 0 then unary (0 - n) ++ S (.work .failed) else S (.work .failed)) =
          S (.work .failed) := by simp
    simp only [T, hA, hB, hF]
    exact setWork3_self S a b .failed haf hbf hab
  rw [hT0] at key
  simpa [T, unary, List.drop_replicate] using key

theorem compareCounts_exits_equal (a b : Slot) (m : ℕ) (S : VStacks)
    (ha : S (.work a) = unary m) (hb : S (.work b) = unary m)
    (hcond : S (.work .condition) = [])
    (hab : a ≠ b) (haf : a ≠ .failed) (hbf : b ≠ .failed)
    (hac : a ≠ .condition) (hbc : b ≠ .condition)
    (hfc : Slot.failed ≠ Slot.condition) :
    (compareCounts a b).Exits S (5 * m + 4)
      (setWork (setWork (setWork S a []) b []) .failed (S (.work .failed))) := by
  have loop := compareLoop_exits a b m m S ha hb hcond hab haf hbf hac hbc hfc
  let S₁ : VStacks :=
    setWork (setWork (setWork S a []) b []) .failed (S (.work .failed))
  have hloop : (loopWhile (.work a) someWork (compareBody a b)).Exits S (5 * m + 1) S₁ := by
    have := loop
    simpa [S₁, unary, hcond, setWork, Function.update, List.drop_replicate] using this
  have hS₁b : S₁ (.work b) = [] := by
    change setWork3 S a [] b [] .failed (S (.work .failed)) (.work b) = []
    rw [setWork3_b _ _ _ _ _ _ _ hbf]
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork3 S a [] b [] .failed (S (.work .failed)) (.work .condition) = []
    unfold setWork3
    rw [setWork_of_ne hfc, setWork_of_ne hbc, setWork_of_ne hac, hcond]
  have hskip := vSkip_exits (setWork S₁ .condition [])
  have hif := ifNonempty_exits_false b pushFailure vSkip S₁ hS₁b hS₁cond
    (by simpa [setWork] using hskip)
  have combined := seq_exits _ _ hloop hif
  have hU₁ : Function.update S₁ (.work .condition) [] = S₁ := by
    simpa [setWork] using setWork_same S₁ .condition [] hS₁cond
  rw [hU₁] at combined
  simpa [compareCounts, S₁, setWork, Nat.add_assoc] using combined

theorem compareCounts_exits_left_longer (a b : Slot) (m n : ℕ) (S : VStacks)
    (ha : S (.work a) = unary m) (hb : S (.work b) = unary n)
    (hcond : S (.work .condition) = [])
    (hlen : n ≤ m)
    (hab : a ≠ b) (haf : a ≠ .failed) (hbf : b ≠ .failed)
    (hac : a ≠ .condition) (hbc : b ≠ .condition)
    (hfc : Slot.failed ≠ Slot.condition) :
    (compareCounts a b).Exits S (5 * m + 4)
      (setWork (setWork (setWork S a []) b []) .failed
        (unary (m - n) ++ S (.work .failed))) := by
  have loop := compareLoop_exits a b m n S ha hb hcond hab haf hbf hac hbc hfc
  let S₁ : VStacks :=
    setWork (setWork (setWork S a []) b []) .failed
      (unary (m - n) ++ S (.work .failed))
  have hloop : (loopWhile (.work a) someWork (compareBody a b)).Exits S
      (5 * m + 1) S₁ := by
    have hdrop : (unary n).drop m = [] := by simp [unary, List.drop_replicate]; omega
    have hfail :
        (if n < m then unary (m - n) ++ S (.work .failed)
          else S (.work .failed)) =
        unary (m - n) ++ S (.work .failed) := by
      split_ifs with h
      · rfl
      · have hm : m - n = 0 := by omega
        simp [hm, unary]
    have hloop := loop
    rw [hdrop, hfail] at hloop
    simpa [S₁, setWork, unary, List.append_nil] using hloop
  have hS₁b : S₁ (.work b) = [] := by
    change setWork3 S a [] b [] .failed
      (unary (m - n) ++ S (.work .failed)) (.work b) = []
    rw [setWork3_b _ _ _ _ _ _ _ hbf]
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork3 S a [] b [] .failed
      (unary (m - n) ++ S (.work .failed)) (.work .condition) = []
    unfold setWork3
    rw [setWork_of_ne hfc, setWork_of_ne hbc, setWork_of_ne hac, hcond]
  have hskip := vSkip_exits (setWork S₁ .condition [])
  have hif := ifNonempty_exits_false b pushFailure vSkip S₁ hS₁b hS₁cond
    (by simpa [setWork] using hskip)
  have combined := seq_exits _ _ hloop hif
  have hU₁ : Function.update S₁ (.work .condition) [] = S₁ := by
    simpa [setWork] using setWork_same S₁ .condition [] hS₁cond
  rw [hU₁] at combined
  simpa [compareCounts, S₁, setWork, Nat.add_assoc] using combined

theorem compareCounts_exits_right_longer (a b : Slot) (m n : ℕ) (S : VStacks)
    (ha : S (.work a) = unary m) (hb : S (.work b) = unary n)
    (hcond : S (.work .condition) = [])
    (hlen : m < n)
    (hab : a ≠ b) (haf : a ≠ .failed) (hbf : b ≠ .failed)
    (hac : a ≠ .condition) (hbc : b ≠ .condition)
    (hfc : Slot.failed ≠ Slot.condition) :
    ∃ S', (compareCounts a b).Exits S (5 * m + 4) S' ∧
      S' = setWork3 S a [] b ((unary n).drop m) .failed (.one :: S (.work .failed)) := by
  have loop := compareLoop_exits a b m n S ha hb hcond hab haf hbf hac hbc hfc
  let S₁ : VStacks :=
    setWork (setWork (setWork S a []) b ((unary n).drop m)) .failed
      (S (.work .failed))
  have hloop : (loopWhile (.work a) someWork (compareBody a b)).Exits S
      (5 * m + 1) S₁ := by
    have hloop := loop
    have hfail : ¬ n < m := by omega
    simp only [hfail, ite_false] at hloop
    simpa [S₁, setWork, Function.update] using hloop
  have hdrop : (unary n).drop m = unary (n - m) := by
    simp [unary, List.drop_replicate]
  have hS₁b : S₁ (.work b) = unary (n - m) := by
    change setWork3 S a [] b ((unary n).drop m) .failed
      (S (.work .failed)) (.work b) = unary (n - m)
    rw [setWork3_b _ _ _ _ _ _ _ hbf]
    exact hdrop
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork3 S a [] b ((unary n).drop m) .failed
      (S (.work .failed)) (.work .condition) = []
    unfold setWork3
    rw [setWork_of_ne hfc, setWork_of_ne hbc, setWork_of_ne hac, hcond]
  have hbne : S₁ (.work b) ≠ [] := by
    rw [hS₁b]
    simp [unary]
    omega
  have hpush := pushFailure_exits (setWork S₁ .condition [])
  have hif := ifNonempty_exits_true b pushFailure vSkip S₁ hbne hS₁cond
    hpush
  have hcomb := seq_exits _ _ hloop hif
  let S' : VStacks :=
    setWork3 S a [] b ((unary n).drop m) .failed (.one :: S (.work .failed))
  refine ⟨S', ?_, rfl⟩
  · have hU₁ : Function.update S₁ (.work .condition) [] = S₁ := by
      simpa [setWork] using setWork_same S₁ .condition [] hS₁cond
    change
      (seq (loopWhile (.work a) someWork (compareBody a b))
        (ifNonempty b pushFailure vSkip)).Exits S (5 * m + 4)
        (Function.update (Function.update S₁ (.work .condition) [])
          (.work .failed) (.one :: S (.work .failed))) at hcomb
    rw [hU₁] at hcomb
    simpa [compareCounts, S₁, S', setWork3, setWork] using hcomb

/-! ## Indexed certificate lookup -/

/-- Drop `m` symbols from `target` using a copy of the unary count in `cnt`.
The caller guarantees `m` does not exceed the target length. -/
def dropByCount (cnt target : Slot) : VRoutine :=
  loopWhile (.work cnt) someWork
    (seq (popWork cnt) (ifNonempty target (popWork target) pushFailure))

theorem dropByCount_exits (cnt target : Slot) (m : ℕ)
    (xs : List WorkSym) (S : VStacks)
    (hcnt : S (.work cnt) = unary m)
    (htarget : S (.work target) = xs)
    (hlen : m ≤ xs.length)
    (hcond : S (.work .condition) = [])
    (hct : cnt ≠ target)
    (hcc : cnt ≠ .condition) (htc : target ≠ .condition) :
    (dropByCount cnt target).Exits S (5 * m + 1)
      (setWork (setWork S cnt []) target (xs.drop m)) := by
  let T : ℕ → VStacks := fun i =>
    setWork (setWork S cnt ((unary m).drop i)) target (xs.drop i)
  have hbody : ∀ i < m, (seq (popWork cnt) (ifNonempty target (popWork target) pushFailure)).Exits
      (T i) 4 (T (i + 1)) := by
    intro i hi
    have htiCnt : (T i) (.work cnt) = unary (m - i) := by
      simp [T, setWork, unary, List.drop_replicate, hct]
    have htiTarget : (T i) (.work target) = xs.drop i := by
      simp [T, setWork, hct]
    have htiCond : (T i) (.work .condition) = [] := by
      simp [T, setWork, hcond, hcc, htc]
    have hcntNonempty : (T i) (.work cnt) ≠ [] := by
      rw [htiCnt]
      simp [unary]
      omega
    have hxpos : i < xs.length := by omega
    have htargetNonempty : (T i) (.work target) ≠ [] := by
      rw [htiTarget]
      apply List.ne_nil_of_length_pos
      rw [List.length_drop]
      omega
    have hpopCnt := popWork_exits cnt (T i)
    let S₁ := setWork (T i) cnt ((T i) (.work cnt)).tail
    have hS₁target : S₁ (.work target) = xs.drop i := by
      simp [S₁, setWork, hct, htiTarget]
    have hS₁cond : S₁ (.work .condition) = [] := by
      simp [S₁, setWork, htiCond, hcc]
    have hU : setWork S₁ .condition [] = S₁ := setWork_same _ _ _ hS₁cond
    have hpopTarget := popWork_exits target (setWork S₁ .condition [])
    have hpopTarget' : (popWork target).Exits (setWork S₁ .condition []) 1
        (setWork S₁ target (xs.drop (i + 1))) := by
      have htail : (S₁ (.work target)).tail = xs.drop (i + 1) := by
        rw [hS₁target, List.drop_eq_getElem_cons hxpos, List.tail_cons]
      have hUfunc : Function.update S₁ (.work .condition) [] = S₁ := by
        simpa [setWork] using hU
      have htailAdjust :
          (Function.update S₁ (.work .condition) [] (.work target)).tail =
            xs.drop (i + 1) := by
        rw [hUfunc]
        exact htail
      have hpopTarget'' := hpopTarget
      simp only [setWork, htailAdjust] at hpopTarget''
      have hbase :
          Function.update (Function.update S₁ (.work .condition) []) (.work target)
              (xs.drop (i + 1)) =
            Function.update S₁ (.work target) (xs.drop (i + 1)) := by
        rw [hUfunc]
      rw [hbase] at hpopTarget''
      exact hpopTarget''
    have hS₁targetNonempty : S₁ (.work target) ≠ [] := by
      rw [hS₁target]
      apply List.ne_nil_of_length_pos
      rw [List.length_drop]
      omega
    have hif := ifNonempty_exits_true target (popWork target) pushFailure S₁
      hS₁targetNonempty hS₁cond hpopTarget'
    have hcombined := seq_exits _ _ hpopCnt hif
    have hnextCnt : ((T i) (.work cnt)).tail = (unary m).drop (i + 1) := by
      rw [htiCnt]
      simp only [unary, List.drop_replicate]
      rw [show m - i = (m - (i + 1)) + 1 by omega,
        List.replicate_succ, List.tail_cons]
    have htargetEq :
        setWork S₁ target (xs.drop (i + 1)) = T (i + 1) := by
      funext k
      rcases k with _ | _ | ⟨s⟩
      · simp [T, S₁, setWork]
      · simp [T, S₁, setWork]
      · by_cases hs : s = cnt
        · subst hs
          simp [T, S₁, setWork, hnextCnt, hct, Ne.symm hct]
        · by_cases hst : s = target
          · subst hst
            simp [T, S₁, setWork, hs, hct, Ne.symm hct]
          · by_cases hsc : s = .condition
            · subst hsc
              simp [T, S₁, setWork, htiCond, hs, hst, hct, Ne.symm hct]
            · simp [T, S₁, setWork, htiTarget, hs, hst, hsc]
    rw [← htargetEq]
    simpa [setWork, hU] using hcombined
  have htrue : ∀ i < m, someWork ((T i) (.work cnt)).head? = true := by
    intro i hi
    have : (T i) (.work cnt) = unary (m - i) := by
      simp [T, setWork, unary, List.drop_replicate, hct]
    rw [this]
    have hpos : m - i ≠ 0 := by omega
    simp [unary, List.head?_replicate, hpos, someWork]
  have hfalse : someWork ((T m) (.work cnt)).head? = false := by
    have : (T m) (.work cnt) = [] := by simp [T, setWork, hct]
    rw [this]
    rfl
  have key := loopWhile_exits (.work cnt) someWork
    (seq (popWork cnt) (ifNonempty target (popWork target) pushFailure)) m T
    (fun _ => 4) hbody htrue hfalse
  have hsteps : loopSteps (fun _ : ℕ => 4) m = 5 * m + 1 := by
    rw [loopSteps_eq_sum]; simp; omega
  rw [hsteps] at key
  have hT0 : T 0 = S := by
    simp only [T, List.drop_zero]
    rw [← hcnt, ← htarget]
    rw [setWork_same _ cnt (S (.work cnt)) rfl,
      setWork_same _ target (S (.work target)) rfl]
  rw [hT0] at key
  simpa [dropByCount, T, setWork, unary] using key

/-- Consume a certificate bit and add one to `sum` when it is true. -/
def consumeNeighborBit : VRoutine :=
  dispatch (.work .bitTemp) fun
    | .bit true => pushCount .sum 1
    | .bit false => vSkip
    | _ => pushFailure

theorem consumeNeighborBit_exits_true (rest : List WorkSym) (S : VStacks)
    (hhead : S (.work .bitTemp) = .bit true :: rest) :
    consumeNeighborBit.Exits S 2
      (setWork (setWork S .bitTemp rest) .sum (.one :: S (.work .sum))) := by
  have hhandler := pushCount_exits .sum 1 (Function.update S (.work .bitTemp) rest)
  have := dispatch_exits (Γ := Alphabet) (.work .bitTemp)
    (fun
      | .bit true => pushCount .sum 1
      | .bit false => vSkip
      | _ => pushFailure)
    S (.bit true) rest hhead hhandler
  simpa [consumeNeighborBit, setWork, pushCount, unary] using this

theorem consumeNeighborBit_exits_false (rest : List WorkSym) (S : VStacks)
    (hhead : S (.work .bitTemp) = .bit false :: rest) :
    consumeNeighborBit.Exits S 2 (setWork S .bitTemp rest) := by
  have hhandler := vSkip_exits (Function.update S (.work .bitTemp) rest)
  have := dispatch_exits (Γ := Alphabet) (.work .bitTemp)
    (fun
      | .bit true => pushCount .sum 1
      | .bit false => vSkip
      | _ => pushFailure)
    S (.bit false) rest hhead hhandler
  simpa [consumeNeighborBit, setWork] using this

/-- Consume the mine bit of the current clue cell, which must be false. -/
def consumeFalseBit : VRoutine :=
  dispatch (.work .bitTemp) fun
    | .bit true => pushFailure
    | .bit false => vSkip
    | _ => pushFailure

theorem consumeFalseBit_exits_true (rest : List WorkSym) (S : VStacks)
    (hhead : S (.work .bitTemp) = .bit true :: rest) :
    consumeFalseBit.Exits S 2
      (setWork (setWork S .bitTemp rest) .failed (.one :: S (.work .failed))) := by
  have hhandler := pushFailure_exits (Function.update S (.work .bitTemp) rest)
  have := dispatch_exits (Γ := Alphabet) (.work .bitTemp)
    (fun
      | .bit true => pushFailure
      | .bit false => vSkip
      | _ => pushFailure)
    S (.bit true) rest hhead hhandler
  simpa [consumeFalseBit, setWork] using this

theorem consumeFalseBit_exits_false (rest : List WorkSym) (S : VStacks)
    (hhead : S (.work .bitTemp) = .bit false :: rest) :
    consumeFalseBit.Exits S 2 (setWork S .bitTemp rest) := by
  have hhandler := vSkip_exits (Function.update S (.work .bitTemp) rest)
  have := dispatch_exits (Γ := Alphabet) (.work .bitTemp)
    (fun
      | .bit true => pushFailure
      | .bit false => vSkip
      | _ => pushFailure)
    S (.bit false) rest hhead hhandler
  simpa [consumeFalseBit, setWork] using this

/-- Copy the mine list and unary-drop `m` entries from the copy: this leaves
the suffix beginning at index `m` on `bitTemp`, preserving the source. -/
def prepareLookup (indexSlot : Slot) : VRoutine :=
  seq (copyCount .witness .bitTemp .scratch)
    (seq (copyCount indexSlot .tempCount .scratch)
      (dropByCount .tempCount .bitTemp))

theorem prepareLookup_exits (indexSlot : Slot) (bits : List Bool) (m : ℕ)
    (S : VStacks)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work indexSlot) = unary m)
    (hlen : m ≤ bits.length)
    (hbit : S (.work .bitTemp) = [])
    (htmp : S (.work .tempCount) = [])
    (hscr : S (.work .scratch) = [])
    (hcond : S (.work .condition) = [])
    (hi_w : indexSlot ≠ .witness) (hi_t : indexSlot ≠ .tempCount)
    (hi_b : indexSlot ≠ .bitTemp) (hi_s : indexSlot ≠ .scratch)
    (hi_c : indexSlot ≠ .condition)
    (hw_t : Slot.witness ≠ Slot.tempCount) (hw_b : Slot.witness ≠ Slot.bitTemp)
    (hw_s : Slot.witness ≠ Slot.scratch) (hw_c : Slot.witness ≠ Slot.condition)
    (ht_b : Slot.tempCount ≠ Slot.bitTemp) (ht_s : Slot.tempCount ≠ Slot.scratch)
    (ht_c : Slot.tempCount ≠ Slot.condition)
    (hb_s : Slot.bitTemp ≠ Slot.scratch) (hb_c : Slot.bitTemp ≠ Slot.condition)
    (hs_c : Slot.scratch ≠ Slot.condition) :
    (prepareLookup indexSlot).Exits S (4 * bits.length + 9 * m + 5)
      (setWork
        (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
        .tempCount []) := by
  have hcopyW := copyCount_exits .witness .bitTemp .scratch hw_b hw_s hb_s S hscr
  rw [hwit, hbit] at hcopyW
  let S₁ := setWork S .bitTemp ((bits.map WorkSym.bit) ++ [])
  have hS₁bit : S₁ (.work .bitTemp) = bits.map WorkSym.bit := by simp [S₁, setWork]
  have hS₁idx : S₁ (.work indexSlot) = unary m := by
    change setWork S .bitTemp ((bits.map WorkSym.bit) ++ []) (.work indexSlot) = unary m
    rw [setWork_of_ne (Ne.symm hi_b)]
    exact hidx
  have hS₁tmp : S₁ (.work .tempCount) = [] := by
    change setWork S .bitTemp ((bits.map WorkSym.bit) ++ []) (.work .tempCount) = []
    rw [setWork_of_ne (Ne.symm ht_b), htmp]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S .bitTemp ((bits.map WorkSym.bit) ++ []) (.work .scratch) = []
    rw [setWork_of_ne hb_s, hscr]
  have hcopyI := copyCount_exits indexSlot .tempCount .scratch hi_t hi_s ht_s S₁ hS₁scr
  rw [hS₁idx, hS₁tmp] at hcopyI
  let S₂ := setWork S₁ .tempCount (unary m ++ [])
  have hS₂cnt : S₂ (.work .tempCount) = unary m := by simp [S₂, setWork]
  have hS₂bit : S₂ (.work .bitTemp) = bits.map WorkSym.bit := by
    change setWork S₁ .tempCount (unary m ++ []) (.work .bitTemp) = bits.map WorkSym.bit
    rw [setWork_of_ne ht_b]
    exact hS₁bit
  have hS₂scr : S₂ (.work .scratch) = [] := by
    change setWork S₁ .tempCount (unary m ++ []) (.work .scratch) = []
    rw [setWork_of_ne ht_s]
    exact hS₁scr
  have hS₂cond : S₂ (.work .condition) = [] := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit) ++ []))
      .tempCount (unary m ++ []) (.work .condition) = []
    rw [setWork_of_ne ht_c, setWork_of_ne hb_c, hcond]
  have hdrop := dropByCount_exits .tempCount .bitTemp m
    (bits.map WorkSym.bit) S₂ hS₂cnt hS₂bit
    (by simpa [List.length_map] using hlen) hS₂cond
    ht_b ht_c hb_c
  have hcombined := seq_exits _ _ hcopyW (seq_exits _ _ hcopyI hdrop)
  have hfinal :
      setWork (setWork S₂ .tempCount []) .bitTemp
        ((bits.map WorkSym.bit).drop m) =
      (setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []) := by
    simp only [S₂, S₁]
    rw [setWork_idem]
    rw [setWork_comm ht_b]
    rw [setWork_idem]
  rw [hfinal] at hcombined
  have hcost :
      4 * (bits.map WorkSym.bit).length + 2 +
        (4 * (unary m).length + 2 + (5 * m + 1)) =
      4 * bits.length + 9 * m + 5 := by
    simp [unary]
    omega
  unfold prepareLookup
  convert hcombined using 1
  rw [List.length_map, unary_length]
  ring

def lookupSlots : List Slot :=
  [.index, .aboveIndex, .belowIndex, .tempCount3,
   .previousIndex, .abovePrevious, .belowPrevious]

theorem prepareLookup_slot_exits (indexSlot : Slot) (bits : List Bool) (m : ℕ)
    (S : VStacks) (hm : m < bits.length) (hslot : indexSlot ∈ lookupSlots)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work indexSlot) = unary m)
    (hbit : S (.work .bitTemp) = [])
    (htmp : S (.work .tempCount) = [])
    (hscr : S (.work .scratch) = [])
    (hcond : S (.work .condition) = []) :
    (prepareLookup indexSlot).Exits S (4 * bits.length + 9 * m + 5)
      (setWork
        (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
        .tempCount []) := by
  simp [lookupSlots] at hslot
  rcases hslot with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine prepareLookup_exits _ bits m S hwit hidx (Nat.le_of_lt hm) hbit htmp hscr hcond
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide

/-- Look up certificate bit `m` and add one to the adjacent-mine counter when
it is set. -/
def addBitAtIndex (indexSlot : Slot) : VRoutine :=
  seq (prepareLookup indexSlot)
    (seq consumeNeighborBit (drainWork .bitTemp))

theorem addBitAtIndex_exits (indexSlot : Slot) (bits : List Bool) (m : ℕ)
    (S : VStacks) (hm : m < bits.length) (hslot : indexSlot ∈ lookupSlots)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work indexSlot) = unary m)
    (hbit : S (.work .bitTemp) = [])
    (htmp : S (.work .tempCount) = [])
    (hscr : S (.work .scratch) = [])
    (hcond : S (.work .condition) = []) :
    (addBitAtIndex indexSlot).Exits S (6 * bits.length + 7 * m + 6)
      (setWork
        (setWork
          (setWork S .bitTemp [])
          .tempCount [])
        .sum
        (if bits[m] then .one :: S (.work .sum) else S (.work .sum))) := by
  have hprep := prepareLookup_slot_exits indexSlot bits m S hm hslot
    hwit hidx hbit htmp hscr hcond
  unfold addBitAtIndex
  let S₁ := setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
  have hS₁bit : S₁ (.work .bitTemp) =
      WorkSym.bit bits[m] :: (bits.drop (m + 1)).map WorkSym.bit := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
      (.work .bitTemp) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.bitTemp)]
    rw [setWork_self]
    have hdrop := congrArg (List.map WorkSym.bit) (List.drop_eq_getElem_cons hm)
    simp only [List.map_cons, List.getElem_map] at hdrop
    rw [List.map_drop] at hdrop
    exact hdrop
  have hS₁cond : S₁ (.work .condition) = [] := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
      (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.condition),
      setWork_of_ne (by decide : Slot.bitTemp ≠ Slot.condition), hcond]
  have hS₁sum : S₁ (.work .sum) = S (.work .sum) := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
      (.work .sum) = S (.work .sum)
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.sum),
      setWork_of_ne (by decide : Slot.bitTemp ≠ Slot.sum)]
  cases hb : bits[m]
  · have hconsume := consumeNeighborBit_exits_false
      ((bits.drop (m + 1)).map WorkSym.bit) S₁ (by simpa [hb] using hS₁bit)
    have hS₂bit : (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        (.work .bitTemp) = (bits.drop (m + 1)).map WorkSym.bit := by
      rw [setWork_self]
    have hdrain := drainWork_exits .bitTemp
      (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
    rw [hS₂bit] at hdrain
    have hct := seq_exits _ _ hconsume hdrain
    rw [setWork_idem] at hct
    rw [show S₁ = setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
      .tempCount [] from rfl] at hct
    rw [setWork_comm (by decide : Slot.tempCount ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    have hsumC :
        setWork (setWork S .bitTemp []) .tempCount [] (.work .sum) = S (.work .sum) := by
      rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.sum),
        setWork_of_ne (by decide : Slot.bitTemp ≠ Slot.sum)]
    have hsumSame := setWork_same
      (setWork (setWork S .bitTemp []) .tempCount []) .sum (S (.work .sum)) hsumC
    simp only [Bool.false_eq_true, ite_false]
    rw [hsumSame]
    have hstep := seq_exits _ _ hprep hct
    convert hstep using 1
    simp only [List.length_map, List.length_drop]
    omega
  · have hconsume := consumeNeighborBit_exits_true
      ((bits.drop (m + 1)).map WorkSym.bit) S₁ (by simpa [hb] using hS₁bit)
    have hS₂bit : (setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .sum (.one :: S₁ (.work .sum))) (.work .bitTemp) = (bits.drop (m + 1)).map WorkSym.bit := by
      change setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .sum (.one :: S₁ (.work .sum)) (.work .bitTemp) = _
      rw [setWork_of_ne (by decide : Slot.sum ≠ Slot.bitTemp)]
      rw [setWork_self]
    have hdrain := drainWork_exits .bitTemp
      (setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .sum (.one :: S₁ (.work .sum)))
    rw [hS₂bit] at hdrain
    have hct := seq_exits _ _ hconsume hdrain
    have hsumEq : S₁ (.work .sum) = S (.work .sum) := hS₁sum
    rw [hsumEq] at hct
    rw [setWork_comm (by decide : Slot.sum ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    rw [show S₁ = setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
      .tempCount [] from rfl] at hct
    rw [setWork_comm (by decide : Slot.tempCount ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    simp only [ite_true]
    have hstep := seq_exits _ _ hprep hct
    convert hstep using 1
    simp only [List.length_map, List.length_drop]
    have hs : bits.length - (m + 1) + (m + 1) = bits.length :=
      Nat.sub_add_cancel (by omega)
    rw [← hs]
    omega

/-- Check that the mine bit at `indexSlot` is false; setting it records a
failure. -/
def checkFalseAtIndex (indexSlot : Slot) : VRoutine :=
  seq (prepareLookup indexSlot)
    (seq consumeFalseBit (drainWork .bitTemp))

theorem checkFalseAtIndex_exits (indexSlot : Slot) (bits : List Bool) (m : ℕ)
    (S : VStacks) (hm : m < bits.length) (hslot : indexSlot ∈ lookupSlots)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work indexSlot) = unary m)
    (hbit : S (.work .bitTemp) = [])
    (htmp : S (.work .tempCount) = [])
    (hscr : S (.work .scratch) = [])
    (hcond : S (.work .condition) = []) :
    (checkFalseAtIndex indexSlot).Exits S (6 * bits.length + 7 * m + 6)
      (setWork
        (setWork
          (setWork S .bitTemp [])
          .tempCount [])
        .failed
        (if bits[m] then .one :: S (.work .failed) else S (.work .failed))) := by
  have hprep := prepareLookup_slot_exits indexSlot bits m S hm hslot
    hwit hidx hbit htmp hscr hcond
  unfold checkFalseAtIndex
  let S₁ := setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
  have hS₁bit : S₁ (.work .bitTemp) =
      WorkSym.bit bits[m] :: (bits.drop (m + 1)).map WorkSym.bit := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
      (.work .bitTemp) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.bitTemp), setWork_self]
    have hdrop := congrArg (List.map WorkSym.bit) (List.drop_eq_getElem_cons hm)
    simp only [List.map_cons] at hdrop
    rw [List.map_drop] at hdrop
    exact hdrop
  have hS₁fail : S₁ (.work .failed) = S (.work .failed) := by
    change setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m)) .tempCount []
      (.work .failed) = S (.work .failed)
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.failed),
      setWork_of_ne (by decide : Slot.bitTemp ≠ Slot.failed)]
  cases hb : bits[m]
  · have hconsume := consumeFalseBit_exits_false
      ((bits.drop (m + 1)).map WorkSym.bit) S₁ (by simpa [hb] using hS₁bit)
    have hS₂bit : (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        (.work .bitTemp) = (bits.drop (m + 1)).map WorkSym.bit := by
      rw [setWork_self]
    have hdrain := drainWork_exits .bitTemp
      (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
    rw [hS₂bit] at hdrain
    have hct := seq_exits _ _ hconsume hdrain
    rw [setWork_idem] at hct
    rw [show S₁ = setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
      .tempCount [] from rfl] at hct
    rw [setWork_comm (by decide : Slot.tempCount ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    have hfailC :
        setWork (setWork S .bitTemp []) .tempCount [] (.work .failed) =
          S (.work .failed) := by
      rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.failed),
        setWork_of_ne (by decide : Slot.bitTemp ≠ Slot.failed)]
    have hfailSame := setWork_same
      (setWork (setWork S .bitTemp []) .tempCount []) .failed
      (S (.work .failed)) hfailC
    simp only [Bool.false_eq_true, ite_false]
    rw [hfailSame]
    have hstep := seq_exits _ _ hprep hct
    convert hstep using 1
    simp only [List.length_map, List.length_drop]
    omega
  · have hconsume := consumeFalseBit_exits_true
      ((bits.drop (m + 1)).map WorkSym.bit) S₁ (by simpa [hb] using hS₁bit)
    have hS₂bit : (setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .failed (.one :: S₁ (.work .failed))) (.work .bitTemp) =
          (bits.drop (m + 1)).map WorkSym.bit := by
      change setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .failed (.one :: S₁ (.work .failed)) (.work .bitTemp) = _
      rw [setWork_of_ne (by decide : Slot.failed ≠ Slot.bitTemp), setWork_self]
    have hdrain := drainWork_exits .bitTemp
      (setWork (setWork S₁ .bitTemp ((bits.drop (m + 1)).map WorkSym.bit))
        .failed (.one :: S₁ (.work .failed)))
    rw [hS₂bit] at hdrain
    have hct := seq_exits _ _ hconsume hdrain
    have hfailEq : S₁ (.work .failed) = S (.work .failed) := hS₁fail
    rw [hfailEq] at hct
    rw [setWork_comm (by decide : Slot.failed ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    rw [show S₁ = setWork (setWork S .bitTemp ((bits.map WorkSym.bit).drop m))
      .tempCount [] from rfl] at hct
    rw [setWork_comm (by decide : Slot.tempCount ≠ Slot.bitTemp)] at hct
    rw [setWork_idem] at hct
    simp only [ite_true]
    have hstep := seq_exits _ _ hprep hct
    convert hstep using 1
    simp only [List.length_map, List.length_drop]
    have hs : bits.length - (m + 1) + (m + 1) = bits.length :=
      Nat.sub_add_cancel (by omega)
    rw [← hs]
    omega

/-! ## Bounded-exit composition -/

def Within (r : VRoutine) (S S' : VStacks) (bound : ℕ) : Prop :=
  ∃ n, r.Exits S n S' ∧ n ≤ bound

theorem within_of_exits {r : VRoutine} {S S' : VStacks} {n bound : ℕ}
    (h : r.Exits S n S') (hn : n ≤ bound) : Within r S S' bound :=
  ⟨n, h, hn⟩

theorem within_mono {r : VRoutine} {S S' : VStacks} {B B' : ℕ}
    (h : Within r S S' B) (hle : B ≤ B') : Within r S S' B' := by
  rcases h with ⟨n, hrun, hn⟩
  exact ⟨n, hrun, hn.trans hle⟩

theorem within_seq {r₁ r₂ : VRoutine} {S S₁ S₂ : VStacks} {B₁ B₂ : ℕ}
    (h₁ : Within r₁ S S₁ B₁) (h₂ : Within r₂ S₁ S₂ B₂) :
    Within (seq r₁ r₂) S S₂ (B₁ + B₂) := by
  rcases h₁ with ⟨n₁, h₁, b₁⟩
  rcases h₂ with ⟨n₂, h₂, b₂⟩
  exact within_of_exits (seq_exits _ _ h₁ h₂) (by omega)

theorem within_ifNonempty_true {src : Slot} {r₁ r₂ : VRoutine}
    {S S' : VStacks} {n B : ℕ}
    (hs : S (.work src) ≠ [])
    (hc : S (.work .condition) = [])
    (h : r₁.Exits (setWork S .condition []) n S') (hn : n ≤ B) :
    Within (ifNonempty src r₁ r₂) S S' (B + 2) :=
  within_of_exits (ifNonempty_exits_true src r₁ r₂ S hs hc h) (by omega)

theorem within_ifNonempty_false {src : Slot} {r₁ r₂ : VRoutine}
    {S S' : VStacks} {n B : ℕ}
    (hs : S (.work src) = [])
    (hc : S (.work .condition) = [])
    (h : r₂.Exits (setWork S .condition []) n S') (hn : n ≤ B) :
    Within (ifNonempty src r₁ r₂) S S' (B + 2) :=
  within_of_exits (ifNonempty_exits_false src r₁ r₂ S hs hc h) (by omega)

theorem within_dispatch {k : Stack} [Fintype (Alphabet k)] [DecidableEq (Alphabet k)]
    (handlers : Alphabet k → VRoutine) {S S' : VStacks} {symbol : Alphabet k}
    {rest : List (Alphabet k)} {B : ℕ}
    (hk : S k = symbol :: rest)
    (h : Within (handlers symbol) (Function.update S k rest) S' B) :
    Within (dispatch k handlers) S S' (B + 1) := by
  rcases h with ⟨n, h, hn⟩
  exact within_of_exits (dispatch_exits k handlers S symbol rest hk h) (by omega)

theorem within_loopWhile {k : Stack}
    (test : Option (Alphabet k) → Bool) (body : VRoutine) (m B : ℕ)
    (S : ℕ → VStacks)
    (hbody : ∀ i < m, Within body (S i) (S (i + 1)) B)
    (htrue : ∀ i < m, test (S i k).head? = true)
    (hfalse : test (S m k).head? = false) :
    Within (loopWhile k test body) (S 0) (S m) (m * B + m + 1) := by
  let c : ℕ → ℕ := fun i =>
    if hi : i < m then Classical.choose (hbody i hi) else 0
  have hc : ∀ i < m, body.Exits (S i) (c i) (S (i + 1)) := by
    intro i hi
    have hs := Classical.choose_spec (hbody i hi)
    simpa [c, hi] using hs.1
  have hle : ∀ i < m, c i ≤ B := by
    intro i hi
    have hs := Classical.choose_spec (hbody i hi)
    simpa [c, hi] using hs.2
  have hrun := loopWhile_exits k test body m S c hc htrue hfalse
  have hsum : loopSteps c m ≤ m * B + m + 1 := by
    have hloop : loopSteps c m = ((List.range m).map fun i => c i + 1).sum + 1 :=
      loopSteps_eq_sum c m
    rw [hloop]
    have hsumLe : ((List.range m).map fun i => c i + 1).sum ≤ m * (B + 1) := by
      calc
        ((List.range m).map fun i => c i + 1).sum
            ≤ ((List.range m).map fun _ => B + 1).sum := by
              apply List.sum_le_sum
              intro i hi
              have hi' : i < m := List.mem_range.mp hi
              exact Nat.add_le_add_right (hle i hi') 1
        _ = m * (B + 1) := by simp
    have hmul : m * (B + 1) = m * B + m := by ring
    omega
  exact within_of_exits hrun (by omega)

/-! ## Neighbor index preparation -/

def preparePlusOne (src dst : Slot) : VRoutine :=
  seq (drainWork dst)
    (seq (copyCount src dst .scratch) (pushCount dst 1))

def prepareMinusOne (src dst : Slot) : VRoutine :=
  seq (drainWork dst)
    (seq (copyCount src dst .scratch) (popWork dst))

def prepareAddCols (base cols dst : Slot) : VRoutine :=
  seq (drainWork dst)
    (seq (copyCount base dst .scratch) (copyCount cols dst .scratch))

def prepareSubCols (base cols dst tmp : Slot) : VRoutine :=
  seq (drainWork dst)
    (seq (copyCount base dst .scratch)
      (seq (copyCount cols tmp .scratch)
        (dropByCount tmp dst)))

theorem preparePlusOne_exits (src dst : Slot) (m : ℕ) (S : VStacks)
    (hsrc : S (.work src) = unary m)
    (hscr : S (.work .scratch) = [])
    (hsd : src ≠ dst) (hss : src ≠ .scratch) (hds : dst ≠ .scratch) :
    (preparePlusOne src dst).Exits S (2 * (S (.work dst)).length + 4 * m + 4)
      (setWork S dst (unary (m + 1))) := by
  have hdrain := drainWork_exits dst S
  let S₁ := setWork S dst []
  have hS₁src : S₁ (.work src) = unary m := by
    change setWork S dst [] (.work src) = unary m
    rw [setWork_of_ne (Ne.symm hsd), hsrc]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S dst [] (.work .scratch) = []
    rw [setWork_of_ne hds, hscr]
  have hcopy := copyCount_exits src dst .scratch hsd hss hds S₁ hS₁scr
  rw [hS₁src, show S₁ (.work dst) = [] by simp [S₁, setWork]] at hcopy
  let S₂ := setWork S₁ dst (unary m ++ [])
  have hS₂ : S₂ = setWork S dst (unary m) := by
    calc
      S₂ = setWork (setWork S dst []) dst (unary m) := by simp [S₂, S₁, setWork]
      _ = setWork S dst (unary m) := setWork_idem S dst [] (unary m)
  have hpush := pushCount_exits dst 1 S₂
  have hS₂dst : S₂ (.work dst) = unary m := by rw [hS₂, setWork_self]
  rw [hS₂dst] at hpush
  have hseq := seq_exits _ _ hdrain (seq_exits _ _ hcopy hpush)
  have hfinal : setWork S₂ dst (unary 1 ++ unary m) = setWork S dst (unary (m + 1)) := by
    rw [hS₂, setWork_idem, ← unary_append 1 m, Nat.add_comm 1 m]
  rw [hfinal] at hseq
  unfold preparePlusOne
  convert hseq using 1
  simp only [unary_length]
  omega

theorem prepareMinusOne_exits (src dst : Slot) (m : ℕ) (S : VStacks)
    (hm : 0 < m)
    (hsrc : S (.work src) = unary m)
    (hscr : S (.work .scratch) = [])
    (hsd : src ≠ dst) (hss : src ≠ .scratch) (hds : dst ≠ .scratch) :
    (prepareMinusOne src dst).Exits S (2 * (S (.work dst)).length + 4 * m + 4)
      (setWork S dst (unary (m - 1))) := by
  have hdrain := drainWork_exits dst S
  let S₁ := setWork S dst []
  have hS₁src : S₁ (.work src) = unary m := by
    change setWork S dst [] (.work src) = unary m
    rw [setWork_of_ne (Ne.symm hsd), hsrc]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S dst [] (.work .scratch) = []
    rw [setWork_of_ne hds, hscr]
  have hcopy := copyCount_exits src dst .scratch hsd hss hds S₁ hS₁scr
  rw [hS₁src, show S₁ (.work dst) = [] by simp [S₁, setWork]] at hcopy
  let S₂ := setWork S₁ dst (unary m ++ [])
  have hS₂ : S₂ = setWork S dst (unary m) := by
    calc
      S₂ = setWork (setWork S dst []) dst (unary m) := by simp [S₂, S₁, setWork]
      _ = setWork S dst (unary m) := setWork_idem S dst [] (unary m)
  have hpop := popWork_exits dst S₂
  have htailUnary : (unary m).tail = unary (m - 1) := by
    cases m with
    | zero => omega
    | succ m => simp [unary]
  have htail : (S₂ (.work dst)).tail = unary (m - 1) := by
    rw [hS₂, setWork_self, htailUnary]
  rw [htail] at hpop
  have hseq := seq_exits _ _ hdrain (seq_exits _ _ hcopy hpop)
  have hfinal : setWork S₂ dst (unary (m - 1)) = setWork S dst (unary (m - 1)) := by
    rw [hS₂, setWork_idem]
  rw [hfinal] at hseq
  unfold prepareMinusOne
  convert hseq using 1
  simp only [unary_length]
  omega

theorem prepareAddCols_exits (base cols dst : Slot) (b c : ℕ) (S : VStacks)
    (hbase : S (.work base) = unary b)
    (hcols : S (.work cols) = unary c)
    (hscr : S (.work .scratch) = [])
    (hbd : base ≠ dst) (hbs : base ≠ .scratch) (hds : dst ≠ .scratch)
    (hcd : cols ≠ dst) (hcs : cols ≠ .scratch) :
    (prepareAddCols base cols dst).Exits S
      (2 * (S (.work dst)).length + 4 * b + 4 * c + 5)
      (setWork S dst (unary (b + c))) := by
  have hdrain := drainWork_exits dst S
  let S₁ := setWork S dst []
  have hS₁base : S₁ (.work base) = unary b := by
    change setWork S dst [] (.work base) = unary b
    rw [setWork_of_ne (Ne.symm hbd), hbase]
  have hS₁cols : S₁ (.work cols) = unary c := by
    change setWork S dst [] (.work cols) = unary c
    rw [setWork_of_ne (Ne.symm hcd), hcols]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S dst [] (.work .scratch) = []
    rw [setWork_of_ne hds, hscr]
  have hcopyB := copyCount_exits base dst .scratch hbd hbs hds S₁ hS₁scr
  rw [hS₁base, show S₁ (.work dst) = [] by simp [S₁, setWork]] at hcopyB
  let S₂ := setWork S₁ dst (unary b ++ [])
  have hS₂ : S₂ = setWork S dst (unary b) := by
    calc
      S₂ = setWork (setWork S dst []) dst (unary b) := by simp [S₂, S₁, setWork]
      _ = setWork S dst (unary b) := setWork_idem S dst [] (unary b)
  have hS₂cols : S₂ (.work cols) = unary c := by
    change setWork S₁ dst (unary b ++ []) (.work cols) = unary c
    rw [setWork_of_ne (Ne.symm hcd)]
    exact hS₁cols
  have hS₂scr : S₂ (.work .scratch) = [] := by
    change setWork S₁ dst (unary b ++ []) (.work .scratch) = []
    rw [setWork_of_ne hds]
    exact hS₁scr
  have hcopyC := copyCount_exits cols dst .scratch hcd hcs hds S₂ hS₂scr
  rw [hS₂cols, show S₂ (.work dst) = unary b by rw [hS₂, setWork_self]] at hcopyC
  have hseq := seq_exits _ _ hdrain (seq_exits _ _ hcopyB hcopyC)
  have hfinal : setWork S₂ dst (unary c ++ unary b) = setWork S dst (unary (b + c)) := by
    rw [hS₂, setWork_idem, ← unary_append c b, Nat.add_comm c b]
  rw [hfinal] at hseq
  unfold prepareAddCols
  convert hseq using 1
  simp only [unary_length]
  omega

theorem prepareSubCols_exits (base cols dst tmp : Slot) (b c : ℕ) (S : VStacks)
    (hbase : S (.work base) = unary b)
    (hcols : S (.work cols) = unary c)
    (hlen : c ≤ b)
    (hscr : S (.work .scratch) = [])
    (htmp0 : S (.work tmp) = [])
    (hcond : S (.work .condition) = [])
    (hbd : base ≠ dst) (hbs : base ≠ .scratch) (hds : dst ≠ .scratch)
    (hcd : cols ≠ dst) (hcs : cols ≠ .scratch)
    (hct : cols ≠ tmp)
    (htd : tmp ≠ dst) (hts : tmp ≠ .scratch) (htc : tmp ≠ .condition)
    (hdc : dst ≠ .condition) :
    (prepareSubCols base cols dst tmp).Exits S
      (2 * (S (.work dst)).length + 4 * b + 9 * c + 6)
      (setWork S dst (unary (b - c))) := by
  have hdrain := drainWork_exits dst S
  let S₁ := setWork S dst []
  have hS₁base : S₁ (.work base) = unary b := by
    change setWork S dst [] (.work base) = unary b
    rw [setWork_of_ne (Ne.symm hbd), hbase]
  have hS₁cols : S₁ (.work cols) = unary c := by
    change setWork S dst [] (.work cols) = unary c
    rw [setWork_of_ne (Ne.symm hcd), hcols]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S dst [] (.work .scratch) = []
    rw [setWork_of_ne hds, hscr]
  have hS₁tmp : S₁ (.work tmp) = [] := by
    change setWork S dst [] (.work tmp) = []
    rw [setWork_of_ne (Ne.symm htd), htmp0]
  have hcopyB := copyCount_exits base dst .scratch hbd hbs hds S₁ hS₁scr
  rw [hS₁base, show S₁ (.work dst) = [] by simp [S₁, setWork]] at hcopyB
  let S₂ := setWork S₁ dst (unary b ++ [])
  have hS₂ : S₂ = setWork S dst (unary b) := by
    calc
      S₂ = setWork (setWork S dst []) dst (unary b) := by simp [S₂, S₁, setWork]
      _ = setWork S dst (unary b) := setWork_idem S dst [] (unary b)
  have hS₂cols : S₂ (.work cols) = unary c := by
    change setWork S₁ dst (unary b ++ []) (.work cols) = unary c
    rw [setWork_of_ne (Ne.symm hcd)]
    exact hS₁cols
  have hS₂tmp : S₂ (.work tmp) = [] := by
    change setWork S₁ dst (unary b ++ []) (.work tmp) = []
    rw [setWork_of_ne (Ne.symm htd)]
    exact hS₁tmp
  have hS₂scr : S₂ (.work .scratch) = [] := by
    change setWork S₁ dst (unary b ++ []) (.work .scratch) = []
    rw [setWork_of_ne hds]
    exact hS₁scr
  have hcopyC := copyCount_exits cols tmp .scratch hct hcs hts S₂ hS₂scr
  rw [hS₂cols, hS₂tmp] at hcopyC
  let S₃ := setWork S₂ tmp (unary c ++ [])
  have hS₃dst : S₃ (.work dst) = unary b := by
    change setWork S₂ tmp (unary c ++ []) (.work dst) = unary b
    rw [setWork_of_ne htd]
    rw [hS₂, setWork_self]
  have hS₃tmp : S₃ (.work tmp) = unary c := by
    rw [show S₃ = setWork S₂ tmp (unary c ++ []) from rfl, setWork_self]
    simp
  have hS₃cond : S₃ (.work .condition) = [] := by
    change setWork S₂ tmp (unary c ++ []) (.work .condition) = []
    rw [setWork_of_ne htc]
    change setWork S₁ dst (unary b ++ []) (.work .condition) = []
    rw [setWork_of_ne hdc]
    change setWork S dst [] (.work .condition) = []
    rw [setWork_of_ne hdc, hcond]
  have hdrop := dropByCount_exits tmp dst c (unary b) S₃ hS₃tmp hS₃dst
    (by simp [unary]; exact hlen) hS₃cond htd htc hdc
  have hseq := seq_exits _ _ hdrain <|
    seq_exits _ _ hcopyB <|
    seq_exits _ _ hcopyC hdrop
  have hfinal :
      setWork (setWork S₃ tmp []) dst ((unary b).drop c) =
        setWork S dst (unary (b - c)) := by
    have htmpClear : setWork S₃ tmp [] = S₂ := by
      rw [show S₃ = setWork S₂ tmp (unary c ++ []) from rfl, setWork_idem]
      exact setWork_same S₂ tmp [] hS₂tmp
    rw [htmpClear, hS₂, setWork_idem]
    simp [unary, List.drop_replicate]
  rw [hfinal] at hseq
  unfold prepareSubCols
  convert hseq using 1
  simp only [unary_length]
  omega

/-! ## Pure neighbor count -/

/-- The natural-number contribution of a mine bit. -/
def bitNat (mines : List Bool) (idx : ℕ) : ℕ :=
  if mines.getD idx false then 1 else 0

/-- The eight-neighbor count written in the coordinate order used by the
row/column traversal. -/
def verifierAdjacentMines (b : Board) (mines : List Bool) (r c : ℕ) : ℕ :=
  (if r = 0 then 0 else
    (if c = 0 then 0 else bitNat mines ((r - 1) * b.cols + (c - 1))) +
    bitNat mines ((r - 1) * b.cols + c) +
    (if c + 1 < b.cols then bitNat mines ((r - 1) * b.cols + (c + 1)) else 0)) +
  (if c = 0 then 0 else bitNat mines (r * b.cols + (c - 1))) +
  (if c + 1 < b.cols then bitNat mines (r * b.cols + (c + 1)) else 0) +
  (if r + 1 < b.rows then
    (if c = 0 then 0 else bitNat mines ((r + 1) * b.cols + (c - 1))) +
    bitNat mines ((r + 1) * b.cols + c) +
    (if c + 1 < b.cols then bitNat mines ((r + 1) * b.cols + (c + 1)) else 0)
  else 0)

theorem index_sub_one_eq (a c : ℕ) (hc : 0 < c) :
    a + c - 1 = a + (c - 1) := by
  omega

theorem index_add_one_eq (a c : ℕ) :
    a + c + 1 = a + (c + 1) := by
  omega

theorem sub_cols_index (r c cols : ℕ) (hr : 0 < r) :
    r * cols + c - cols = (r - 1) * cols + c := by
  cases r with
  | zero => omega
  | succ r =>
      have h : (r + 1) * cols + c - cols = r * cols + c := by
        rw [Nat.add_mul]
        simp
        omega
      simpa using h

theorem add_cols_index (r c cols : ℕ) :
    r * cols + c + cols = (r + 1) * cols + c := by
  rw [Nat.add_mul]
  simp
  omega

theorem bitNat_le_one (mines : List Bool) (idx : ℕ) : bitNat mines idx ≤ 1 := by
  unfold bitNat
  split_ifs <;> omega

theorem verifierAdjacentMines_eq_adjacentMines (b : Board) (mines : List Bool)
    (r c : ℕ) (hr : r < b.rows) (hc : c < b.cols) :
    verifierAdjacentMines b mines r c = b.adjacentMines mines r c := by
  symm
  cases r with
  | zero =>
      cases c with
      | zero =>
          by_cases h1r : 1 < b.rows
          · by_cases h1c : 1 < b.cols
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r, h1c]
            · have h1c' : ¬ 1 < b.cols := h1c
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r, h1c']
          · have h1r' : ¬ 1 < b.rows := h1r
            by_cases h1c : 1 < b.cols
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r', h1c]
            · have h1c' : ¬ 1 < b.cols := h1c
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r', h1c']
      | succ c =>
          have hc' : c < b.cols := by omega
          by_cases h1r : 1 < b.rows
          · by_cases hcr : c + 1 + 1 < b.cols
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r, hc', hcr]
            · have hcr' : ¬ c + 1 + 1 < b.cols := hcr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r, hc', hcr']
          · have h1r' : ¬ 1 < b.rows := h1r
            by_cases hcr : c + 1 + 1 < b.cols
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r', hc', hcr]
            · have hcr' : ¬ c + 1 + 1 < b.cols := hcr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, h1r', hc', hcr']
  | succ r =>
      have hr' : r < b.rows := by omega
      cases c with
      | zero =>
          by_cases h1c : 1 < b.cols
          · by_cases hbr : r + 1 + 1 < b.rows
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', h1c, hbr]
            · have hbr' : ¬ r + 1 + 1 < b.rows := hbr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', h1c, hbr']
          · have h1c' : ¬ 1 < b.cols := h1c
            by_cases hbr : r + 1 + 1 < b.rows
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', h1c', hbr]
            · have hbr' : ¬ r + 1 + 1 < b.rows := hbr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', h1c', hbr']
      | succ c =>
          have hc' : c < b.cols := by omega
          by_cases hcr : c + 1 + 1 < b.cols
          · by_cases hbr : r + 1 + 1 < b.rows
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', hc', hcr, hbr]
              ac_rfl
            · have hbr' : ¬ r + 1 + 1 < b.rows := hbr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', hc', hcr, hbr']
              ac_rfl
          · have hcr' : ¬ c + 1 + 1 < b.cols := hcr
            by_cases hbr : r + 1 + 1 < b.rows
            · simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', hc', hcr', hbr]
            · have hbr' : ¬ r + 1 + 1 < b.rows := hbr
              simp [Board.adjacentMines, Board.hasMine, Finset.sum_product,
                Finset.sum_range_succ, verifierAdjacentMines, bitNat, hr, hc, hr', hc', hcr', hbr']

/-! ## Row-major semantic traversal -/

/-- Check the left neighbor in the current row. -/
def checkSameLeft : VRoutine :=
  ifNonempty .colIndex
    (seq (prepareMinusOne .index .previousIndex)
      (addBitAtIndex .previousIndex))
    vSkip

/-- Check the right neighbor in the current row. -/
def checkSameRight : VRoutine :=
  ifNonempty .colsRemaining
    (seq (preparePlusOne .index .previousIndex)
      (addBitAtIndex .previousIndex))
    vSkip

/-- Check all existing neighbors in the row above the current cell. The
`aboveIndex` stack is prepared once and retained while its left and right
neighbors are looked up. -/
def checkAboveNeighbors : VRoutine :=
  seq
    (seq
      (seq (prepareSubCols .index .cols .aboveIndex .tempCount3)
        (addBitAtIndex .aboveIndex))
      (ifNonempty .colIndex
        (seq (prepareMinusOne .aboveIndex .abovePrevious)
          (addBitAtIndex .abovePrevious))
        vSkip))
    (ifNonempty .colsRemaining
      (seq (preparePlusOne .aboveIndex .abovePrevious)
        (addBitAtIndex .abovePrevious))
      vSkip)

/-- Check all existing neighbors in the row below the current cell. -/
def checkBelowNeighbors : VRoutine :=
  seq
    (seq
      (seq (prepareAddCols .index .cols .belowIndex)
        (addBitAtIndex .belowIndex))
      (ifNonempty .colIndex
        (seq (prepareMinusOne .belowIndex .belowPrevious)
          (addBitAtIndex .belowPrevious))
        vSkip))
    (ifNonempty .colsRemaining
      (seq (preparePlusOne .belowIndex .belowPrevious)
        (addBitAtIndex .belowPrevious))
      vSkip)

/-- Check all eight king-move neighbors that exist for the current cell. The
surrounding traversal maintains row/column-prefix counters, so nonemptiness of
`colIndex`, `colsRemaining`, `rowIndex`, and `rowsRemaining` says exactly
whether the corresponding neighbors exist. -/
def checkNeighbors : VRoutine :=
  seq
    (seq
      (seq checkSameLeft checkSameRight)
      (ifNonempty .rowIndex checkAboveNeighbors vSkip))
    (ifNonempty .rowsRemaining checkBelowNeighbors vSkip)

/-- Check one revealed clue cell: the cell itself must not be a mine, its
valid eight-neighborhood mine sum must equal the clue number, and the sum
stack is emptied for reuse. -/
def checkClue (k : Fin 9) : VRoutine :=
  seq
    (seq
      (seq
        (seq (drainWork .sum) (checkFalseAtIndex .index))
        checkNeighbors)
      (pushCount .clue k.val))
    (seq (compareCounts .sum .clue) (drainWork .clue))

/-- Pop one row-major cell and validate it if it is a clue. -/
def checkCell : VRoutine :=
  dispatch (.work .tokens) fun
    | .tok .covered => vSkip
    | .tok (.clue k) => checkClue k
    | _ => pushFailure

/-- Process one column position. `colsRemaining` is popped first so its
remaining suffix records whether a right neighbor exists. -/
def cellStepBody : VRoutine :=
  seq
    (seq
      (seq (popWork .colsRemaining)
        (ifNonempty .tokens checkCell pushFailure))
      (pushCount .colIndex 1))
    (pushCount .index 1)

def cellLoop : VRoutine :=
  loopWhile (.work .colsRemaining) someWork cellStepBody

/-- Process one complete row: consume a remaining-row mark, reset the column
index, copy the preserved column count, run over every column, and increment
the outer row index. -/
def rowBody : VRoutine :=
  seq
    (seq
      (seq
        (seq (popWork .rowsRemaining) (drainWork .colIndex))
        (copyCount .cols .colsRemaining .scratch))
      cellLoop)
    (pushCount .rowIndex 1)

/-- Traverse all `rows × cols` row-major positions. -/
def traverseBoard : VRoutine :=
  seq (copyCount .rows .rowsRemaining .scratch)
      (loopWhile (.work .rowsRemaining) someWork rowBody)

/-- Save the parsed cell count before the length comparison consumes it. -/
def saveCellCount : VRoutine :=
  copyCount .cellCount .expectedScratch .scratch

/-- One outer row step of the unary `rows * cols` computation. -/
def shapeRowBody : VRoutine :=
  seq
    (seq
      (seq
        (seq (popWork .rowsRemaining) (drainWork .tempCount))
        (copyCount .cols .tempCount .scratch))
      (copyCount .tempCount .expectedCells .scratch))
    (drainWork .tempCount)

/-- Compute `rows * cols` into `expectedCells` by repeated unary addition. -/
def multiplyRowsCols : VRoutine :=
  seq (copyCount .rows .rowsRemaining .scratch)
      (loopWhile (.work .rowsRemaining) someWork shapeRowBody)

/-- Compute `rows * cols` and compare it with the saved stored-cell count. -/
def checkShape : VRoutine :=
  seq multiplyRowsCols (compareCounts .expectedCells .expectedScratch)

/-- Run the shape check and, if it succeeds, the semantic board traversal. -/
def continueAfterLengths : VRoutine :=
  seq checkShape (ifNonempty .failed vSkip traverseBoard)

/-- Emit `false` if the failure stack is nonempty and `true` otherwise. -/
def emitResult : VRoutine :=
  ifNonempty .failed
    (pushList Stack.output [false])
    (pushList Stack.output [true])

/-- Complete verifier routine: save and compare the two lengths, check that
`cells.length = rows * cols`, traverse all cells only when all preliminary
checks succeed, and emit one Boolean on the output stack. -/
def verifyRoutine : VRoutine :=
  seq
    (seq
      (seq
        (seq parseBoardAndWitness saveCellCount)
        (compareCounts .cellCount .witCount))
      (ifNonempty .failed vSkip continueAfterLengths))
    emitResult

/-- The scratch stacks required to be empty before any indexed lookup. -/
def LookupClean (S : VStacks) : Prop :=
  S (.work .bitTemp) = [] ∧ S (.work .tempCount) = [] ∧
    S (.work .scratch) = [] ∧ S (.work .condition) = []

/-- Additional persistent scratch slots that are clean between clue checks. -/
def ClueClean (S : VStacks) : Prop :=
  LookupClean S ∧ S (.work .tempCount3) = [] ∧
    S (.work .sum) = [] ∧ S (.work .clue) = []

private theorem lookupClean_condition {S : VStacks} (h : LookupClean S) :
    S (.work .condition) = [] := h.2.2.2

private theorem lookupClean_scratch {S : VStacks} (h : LookupClean S) :
    S (.work .scratch) = [] := h.2.2.1

private theorem lookupClean_bitTemp {S : VStacks} (h : LookupClean S) :
    S (.work .bitTemp) = [] := h.1

private theorem lookupClean_tempCount {S : VStacks} (h : LookupClean S) :
    S (.work .tempCount) = [] := h.2.1

theorem checkSameLeft_exits (b : Board) (mines : List Bool) (r c : ℕ)
    (S : VStacks) (hr : r < b.rows) (hc : c < b.cols)
    (hm : r * b.cols + c < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hclean : LookupClean S) :
    let m := r * b.cols + c
    let target :=
      if c = 0 then S
      else
        setWork
          (setWork S .previousIndex (unary (m - 1)))
          .sum
          (if mines.getD (m - 1) false then .one :: S (.work .sum) else S (.work .sum))
    Within checkSameLeft S target
      (if c = 0 then 3
       else
         (2 * (S (.work .previousIndex)).length + 4 * m + 4) +
         (6 * mines.length + 7 * (m - 1) + 6) + 2) := by
  dsimp only
  by_cases hc0 : c = 0
  · have hcol0 : S (.work .colIndex) = [] := by simp [hcol, hc0, unary]
    have hcond := lookupClean_condition hclean
    have hskip := vSkip_exits (setWork S .condition [])
    have hskip' : vSkip.Exits (setWork S .condition []) 1 S := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
      simpa [hU] using hskip
    have hif := within_ifNonempty_false (src := .colIndex) (r₁ :=
      seq (prepareMinusOne .index .previousIndex) (addBitAtIndex .previousIndex))
      (r₂ := vSkip) (S := S) (S' := S) (n := 1) (B := 1)
      hcol0 hcond hskip' (by omega)
    simpa [checkSameLeft, hc0] using hif
  · have hmpos : 0 < r * b.cols + c := by
      have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
      have hprod : 0 ≤ r * b.cols := Nat.zero_le _
      omega
    have hcolne : S (.work .colIndex) ≠ [] := by
      rw [hcol]
      simp [unary]
      omega
    let m := r * b.cols + c
    have hprep := prepareMinusOne_exits .index .previousIndex m S hmpos hidx
      (lookupClean_scratch hclean) (by decide) (by decide) (by decide)
    let S₁ := setWork S .previousIndex (unary (m - 1))
    have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit := by
      change setWork S .previousIndex (unary (m - 1)) (.work .witness) = _
      rw [setWork_of_ne (by decide : Slot.previousIndex ≠ Slot.witness), hwit]
    have hS₁idx : S₁ (.work .previousIndex) = unary (m - 1) := by
      simp [S₁, setWork]
    have hS₁clean : LookupClean S₁ := by
      rcases hclean with ⟨hbt, htc, hsc, hco⟩
      simp [LookupClean, S₁, setWork, hbt, htc, hsc, hco]
    have hm' : m - 1 < mines.length := by omega
    have hadd := addBitAtIndex_exits .previousIndex mines (m - 1) S₁ hm'
      (by simp [lookupSlots]) hS₁wit hS₁idx
      (lookupClean_bitTemp hS₁clean) (lookupClean_tempCount hS₁clean)
      (lookupClean_scratch hS₁clean) (lookupClean_condition hS₁clean)
    have htarget :
        setWork
          (setWork
            (setWork S₁ .bitTemp [])
            .tempCount [])
          .sum
          (if mines[m - 1] then .one :: S₁ (.work .sum) else S₁ (.work .sum)) =
        setWork
          (setWork S .previousIndex (unary (m - 1)))
          .sum
          (if mines.getD (m - 1) false then .one :: S (.work .sum) else S (.work .sum)) := by
      have hS₁bt : S₁ (.work .bitTemp) = [] := lookupClean_bitTemp hS₁clean
      have hS₁tc : S₁ (.work .tempCount) = [] := lookupClean_tempCount hS₁clean
      have hsum : S₁ (.work .sum) = S (.work .sum) := by
        change setWork S .previousIndex (unary (m - 1)) (.work .sum) = S (.work .sum)
        rw [setWork_of_ne (by decide)]
      rw [setWork_same _ .bitTemp [] hS₁bt,
        setWork_same _ .tempCount [] hS₁tc]
      have hbit : mines[m - 1] = mines.getD (m - 1) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
      rw [hsum, hbit]
    rw [htarget] at hadd
    have hb := within_seq
      (within_of_exits hprep le_rfl)
      (within_of_exits hadd le_rfl)
    rcases hb with ⟨n, hrun, hn⟩
    have hrun' :
        (seq (prepareMinusOne .index .previousIndex) (addBitAtIndex .previousIndex)).Exits
          (setWork S .condition [])
          n
          (setWork (setWork S .previousIndex (unary (m - 1)))
            .sum (if mines.getD (m - 1) false then .one :: S (.work .sum) else S (.work .sum))) := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] (lookupClean_condition hclean)
      simpa [hU] using hrun
    have hif := ifNonempty_exits_true .colIndex
      (seq (prepareMinusOne .index .previousIndex) (addBitAtIndex .previousIndex))
      vSkip S hcolne (lookupClean_condition hclean) hrun'
    have hbnd : n + 2 ≤
        (2 * (S (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
        (6 * mines.length + 7 * (r * b.cols + c - 1) + 6) + 2 := by omega
    simpa [checkSameLeft, hc0, m] using within_of_exits hif hbnd

theorem checkSameRight_exits (b : Board) (mines : List Bool) (r c : ℕ)
    (S : VStacks) (hc : c < b.cols)
    (hmr : c + 1 < b.cols → r * b.cols + c + 1 < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hclean : LookupClean S) :
    let m := r * b.cols + c
    let target :=
      if c + 1 < b.cols then
        setWork
          (setWork S .previousIndex (unary (m + 1)))
          .sum
          (if mines.getD (m + 1) false then .one :: S (.work .sum) else S (.work .sum))
      else S
    Within checkSameRight S target
      (if c + 1 < b.cols then
         (2 * (S (.work .previousIndex)).length + 4 * m + 4) +
         (6 * mines.length + 7 * (m + 1) + 6) + 2
       else 3) := by
  dsimp only
  by_cases hcr : c + 1 < b.cols
  · have hremne : S (.work .colsRemaining) ≠ [] := by
      rw [hrem]
      simp [unary]
      omega
    let m := r * b.cols + c
    have hprep := preparePlusOne_exits .index .previousIndex m S hidx
      (lookupClean_scratch hclean) (by decide) (by decide) (by decide)
    let S₁ := setWork S .previousIndex (unary (m + 1))
    have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit := by
      change setWork S .previousIndex (unary (m + 1)) (.work .witness) = _
      rw [setWork_of_ne (by decide : Slot.previousIndex ≠ Slot.witness), hwit]
    have hS₁idx : S₁ (.work .previousIndex) = unary (m + 1) := by
      simp [S₁, setWork]
    have hS₁clean : LookupClean S₁ := by
      rcases hclean with ⟨hbt, htc, hsc, hco⟩
      simp [LookupClean, S₁, setWork, hbt, htc, hsc, hco]
    have hm' : m + 1 < mines.length := by simpa [m] using hmr hcr
    have hadd := addBitAtIndex_exits .previousIndex mines (m + 1) S₁ hm'
      (by simp [lookupSlots]) hS₁wit hS₁idx
      (lookupClean_bitTemp hS₁clean) (lookupClean_tempCount hS₁clean)
      (lookupClean_scratch hS₁clean) (lookupClean_condition hS₁clean)
    have htarget :
        setWork
          (setWork
            (setWork S₁ .bitTemp [])
            .tempCount [])
          .sum
          (if mines[m + 1] then .one :: S₁ (.work .sum) else S₁ (.work .sum)) =
        setWork
          (setWork S .previousIndex (unary (m + 1)))
          .sum
          (if mines.getD (m + 1) false then .one :: S (.work .sum) else S (.work .sum)) := by
      have hS₁bt : S₁ (.work .bitTemp) = [] := lookupClean_bitTemp hS₁clean
      have hS₁tc : S₁ (.work .tempCount) = [] := lookupClean_tempCount hS₁clean
      have hsum : S₁ (.work .sum) = S (.work .sum) := by
        change setWork S .previousIndex (unary (m + 1)) (.work .sum) = S (.work .sum)
        rw [setWork_of_ne (by decide)]
      rw [setWork_same _ .bitTemp [] hS₁bt,
        setWork_same _ .tempCount [] hS₁tc]
      have hbit : mines[m + 1] = mines.getD (m + 1) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
      rw [hsum, hbit]
    rw [htarget] at hadd
    have hb := within_seq
      (within_of_exits hprep le_rfl)
      (within_of_exits hadd le_rfl)
    rcases hb with ⟨n, hrun, hn⟩
    have hrun' :
        (seq (preparePlusOne .index .previousIndex) (addBitAtIndex .previousIndex)).Exits
          (setWork S .condition [])
          n
          (setWork (setWork S .previousIndex (unary (m + 1)))
            .sum (if mines.getD (m + 1) false then .one :: S (.work .sum) else S (.work .sum))) := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] (lookupClean_condition hclean)
      simpa [hU] using hrun
    have hif := ifNonempty_exits_true .colsRemaining
      (seq (preparePlusOne .index .previousIndex) (addBitAtIndex .previousIndex))
      vSkip S hremne (lookupClean_condition hclean) hrun'
    have hbnd : n + 2 ≤
        (2 * (S (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
        (6 * mines.length + 7 * (r * b.cols + c + 1) + 6) + 2 := by omega
    simpa [checkSameRight, hcr, m] using within_of_exits hif hbnd
  · have hrem0 : S (.work .colsRemaining) = [] := by
      rw [hrem]
      have hsub : b.cols - c - 1 = 0 := by omega
      rw [hsub]
      rfl
    have hcond := lookupClean_condition hclean
    have hskip := vSkip_exits (setWork S .condition [])
    have hskip' : vSkip.Exits (setWork S .condition []) 1 S := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
      simpa [hU] using hskip
    have hif := within_ifNonempty_false (src := .colsRemaining) (r₁ :=
      seq (preparePlusOne .index .previousIndex) (addBitAtIndex .previousIndex))
      (r₂ := vSkip) (S := S) (S' := S) (n := 1) (B := 1)
      hrem0 hcond hskip' (by omega)
    simpa [checkSameRight, hcr] using hif

/-- Stacks that every neighbor-checking block must leave unchanged. -/
def PreserveTraversal (S S' : VStacks) : Prop :=
  S' (.work .tokens) = S (.work .tokens) ∧
  S' (.work .witness) = S (.work .witness) ∧
  S' (.work .rows) = S (.work .rows) ∧
  S' (.work .cols) = S (.work .cols) ∧
  S' (.work .rowsRemaining) = S (.work .rowsRemaining) ∧
  S' (.work .colsRemaining) = S (.work .colsRemaining) ∧
  S' (.work .rowIndex) = S (.work .rowIndex) ∧
  S' (.work .colIndex) = S (.work .colIndex) ∧
  S' (.work .index) = S (.work .index) ∧
  S' (.work .failed) = S (.work .failed) ∧
  S' (.work .clue) = S (.work .clue) ∧
  S' .output = S .output

/-- Traversal-position stacks preserved by a complete clue check. -/
def PreserveCell (S S' : VStacks) : Prop :=
  S' (.work .tokens) = S (.work .tokens) ∧
  S' (.work .witness) = S (.work .witness) ∧
  S' (.work .rows) = S (.work .rows) ∧
  S' (.work .cols) = S (.work .cols) ∧
  S' (.work .rowsRemaining) = S (.work .rowsRemaining) ∧
  S' (.work .colsRemaining) = S (.work .colsRemaining) ∧
  S' (.work .rowIndex) = S (.work .rowIndex) ∧
  S' (.work .colIndex) = S (.work .colIndex) ∧
  S' (.work .index) = S (.work .index) ∧
  S' (.work .clue) = S (.work .clue) ∧
  S' .output = S .output

/-- Traversal state after consuming one cell token. -/
def CellRestFrame (S S' : VStacks) (rest : List WorkSym) : Prop :=
  S' (.work .tokens) = rest ∧
  S' (.work .witness) = S (.work .witness) ∧
  S' (.work .rows) = S (.work .rows) ∧
  S' (.work .cols) = S (.work .cols) ∧
  S' (.work .rowsRemaining) = S (.work .rowsRemaining) ∧
  S' (.work .colsRemaining) = S (.work .colsRemaining) ∧
  S' (.work .rowIndex) = S (.work .rowIndex) ∧
  S' (.work .colIndex) = S (.work .colIndex) ∧
  S' (.work .index) = S (.work .index) ∧
  S' (.work .clue) = S (.work .clue) ∧
  S' .output = S .output

/-- Postcondition of any neighbor-checking block other than its contribution
to the adjacent-mine sum. -/
def NeighborDone (S S' : VStacks) : Prop :=
  PreserveTraversal S S' ∧ LookupClean S' ∧ S' (.work .tempCount3) = []

theorem preserveCell_of_preserveTraversal {S S' : VStacks}
    (h : PreserveTraversal S S') : PreserveCell S S' := by
  rcases h with ⟨t, w, r, c, rr, cr, ri, ci, i, _, cl, out⟩
  exact ⟨t, w, r, c, rr, cr, ri, ci, i, cl, out⟩

theorem preserveCell_trans {S₀ S₁ S₂ : VStacks}
    (h₁ : PreserveCell S₀ S₁) (h₂ : PreserveCell S₁ S₂) :
    PreserveCell S₀ S₂ := by
  rcases h₁ with ⟨t, w, r, c, rr, cr, ri, ci, i, cl, out⟩
  rcases h₂ with ⟨t', w', r', c', rr', cr', ri', ci', i', cl', out'⟩
  simp [PreserveCell, t, w, r, c, rr, cr, ri, ci, i, cl, out,
    t', w', r', c', rr', cr', ri', ci', i', cl', out']

theorem preserveTraversal_trans {S₀ S₁ S₂ : VStacks}
    (h₁ : PreserveTraversal S₀ S₁) (h₂ : PreserveTraversal S₁ S₂) :
    PreserveTraversal S₀ S₂ := by
  rcases h₁ with ⟨t, w, r, c, rr, cr, ri, ci, i, f, cl, out⟩
  rcases h₂ with ⟨t', w', r', c', rr', cr', ri', ci', i', f', cl', out'⟩
  simp [PreserveTraversal, t, w, r, c, rr, cr, ri, ci, i, f, cl, out,
    t', w', r', c', rr', cr', ri', ci', i', f', cl', out']

theorem preserveTraversal_witness {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .witness) = S (.work .witness) := by
  rcases h with ⟨_, h, _⟩
  exact h

theorem preserveTraversal_cols {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .cols) = S (.work .cols) := by
  rcases h with ⟨_, _, _, h, _⟩
  exact h

theorem preserveTraversal_rowsRemaining {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .rowsRemaining) = S (.work .rowsRemaining) := by
  rcases h with ⟨_, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_colsRemaining {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .colsRemaining) = S (.work .colsRemaining) := by
  rcases h with ⟨_, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_rowIndex {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .rowIndex) = S (.work .rowIndex) := by
  rcases h with ⟨_, _, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_colIndex {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .colIndex) = S (.work .colIndex) := by
  rcases h with ⟨_, _, _, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_index {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .index) = S (.work .index) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_failed {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .failed) = S (.work .failed) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_clue {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' (.work .clue) = S (.work .clue) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩
  exact h

theorem preserveTraversal_output {S S' : VStacks}
    (h : PreserveTraversal S S') :
    S' .output = S .output := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩
  exact h

theorem neighborDone_trans {S₀ S₁ S₂ : VStacks}
    (h₁ : NeighborDone S₀ S₁) (h₂ : NeighborDone S₁ S₂) :
    NeighborDone S₀ S₂ := by
  rcases h₁ with ⟨hp₁, hc₁, ht₁⟩
  rcases h₂ with ⟨hp₂, hc₂, ht₂⟩
  exact ⟨preserveTraversal_trans hp₁ hp₂, hc₂, ht₂⟩

/-! Slots used only to hold temporary neighbor indices. -/
def TempIndexSlot (s : Slot) : Prop :=
  s = .previousIndex ∨ s = .aboveIndex ∨ s = .belowIndex ∨
    s = .abovePrevious ∨ s = .belowPrevious

/-- Every temporary index slot contains at most a unary certificate index. -/
def TempBounded (mines : List Bool) (S : VStacks) : Prop :=
  (S (.work .previousIndex)).length ≤ mines.length ∧
  (S (.work .aboveIndex)).length ≤ mines.length ∧
  (S (.work .belowIndex)).length ≤ mines.length ∧
  (S (.work .abovePrevious)).length ≤ mines.length ∧
  (S (.work .belowPrevious)).length ≤ mines.length

theorem tempBounded_setWork_temp {mines : List Bool} {S : VStacks}
    (hbound : TempBounded mines S) (dst : Slot) (x : List WorkSym)
    (hdst : TempIndexSlot dst) (hx : x.length ≤ mines.length) :
    TempBounded mines (setWork S dst x) := by
  rcases hbound with ⟨hp, ha, hb, hap, hbp⟩
  rcases hdst with rfl | rfl | rfl | rfl | rfl <;>
    simp [TempBounded, setWork, hp, ha, hb, hap, hbp, hx]

theorem tempBounded_setWork_other {mines : List Bool} {S : VStacks}
    (hbound : TempBounded mines S) (dst : Slot) (x : List WorkSym)
    (hdst : ¬ TempIndexSlot dst) :
    TempBounded mines (setWork S dst x) := by
  rcases hbound with ⟨hp, ha, hb, hap, hbp⟩
  have h1 : .previousIndex ≠ dst := fun h => hdst (by simp [TempIndexSlot, h])
  have h2 : .aboveIndex ≠ dst := fun h => hdst (by simp [TempIndexSlot, h])
  have h3 : .belowIndex ≠ dst := fun h => hdst (by simp [TempIndexSlot, h])
  have h4 : .abovePrevious ≠ dst := fun h => hdst (by simp [TempIndexSlot, h])
  have h5 : .belowPrevious ≠ dst := fun h => hdst (by simp [TempIndexSlot, h])
  simp [TempBounded, setWork, Function.update, h1, h2, h3, h4, h5,
    hp, ha, hb, hap, hbp]

theorem tempBounded_of_tempPreserve {mines : List Bool} {S S' : VStacks}
    (hbound : TempBounded mines S)
    (heq : ∀ t, TempIndexSlot t → S' (.work t) = S (.work t)) :
    TempBounded mines S' := by
  rcases hbound with ⟨hp, ha, hb, hap, hbp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq .previousIndex (by simp [TempIndexSlot])]
    exact hp
  · rw [heq .aboveIndex (by simp [TempIndexSlot])]
    exact ha
  · rw [heq .belowIndex (by simp [TempIndexSlot])]
    exact hb
  · rw [heq .abovePrevious (by simp [TempIndexSlot])]
    exact hap
  · rw [heq .belowPrevious (by simp [TempIndexSlot])]
    exact hbp

theorem checkSameLeft_summary (b : Board) (mines : List Bool) (r c : ℕ)
    (S : VStacks) (s : ℕ) (hr : r < b.rows) (hc : c < b.cols)
    (hm : r * b.cols + c < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S)
    (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    ∃ S', Within checkSameLeft S S'
        (if c = 0 then 3
         else
           (2 * (S (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
           (6 * mines.length + 7 * (r * b.cols + c - 1) + 6) + 2) ∧
      NeighborDone S S' ∧
      S' (.work .sum) =
        unary (s + (if c = 0 then 0 else bitNat mines (r * b.cols + c - 1))) ∧
      TempBounded mines S' := by
  let target :=
    if c = 0 then S
    else
      setWork
        (setWork S .previousIndex (unary (r * b.cols + c - 1)))
        .sum
        (if mines.getD (r * b.cols + c - 1) false then
          .one :: S (.work .sum) else S (.work .sum))
  have hleft := checkSameLeft_exits b mines r c S hr hc hm hwit hidx hcol hclean
  rcases hleft with ⟨n, hrun, hn⟩
  refine ⟨target, within_of_exits hrun hn, ?_, ?_, ?_⟩
  · rcases hclean with ⟨hbt, htc, hsc, hco⟩
    by_cases hc0 : c = 0
    · simp [NeighborDone, PreserveTraversal, LookupClean, target, hc0,
        hbt, htc, hsc, hco, htmp3]
    · simp [NeighborDone, PreserveTraversal, LookupClean, target, hc0,
        hbt, htc, hsc, hco, htmp3, setWork_of_ne, setWork_output]
  · by_cases hc0 : c = 0
    · simp [target, hc0, hsum]
    · simp only [target, hc0, ite_false, setWork_self]
      rw [hsum]
      rw [List.getD_eq_getElem?_getD]
      unfold bitNat
      rw [List.getD_eq_getElem?_getD]
      by_cases hb : (mines[r * b.cols + c - 1]?).getD false = true
      · rw [hb]
        simp only [ite_true, unary]
        rw [List.replicate_succ]
      · have hb' : (mines[r * b.cols + c - 1]?).getD false = false := by
          simpa using hb
        rw [hb']
        simp
  · by_cases hc0 : c = 0
    · simpa [target, hc0] using hbound
    · simp only [target, hc0, ite_false]
      have h1 := tempBounded_setWork_temp hbound .previousIndex
        (unary (r * b.cols + c - 1)) (by simp [TempIndexSlot])
        (by simp [unary]; omega)
      exact tempBounded_setWork_other h1 .sum _
        (by simp [TempIndexSlot])

theorem addBitAtIndex_summary (slot : Slot) (bits : List Bool) (m s : ℕ)
    (S : VStacks) (hm : m < bits.length) (hslot : slot ∈ lookupSlots)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work slot) = unary m)
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S)
    (htmp3 : S (.work .tempCount3) = []) :
    ∃ S', Within (addBitAtIndex slot) S S' (6 * bits.length + 7 * m + 6) ∧
      NeighborDone S S' ∧
      S' (.work slot) = unary m ∧
      S' (.work .sum) = unary (s + bitNat bits m) ∧
      (∀ t, TempIndexSlot t → S' (.work t) = S (.work t)) := by
  have hrun := addBitAtIndex_exits slot bits m S hm hslot hwit hidx
    (lookupClean_bitTemp hclean) (lookupClean_tempCount hclean)
    (lookupClean_scratch hclean) (lookupClean_condition hclean)
  let S' :=
    setWork
      (setWork (setWork S .bitTemp []) .tempCount [])
      .sum
      (if bits[m] then .one :: S (.work .sum) else S (.work .sum))
  have hslot' : slot = .index ∨ slot = .aboveIndex ∨ slot = .belowIndex ∨
      slot = .tempCount3 ∨ slot = .previousIndex ∨ slot = .abovePrevious ∨
      slot = .belowPrevious := by
    simpa [lookupSlots] using hslot
  refine ⟨S', within_of_exits hrun le_rfl, ?_, ?_, ?_, ?_⟩
  · rcases hclean with ⟨hbt, htc, hsc, hco⟩
    rcases hslot' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [NeighborDone, PreserveTraversal, LookupClean, S', setWork,
        hbt, htc, hsc, hco, htmp3]
  · rcases hslot' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [S', setWork, hidx]
  · dsimp only [S']
    rw [setWork_self, hsum]
    by_cases hb : bits[m] = true
    · have hbn : bitNat bits m = 1 := by
        unfold bitNat
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        simp [hb]
      rw [hb]
      simp [hbn, unary, List.replicate_succ]
    · have hb' : bits[m] = false := by simpa using hb
      have hbn : bitNat bits m = 0 := by
        unfold bitNat
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        simp [hb']
      rw [hb']
      simp [hbn]
  · intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [S', setWork]

theorem checkFalseAtIndex_summary (slot : Slot) (bits : List Bool) (m : ℕ)
    (S : VStacks) (hm : m < bits.length) (hslot : slot ∈ lookupSlots)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hidx : S (.work slot) = unary m)
    (hclean : LookupClean S)
    (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded bits S) :
    ∃ S', Within (checkFalseAtIndex slot) S S'
        (6 * bits.length + 7 * m + 6) ∧
      PreserveCell S S' ∧
      LookupClean S' ∧
      S' (.work .tempCount3) = S (.work .tempCount3) ∧
      S' (.work .sum) = S (.work .sum) ∧
      S' (.work .clue) = S (.work .clue) ∧
      TempBounded bits S' ∧
      (S' (.work .failed) = [] ↔
        S (.work .failed) = [] ∧ bits[m] = false) := by
  have hrun := checkFalseAtIndex_exits slot bits m S hm hslot hwit hidx
    (lookupClean_bitTemp hclean) (lookupClean_tempCount hclean)
    (lookupClean_scratch hclean) (lookupClean_condition hclean)
  let S' :=
    setWork
      (setWork (setWork S .bitTemp []) .tempCount [])
      .failed
      (if bits[m] then .one :: S (.work .failed) else S (.work .failed))
  have htemp : ∀ t, TempIndexSlot t → S' (.work t) = S (.work t) := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [S', setWork]
  have hbound' : TempBounded bits S' := tempBounded_of_tempPreserve hbound htemp
  have hfailed :
      (S' (.work .failed) = [] ↔
        S (.work .failed) = [] ∧ bits[m] = false) := by
    by_cases hb : bits[m] = true
    · simp [S', setWork, hb]
    · have hb' : bits[m] = false := by simpa using hb
      simp [S', setWork, hb']
  rcases hclean with ⟨hbt, htc, hsc, hco⟩
  refine ⟨S', within_of_exits hrun le_rfl, ?_, ?_, ?_, ?_, ?_, hbound', hfailed⟩
  · simp [PreserveCell, S', setWork]
  · simp [LookupClean, S', setWork, hbt, htc, hsc, hco]
  · simp [S', setWork]
  · simp [S', setWork]
  · simp [S', setWork]

theorem clueFinished (b : Board) (mines : List Bool) (r c : ℕ) (k : Fin 9)
    (S Sₙ Sfin : VStacks) (newFailed : List WorkSym)
    (hcell : PreserveCell S Sₙ)
    (hclueN : Sₙ (.work .clue) = [])
    (hclean : LookupClean Sₙ)
    (htmp3 : Sₙ (.work .tempCount3) = [])
    (hbound : TempBounded mines Sₙ)
    (hfin : Sfin =
      setWork (setWork (setWork Sₙ .failed newFailed) .sum []) .clue [])
    (hnew : newFailed = [] ↔
      S (.work .failed) = [] ∧
        mines.getD (r * b.cols + c) false = false ∧
        b.adjacentMines mines r c = k.val) :
    PreserveCell S Sfin ∧
      LookupClean Sfin ∧
      Sfin (.work .tempCount3) = [] ∧
      Sfin (.work .sum) = [] ∧
      Sfin (.work .clue) = [] ∧
      TempBounded mines Sfin ∧
      (Sfin (.work .failed) = [] ↔
        S (.work .failed) = [] ∧
          mines.getD (r * b.cols + c) false = false ∧
          b.adjacentMines mines r c = k.val) := by
  have htemp : ∀ t, TempIndexSlot t → Sfin (.work t) = Sₙ (.work t) := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [hfin, setWork]
  have hbound' : TempBounded mines Sfin :=
    tempBounded_of_tempPreserve hbound htemp
  rcases hcell with ⟨ht, hw, hr, hc, hrr, hcr, hri, hci, hi, hcl, hout⟩
  have hclue0 : S (.work .clue) = [] := by
    rw [← hcl]
    exact hclueN
  have hcellFin : PreserveCell S Sfin := by
    simp [PreserveCell, hfin, setWork, ht, hw, hr, hc, hrr, hcr, hri, hci, hi,
      hclue0, hout]
  have hcleanFin : LookupClean Sfin := by
    rcases hclean with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, hfin, setWork, hbt, htc, hsc, hco]
  have htmp3Fin : Sfin (.work .tempCount3) = [] := by
    simpa [hfin, setWork] using htmp3
  have hsumFin : Sfin (.work .sum) = [] := by simp [hfin, setWork]
  have hclueFin : Sfin (.work .clue) = [] := by simp [hfin, setWork]
  have hfailedFin :
      (Sfin (.work .failed) = [] ↔
        S (.work .failed) = [] ∧
          mines.getD (r * b.cols + c) false = false ∧
          b.adjacentMines mines r c = k.val) := by
    simpa [hfin, setWork] using hnew
  exact ⟨hcellFin, hcleanFin, htmp3Fin, hsumFin, hclueFin, hbound', hfailedFin⟩

theorem checkSameRight_summary (b : Board) (mines : List Bool) (r c : ℕ)
    (S : VStacks) (s : ℕ) (hc : c < b.cols)
    (hmr : c + 1 < b.cols → r * b.cols + c + 1 < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S)
    (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    ∃ S', Within checkSameRight S S'
        (if c + 1 < b.cols then
           (2 * (S (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
           (6 * mines.length + 7 * (r * b.cols + c + 1) + 6) + 2
         else 3) ∧
      NeighborDone S S' ∧
      S' (.work .sum) =
        unary (s + (if c + 1 < b.cols then bitNat mines (r * b.cols + c + 1) else 0)) ∧
      TempBounded mines S' := by
  let target :=
    if c + 1 < b.cols then
      setWork
        (setWork S .previousIndex (unary (r * b.cols + c + 1)))
        .sum
        (if mines.getD (r * b.cols + c + 1) false then
          .one :: S (.work .sum) else S (.work .sum))
    else S
  have hright := checkSameRight_exits b mines r c S hc hmr hwit hidx hrem hclean
  rcases hright with ⟨n, hrun, hn⟩
  refine ⟨target, within_of_exits hrun hn, ?_, ?_, ?_⟩
  · rcases hclean with ⟨hbt, htc, hsc, hco⟩
    by_cases hcr : c + 1 < b.cols
    · simp [NeighborDone, PreserveTraversal, LookupClean, target, hcr,
        hbt, htc, hsc, hco, htmp3, setWork_of_ne, setWork_output]
    · simp [NeighborDone, PreserveTraversal, LookupClean, target, hcr,
        hbt, htc, hsc, hco, htmp3]
  · by_cases hcr : c + 1 < b.cols
    · simp only [target, hcr, ite_true, setWork_self]
      rw [hsum]
      rw [List.getD_eq_getElem?_getD]
      unfold bitNat
      rw [List.getD_eq_getElem?_getD]
      by_cases hb : (mines[r * b.cols + c + 1]?).getD false = true
      · rw [hb]
        simp only [ite_true, unary]
        rw [List.replicate_succ]
      · have hb' : (mines[r * b.cols + c + 1]?).getD false = false := by
          simpa using hb
        rw [hb']
        simp
    · simp [target, hcr, hsum]
  · by_cases hcr : c + 1 < b.cols
    · simp only [target, hcr, ite_true]
      have h1 := tempBounded_setWork_temp hbound .previousIndex
        (unary (r * b.cols + c + 1)) (by simp [TempIndexSlot])
        (by simp [unary]; omega)
      exact tempBounded_setWork_other h1 .sum _
        (by simp [TempIndexSlot])
    · simpa [target, hcr] using hbound

theorem neighborDone_setWork_temp (S : VStacks) (dst : Slot)
    (x : List WorkSym) (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hdst : TempIndexSlot dst) :
    NeighborDone S (setWork S dst x) := by
  rcases hclean with ⟨hbt, htc, hsc, hco⟩
  rcases hdst with rfl | rfl | rfl | rfl | rfl <;>
    simp [NeighborDone, PreserveTraversal, LookupClean, setWork,
      hbt, htc, hsc, hco, htmp3]

theorem neighborDone_refl (S : VStacks) (hclean : LookupClean S)
    (htmp3 : S (.work .tempCount3) = []) : NeighborDone S S := by
  rcases hclean with ⟨hbt, htc, hsc, hco⟩
  simp [NeighborDone, PreserveTraversal, LookupClean, hbt, htc, hsc, hco, htmp3]

theorem sideLeftNeighbor_summary (src dst : Slot) (bits : List Bool)
    (c cols m s : ℕ) (S : VStacks)
    (hsrcslot : src = .aboveIndex ∨ src = .belowIndex)
    (hdstslot : dst = .abovePrevious ∨ dst = .belowPrevious)
    (hc : c < cols) (hmpos : c = 0 ∨ 0 < m)
    (hmLess : c = 0 ∨ m - 1 < bits.length)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hsrc : S (.work src) = unary m)
    (hcol : S (.work .colIndex) = unary c)
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded bits S) :
    ∃ S', Within
        (ifNonempty .colIndex
          (seq (prepareMinusOne src dst) (addBitAtIndex dst)) vSkip)
        S S'
        (if c = 0 then 3
         else
           (2 * (S (.work dst)).length + 4 * m + 4) +
           (6 * bits.length + 7 * (m - 1) + 6) + 2) ∧
      NeighborDone S S' ∧
      S' (.work .sum) =
        unary (s + (if c = 0 then 0 else bitNat bits (m - 1))) ∧
      S' (.work src) = S (.work src) ∧
      TempBounded bits S' := by
  have hsrcdst : src ≠ dst := by
    rcases hsrcslot with rfl | rfl <;> rcases hdstslot with rfl | rfl <;> decide
  have hsrcscr : src ≠ .scratch := by
    rcases hsrcslot with rfl | rfl <;> decide
  have hdstscr : dst ≠ .scratch := by
    rcases hdstslot with rfl | rfl <;> decide
  have hdsts : TempIndexSlot dst := by
    rcases hdstslot with rfl | rfl <;> simp [TempIndexSlot]
  by_cases hc0 : c = 0
  · have hcol0 : S (.work .colIndex) = [] := by simp [hcol, hc0, unary]
    have hcond := lookupClean_condition hclean
    have hskip := vSkip_exits (setWork S .condition [])
    have hskip' : vSkip.Exits (setWork S .condition []) 1 S := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
      simpa [hU] using hskip
    have hif := within_ifNonempty_false (src := .colIndex)
      (r₁ := seq (prepareMinusOne src dst) (addBitAtIndex dst))
      (r₂ := vSkip) (S := S) (S' := S) (n := 1) (B := 1)
      hcol0 hcond hskip' (by omega)
    refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hc0] using hif
    · rcases hclean with ⟨hbt, htc, hsc, hco⟩
      simp [NeighborDone, PreserveTraversal, LookupClean, hbt, htc, hsc, hco, htmp3]
    · simp [hc0, hsum]
    · rfl
    · exact hbound
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have hmpos' : 0 < m := by omega
    have hmLess' : m - 1 < bits.length := by
      rcases hmLess with h | h
      · omega
      · exact h
    have hcolne : S (.work .colIndex) ≠ [] := by
      rw [hcol]
      simp [unary]
      omega
    have hprep := prepareMinusOne_exits src dst m S hmpos' hsrc
      (lookupClean_scratch hclean) hsrcdst hsrcscr hdstscr
    let S₁ := setWork S dst (unary (m - 1))
    have hS₁done : NeighborDone S S₁ :=
      neighborDone_setWork_temp S dst (unary (m - 1)) hclean htmp3 hdsts
    have hS₁bound : TempBounded bits S₁ :=
      tempBounded_setWork_temp hbound dst (unary (m - 1)) hdsts
        (by simp [unary]; omega)
    have hS₁src : S₁ (.work src) = unary m := by
      change setWork S dst (unary (m - 1)) (.work src) = unary m
      rw [setWork_of_ne (Ne.symm hsrcdst), hsrc]
    have hS₁dst : S₁ (.work dst) = unary (m - 1) := by simp [S₁, setWork]
    have hS₁wit : S₁ (.work .witness) = bits.map WorkSym.bit := by
      have hp := hS₁done.1
      exact hp.2.1.trans hwit
    have hS₁clean : LookupClean S₁ := hS₁done.2.1
    have hS₁tmp3 : S₁ (.work .tempCount3) = [] := hS₁done.2.2
    have hS₁sum : S₁ (.work .sum) = unary s := by
      change setWork S dst (unary (m - 1)) (.work .sum) = unary s
      have hne : dst ≠ .sum := by
        rcases hdstslot with rfl | rfl <;> decide
      rw [setWork_of_ne hne, hsum]
    have hadd := addBitAtIndex_summary dst bits (m - 1) s S₁ hmLess'
      (by rcases hdstslot with rfl | rfl <;> simp [lookupSlots])
      hS₁wit hS₁dst hS₁sum hS₁clean hS₁tmp3
    rcases hadd with ⟨S₂, hrunAdd, hdoneAdd, _, hsumAdd, haddPres⟩
    have hS₂bound : TempBounded bits S₂ :=
      tempBounded_of_tempPreserve hS₁bound haddPres
    have hseq := within_seq (within_of_exits hprep le_rfl) hrunAdd
    have hdone := neighborDone_trans hS₁done hdoneAdd
    rcases hseq with ⟨n, hrun, hn⟩
    have hrun' :
        (seq (prepareMinusOne src dst) (addBitAtIndex dst)).Exits
          (setWork S .condition []) n S₂ := by
      have hU : setWork S .condition [] = S :=
        setWork_same S .condition [] (lookupClean_condition hclean)
      simpa [hU] using hrun
    have hif := ifNonempty_exits_true .colIndex
      (seq (prepareMinusOne src dst) (addBitAtIndex dst)) vSkip
      S hcolne (lookupClean_condition hclean) hrun'
    have hbnd : n + 2 ≤
        (2 * (S (.work dst)).length + 4 * m + 4) +
        (6 * bits.length + 7 * (m - 1) + 6) + 2 := by omega
    refine ⟨S₂, ?_, hdone, ?_, ?_, hS₂bound⟩
    · simpa [hc0] using within_of_exits hif hbnd
    · rw [hsumAdd]
      simp only [hc0, ite_false]
    · have hsrcTemp : TempIndexSlot src := by
        rcases hsrcslot with rfl | rfl <;> simp [TempIndexSlot]
      exact (haddPres src hsrcTemp).trans (hS₁src.trans hsrc.symm)

theorem sideRightNeighbor_summary (src dst : Slot) (bits : List Bool)
    (c cols m s : ℕ) (S : VStacks)
    (hsrcslot : src = .aboveIndex ∨ src = .belowIndex)
    (hdstslot : dst = .abovePrevious ∨ dst = .belowPrevious)
    (hc : c < cols) (hmLess : c + 1 < cols → m + 1 < bits.length)
    (hwit : S (.work .witness) = bits.map WorkSym.bit)
    (hsrc : S (.work src) = unary m)
    (hrem : S (.work .colsRemaining) = unary (cols - c - 1))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded bits S) :
    ∃ S', Within
        (ifNonempty .colsRemaining
          (seq (preparePlusOne src dst) (addBitAtIndex dst)) vSkip)
        S S'
        (if c + 1 < cols then
           (2 * (S (.work dst)).length + 4 * m + 4) +
           (6 * bits.length + 7 * (m + 1) + 6) + 2
         else 3) ∧
      NeighborDone S S' ∧
      S' (.work .sum) =
        unary (s + (if c + 1 < cols then bitNat bits (m + 1) else 0)) ∧
      S' (.work src) = S (.work src) ∧
      TempBounded bits S' := by
  have hsrcdst : src ≠ dst := by
    rcases hsrcslot with rfl | rfl <;> rcases hdstslot with rfl | rfl <;> decide
  have hsrcscr : src ≠ .scratch := by
    rcases hsrcslot with rfl | rfl <;> decide
  have hdstscr : dst ≠ .scratch := by
    rcases hdstslot with rfl | rfl <;> decide
  have hdsts : TempIndexSlot dst := by
    rcases hdstslot with rfl | rfl <;> simp [TempIndexSlot]
  by_cases hcr : c + 1 < cols
  · have hremne : S (.work .colsRemaining) ≠ [] := by
      rw [hrem]
      simp [unary]
      omega
    have hmLess' : m + 1 < bits.length := hmLess hcr
    have hprep := preparePlusOne_exits src dst m S hsrc
      (lookupClean_scratch hclean) hsrcdst hsrcscr hdstscr
    let S₁ := setWork S dst (unary (m + 1))
    have hS₁done : NeighborDone S S₁ :=
      neighborDone_setWork_temp S dst (unary (m + 1)) hclean htmp3 hdsts
    have hS₁bound : TempBounded bits S₁ :=
      tempBounded_setWork_temp hbound dst (unary (m + 1)) hdsts
        (by simp [unary]; omega)
    have hS₁src : S₁ (.work src) = unary m := by
      change setWork S dst (unary (m + 1)) (.work src) = unary m
      rw [setWork_of_ne (Ne.symm hsrcdst), hsrc]
    have hS₁dst : S₁ (.work dst) = unary (m + 1) := by simp [S₁, setWork]
    have hS₁wit : S₁ (.work .witness) = bits.map WorkSym.bit := by
      exact hS₁done.1.2.1.trans hwit
    have hS₁clean : LookupClean S₁ := hS₁done.2.1
    have hS₁tmp3 : S₁ (.work .tempCount3) = [] := hS₁done.2.2
    have hS₁sum : S₁ (.work .sum) = unary s := by
      change setWork S dst (unary (m + 1)) (.work .sum) = unary s
      have hne : dst ≠ .sum := by
        rcases hdstslot with rfl | rfl <;> decide
      rw [setWork_of_ne hne, hsum]
    have hadd := addBitAtIndex_summary dst bits (m + 1) s S₁ hmLess'
      (by rcases hdstslot with rfl | rfl <;> simp [lookupSlots])
      hS₁wit hS₁dst hS₁sum hS₁clean hS₁tmp3
    rcases hadd with ⟨S₂, hrunAdd, hdoneAdd, _, hsumAdd, haddPres⟩
    have hS₂bound : TempBounded bits S₂ :=
      tempBounded_of_tempPreserve hS₁bound haddPres
    have hseq := within_seq (within_of_exits hprep le_rfl) hrunAdd
    have hdone := neighborDone_trans hS₁done hdoneAdd
    rcases hseq with ⟨n, hrun, hn⟩
    have hrun' :
        (seq (preparePlusOne src dst) (addBitAtIndex dst)).Exits
          (setWork S .condition []) n S₂ := by
      have hU : setWork S .condition [] = S :=
        setWork_same S .condition [] (lookupClean_condition hclean)
      simpa [hU] using hrun
    have hif := ifNonempty_exits_true .colsRemaining
      (seq (preparePlusOne src dst) (addBitAtIndex dst)) vSkip
      S hremne (lookupClean_condition hclean) hrun'
    have hbnd : n + 2 ≤
        (2 * (S (.work dst)).length + 4 * m + 4) +
        (6 * bits.length + 7 * (m + 1) + 6) + 2 := by omega
    refine ⟨S₂, ?_, hdone, ?_, ?_, hS₂bound⟩
    · simpa [hcr] using within_of_exits hif hbnd
    · rw [hsumAdd]
      simp only [hcr, ite_true]
    · have hsrcTemp : TempIndexSlot src := by
        rcases hsrcslot with rfl | rfl <;> simp [TempIndexSlot]
      exact (haddPres src hsrcTemp).trans (hS₁src.trans hsrc.symm)
  · have hrem0 : S (.work .colsRemaining) = [] := by
      rw [hrem]
      have hsub : cols - c - 1 = 0 := by omega
      rw [hsub]
      rfl
    have hcond := lookupClean_condition hclean
    have hskip := vSkip_exits (setWork S .condition [])
    have hskip' : vSkip.Exits (setWork S .condition []) 1 S := by
      have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
      simpa [hU] using hskip
    have hif := within_ifNonempty_false (src := .colsRemaining)
      (r₁ := seq (preparePlusOne src dst) (addBitAtIndex dst))
      (r₂ := vSkip) (S := S) (S' := S) (n := 1) (B := 1)
      hrem0 hcond hskip' (by omega)
    refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hcr] using hif
    · rcases hclean with ⟨hbt, htc, hsc, hco⟩
      simp [NeighborDone, PreserveTraversal, LookupClean, hbt, htc, hsc, hco, htmp3]
    · simp [hcr, hsum]
    · rfl
    · exact hbound

theorem prepareAboveCenter_summary (b : Board) (mines : List Bool) (r c s : ℕ)
    (S : VStacks) (hrpos : 0 < r) (hc : c < b.cols)
    (hm : (r - 1) * b.cols + c < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    let m := r * b.cols + c
    let above := (r - 1) * b.cols + c
    ∃ S', Within
        (seq (prepareSubCols .index .cols .aboveIndex .tempCount3)
          (addBitAtIndex .aboveIndex)) S S'
        ((2 * (S (.work .aboveIndex)).length + 4 * m + 9 * b.cols + 6) +
          (6 * mines.length + 7 * above + 6)) ∧
      NeighborDone S S' ∧
      S' (.work .aboveIndex) = unary above ∧
      S' (.work .sum) = unary (s + bitNat mines above) ∧
      TempBounded mines S' := by
  dsimp only
  let m := r * b.cols + c
  let above := (r - 1) * b.cols + c
  have hcolsle : b.cols ≤ m := by
    have hr1 : 1 ≤ r := Nat.succ_le_of_lt hrpos
    have hmul : 1 * b.cols ≤ r * b.cols := Nat.mul_le_mul_right b.cols hr1
    simp at hmul
    omega
  have hsub : m - b.cols = above := by
    exact sub_cols_index r c b.cols hrpos
  have hprep := prepareSubCols_exits .index .cols .aboveIndex .tempCount3
    m b.cols S hidx hcols hcolsle (lookupClean_scratch hclean) htmp3
    (lookupClean_condition hclean)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hprep' : (prepareSubCols .index .cols .aboveIndex .tempCount3).Exits S
      (2 * (S (.work .aboveIndex)).length + 4 * m + 9 * b.cols + 6)
      (setWork S .aboveIndex (unary above)) := by
    convert hprep using 1
    rw [hsub]
  let S₁ := setWork S .aboveIndex (unary above)
  have hS₁done : NeighborDone S S₁ :=
    neighborDone_setWork_temp S .aboveIndex (unary above) hclean htmp3
      (by simp [TempIndexSlot])
  have hS₁bound : TempBounded mines S₁ :=
    tempBounded_setWork_temp hbound .aboveIndex (unary above)
      (by simp [TempIndexSlot]) (by simp [unary]; omega)
  have hS₁idx : S₁ (.work .aboveIndex) = unary above := by simp [S₁, setWork]
  have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit := by
    change setWork S .aboveIndex (unary above) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.aboveIndex ≠ Slot.witness), hwit]
  have hmAbove : above < mines.length := hm
  have hS₁sum : S₁ (.work .sum) = unary s := by
    change setWork S .aboveIndex (unary above) (.work .sum) = unary s
    rw [setWork_of_ne (by decide : Slot.aboveIndex ≠ Slot.sum), hsum]
  have hadd := addBitAtIndex_summary .aboveIndex mines above s S₁ hmAbove
    (by simp [lookupSlots]) hS₁wit hS₁idx hS₁sum hS₁done.2.1 hS₁done.2.2
  rcases hadd with ⟨S₂, hrunAdd, hdoneAdd, haddIdx, haddSum, haddPres⟩
  have hS₂bound : TempBounded mines S₂ :=
    tempBounded_of_tempPreserve hS₁bound haddPres
  refine ⟨S₂, ?_, neighborDone_trans hS₁done hdoneAdd, haddIdx, haddSum, hS₂bound⟩
  exact within_seq (within_of_exits hprep' le_rfl) hrunAdd

theorem prepareBelowCenter_summary (b : Board) (mines : List Bool) (r c s : ℕ)
    (S : VStacks) (hc : c < b.cols)
    (hm : (r + 1) * b.cols + c < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    let m := r * b.cols + c
    let below := (r + 1) * b.cols + c
    ∃ S', Within
        (seq (prepareAddCols .index .cols .belowIndex)
          (addBitAtIndex .belowIndex)) S S'
        ((2 * (S (.work .belowIndex)).length + 4 * m + 4 * b.cols + 5) +
          (6 * mines.length + 7 * below + 6)) ∧
      NeighborDone S S' ∧
      S' (.work .belowIndex) = unary below ∧
      S' (.work .sum) = unary (s + bitNat mines below) ∧
      TempBounded mines S' := by
  dsimp only
  let m := r * b.cols + c
  let below := (r + 1) * b.cols + c
  have haddCols : m + b.cols = below := by
    exact add_cols_index r c b.cols
  have hprep := prepareAddCols_exits .index .cols .belowIndex m b.cols S hidx hcols
    (lookupClean_scratch hclean)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hprep' : (prepareAddCols .index .cols .belowIndex).Exits S
      (2 * (S (.work .belowIndex)).length + 4 * m + 4 * b.cols + 5)
      (setWork S .belowIndex (unary below)) := by
    convert hprep using 1
    rw [haddCols]
  let S₁ := setWork S .belowIndex (unary below)
  have hS₁done : NeighborDone S S₁ :=
    neighborDone_setWork_temp S .belowIndex (unary below) hclean htmp3
      (by simp [TempIndexSlot])
  have hS₁bound : TempBounded mines S₁ :=
    tempBounded_setWork_temp hbound .belowIndex (unary below)
      (by simp [TempIndexSlot]) (by simp [unary]; omega)
  have hS₁idx : S₁ (.work .belowIndex) = unary below := by simp [S₁, setWork]
  have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit := by
    change setWork S .belowIndex (unary below) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.belowIndex ≠ Slot.witness), hwit]
  have hmBelow : below < mines.length := hm
  have hS₁sum : S₁ (.work .sum) = unary s := by
    change setWork S .belowIndex (unary below) (.work .sum) = unary s
    rw [setWork_of_ne (by decide : Slot.belowIndex ≠ Slot.sum), hsum]
  have hadd := addBitAtIndex_summary .belowIndex mines below s S₁ hmBelow
    (by simp [lookupSlots]) hS₁wit hS₁idx hS₁sum hS₁done.2.1 hS₁done.2.2
  rcases hadd with ⟨S₂, hrunAdd, hdoneAdd, haddIdx, haddSum, haddPres⟩
  have hS₂bound : TempBounded mines S₂ :=
    tempBounded_of_tempPreserve hS₁bound haddPres
  refine ⟨S₂, ?_, neighborDone_trans hS₁done hdoneAdd, haddIdx, haddSum, hS₂bound⟩
  exact within_seq (within_of_exits hprep' le_rfl) hrunAdd

/-- A board-local linear scale used to give every traversal step a uniform
polynomial budget. -/
def workScale (b : Board) (mines : List Bool) : ℕ :=
  b.rows + b.cols + b.rows * b.cols + mines.length + 16

def rowBudget (b : Board) (mines : List Bool) : ℕ :=
  b.cols * (5000000 * workScale b mines) +
    2 * (5000000 * workScale b mines) +
    100 * workScale b mines

def traverseBudget (b : Board) (mines : List Bool) : ℕ :=
  (4 * b.rows + 2) + (b.rows * rowBudget b mines + b.rows + 1)

theorem rowMajor_lt (r c rows cols : ℕ) (hr : r < rows) (hc : c < cols) :
    r * cols + c < rows * cols := by
  have hle : (r + 1) * cols ≤ rows * cols :=
    Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hr)
  have hlt : r * cols + c < (r + 1) * cols := by
    rw [Nat.add_mul]
    simp
    omega
  exact hlt.trans_le hle

theorem rowMajor_div_cols (r c cols : ℕ) (hc : c < cols) :
    (r * cols + c) / cols = r := by
  have hpos : 0 < cols := by omega
  rw [Nat.mul_comm r cols, Nat.mul_add_div hpos]
  rw [Nat.div_eq_of_lt hc, Nat.add_zero]

theorem rowMajor_mod_cols (r c cols : ℕ) (hc : c < cols) :
    (r * cols + c) % cols = c := by
  rw [Nat.mul_add_mod' r cols c, Nat.mod_eq_of_lt hc]

def sameRowContribution (b : Board) (mines : List Bool) (r c : ℕ) : ℕ :=
  (if c = 0 then 0 else bitNat mines (r * b.cols + c - 1)) +
  (if c + 1 < b.cols then bitNat mines (r * b.cols + c + 1) else 0)

def aboveContribution (b : Board) (mines : List Bool) (r c : ℕ) : ℕ :=
  if r = 0 then 0
  else
    let above := (r - 1) * b.cols + c
    (if c = 0 then 0 else bitNat mines (above - 1)) +
    bitNat mines above +
    (if c + 1 < b.cols then bitNat mines (above + 1) else 0)

def belowContribution (b : Board) (mines : List Bool) (r c : ℕ) : ℕ :=
  if r + 1 < b.rows then
    let below := (r + 1) * b.cols + c
    (if c = 0 then 0 else bitNat mines (below - 1)) +
    bitNat mines below +
    (if c + 1 < b.cols then bitNat mines (below + 1) else 0)
  else 0

theorem sameRowContribution_eq (b : Board) (mines : List Bool) (r c : ℕ) :
    sameRowContribution b mines r c =
      (if c = 0 then 0 else bitNat mines (r * b.cols + (c - 1))) +
      (if c + 1 < b.cols then bitNat mines (r * b.cols + (c + 1)) else 0) := by
  unfold sameRowContribution
  rw [index_add_one_eq (r * b.cols) c]
  by_cases hc0 : c = 0
  · simp [hc0]
  · have heq := index_sub_one_eq (r * b.cols) c (by omega)
    simp [hc0, heq]

theorem aboveContribution_eq (b : Board) (mines : List Bool) (r c : ℕ) :
    aboveContribution b mines r c =
      if r = 0 then 0
      else
        (if c = 0 then 0 else bitNat mines ((r - 1) * b.cols + (c - 1))) +
        bitNat mines ((r - 1) * b.cols + c) +
        (if c + 1 < b.cols then
          bitNat mines ((r - 1) * b.cols + (c + 1)) else 0) := by
  unfold aboveContribution
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp only [hr0, ite_false]
    rw [index_add_one_eq ((r - 1) * b.cols) c]
    by_cases hc0 : c = 0
    · simp [hc0]
    · have heq := index_sub_one_eq ((r - 1) * b.cols) c (by omega)
      simp [hc0, heq]

theorem belowContribution_eq (b : Board) (mines : List Bool) (r c : ℕ) :
    belowContribution b mines r c =
      if r + 1 < b.rows then
        (if c = 0 then 0 else bitNat mines ((r + 1) * b.cols + (c - 1))) +
        bitNat mines ((r + 1) * b.cols + c) +
        (if c + 1 < b.cols then
          bitNat mines ((r + 1) * b.cols + (c + 1)) else 0)
      else 0 := by
  unfold belowContribution
  by_cases hrb : r + 1 < b.rows
  · simp only [hrb, ite_true]
    rw [index_add_one_eq ((r + 1) * b.cols) c]
    by_cases hc0 : c = 0
    · simp [hc0]
    · have heq := index_sub_one_eq ((r + 1) * b.cols) c (by omega)
      simp [hc0, heq]
  · simp [hrb]

theorem contributions_eq_verifierAdjacent (b : Board) (mines : List Bool)
    (r c : ℕ) :
    sameRowContribution b mines r c +
      aboveContribution b mines r c +
      belowContribution b mines r c =
    verifierAdjacentMines b mines r c := by
  unfold verifierAdjacentMines
  rw [sameRowContribution_eq, aboveContribution_eq, belowContribution_eq]
  omega

theorem sameRowContribution_le_two (b : Board) (mines : List Bool) (r c : ℕ) :
    sameRowContribution b mines r c ≤ 2 := by
  have h1 := bitNat_le_one mines (r * b.cols + c - 1)
  have h2 := bitNat_le_one mines (r * b.cols + c + 1)
  unfold sameRowContribution
  split_ifs <;> omega

theorem aboveContribution_le_three (b : Board) (mines : List Bool) (r c : ℕ) :
    aboveContribution b mines r c ≤ 3 := by
  let above := (r - 1) * b.cols + c
  have h1 := bitNat_le_one mines (above - 1)
  have h2 := bitNat_le_one mines above
  have h3 := bitNat_le_one mines (above + 1)
  unfold aboveContribution
  dsimp only [above] at h1 h2 h3 ⊢
  split_ifs <;> omega

theorem belowContribution_le_three (b : Board) (mines : List Bool) (r c : ℕ) :
    belowContribution b mines r c ≤ 3 := by
  let below := (r + 1) * b.cols + c
  have h1 := bitNat_le_one mines (below - 1)
  have h2 := bitNat_le_one mines below
  have h3 := bitNat_le_one mines (below + 1)
  unfold belowContribution
  dsimp only [below] at h1 h2 h3 ⊢
  split_ifs <;> omega

theorem verifierAdjacentMines_le_eight (b : Board) (mines : List Bool)
    (r c : ℕ) :
    verifierAdjacentMines b mines r c ≤ 8 := by
  rw [← contributions_eq_verifierAdjacent]
  have h1 := sameRowContribution_le_two b mines r c
  have h2 := aboveContribution_le_three b mines r c
  have h3 := belowContribution_le_three b mines r c
  omega

theorem checkAboveNeighbors_summary (b : Board) (mines : List Bool) (r c s : ℕ)
    (S : VStacks) (hr : r < b.rows) (hrpos : 0 < r) (hc : c < b.cols)
    (hmAbove : (r - 1) * b.cols + c < mines.length)
    (hmAboveLeft : c = 0 ∨ (r - 1) * b.cols + c - 1 < mines.length)
    (hmAboveRight : c + 1 < b.cols → (r - 1) * b.cols + c + 1 < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    let above := (r - 1) * b.cols + c
    let contribution :=
      (if c = 0 then 0 else bitNat mines (above - 1)) +
      bitNat mines above +
      (if c + 1 < b.cols then bitNat mines (above + 1) else 0)
    ∃ S', Within checkAboveNeighbors S S'
        (50000 * workScale b mines) ∧
      NeighborDone S S' ∧
      S' (.work .sum) = unary (s + contribution) ∧
      TempBounded mines S' := by
  dsimp only
  let above := (r - 1) * b.cols + c
  let contribution :=
    (if c = 0 then 0 else bitNat mines (above - 1)) +
    bitNat mines above +
    (if c + 1 < b.cols then bitNat mines (above + 1) else 0)
  let W := workScale b mines
  let m := r * b.cols + c
  have hmLt : m < b.rows * b.cols := rowMajor_lt r c b.rows b.cols hr hc
  have haboveLt : above < b.rows * b.cols := by
    exact rowMajor_lt (r - 1) c b.rows b.cols (by omega) hc
  have hcenter := prepareAboveCenter_summary b mines r c s S hrpos hc hmAbove
    hwit hcols hidx hsum hclean htmp3 hbound
  rcases hcenter with ⟨S₁, hcenterRun, hcenterDone, hcenterIdx, hcenterSum,
    hcenterBound⟩
  have hcenterLe :
      (2 * (S (.work .aboveIndex)).length + 4 * m + 9 * b.cols + 6) +
        (6 * mines.length + 7 * above + 6) ≤ 10000 * W := by
    rcases hbound with ⟨hp, ha, hb, hap, hbp⟩
    unfold W workScale
    dsimp only [m, above] at hmLt haboveLt ⊢
    omega
  have hcenterRun' : Within
      (seq (prepareSubCols .index .cols .aboveIndex .tempCount3)
        (addBitAtIndex .aboveIndex)) S S₁ (10000 * W) :=
    within_mono hcenterRun hcenterLe
  have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hcenterDone.1).trans hwit
  have hS₁col : S₁ (.work .colIndex) = unary c :=
    (preserveTraversal_colIndex hcenterDone.1).trans hcol
  have hS₁rem : S₁ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hcenterDone.1).trans hrem
  have hmposAbove : c = 0 ∨ 0 < above := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      dsimp only [above]
      omega
  let s₁ := s + bitNat mines above
  have hleft := sideLeftNeighbor_summary .aboveIndex .abovePrevious mines
    c b.cols above s₁ S₁ (by simp) (by simp) hc
    hmposAbove hmAboveLeft hS₁wit hcenterIdx hS₁col
    (by simpa [s₁] using hcenterSum)
    hcenterDone.2.1 hcenterDone.2.2 hcenterBound
  rcases hleft with ⟨S₂, hleftRun, hleftDone, hleftSum, hleftSrc, hleftBound⟩
  have hleftLe :
      (if c = 0 then 3
       else
         (2 * (S₁ (.work .abovePrevious)).length + 4 * above + 4) +
         (6 * mines.length + 7 * (above - 1) + 6) + 2) ≤ 10000 * W := by
    by_cases hc0 : c = 0
    · simp [hc0]
      unfold W workScale
      omega
    · simp [hc0]
      rcases hcenterBound with ⟨_, _, _, hap, _⟩
      have hsuble : above - 1 ≤ above := Nat.sub_le _ _
      unfold W workScale
      omega
  have hleftRun' : Within
      (ifNonempty .colIndex
        (seq (prepareMinusOne .aboveIndex .abovePrevious)
          (addBitAtIndex .abovePrevious)) vSkip)
      S₁ S₂ (10000 * W) :=
    within_mono hleftRun hleftLe
  have hS₂done : NeighborDone S S₂ :=
    neighborDone_trans hcenterDone hleftDone
  have hS₂above : S₂ (.work .aboveIndex) = unary above :=
    hleftSrc.trans hcenterIdx
  have hS₂wit : S₂ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hS₂done.1).trans hwit
  have hS₂rem : S₂ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hS₂done.1).trans hrem
  let s₂ := s₁ + (if c = 0 then 0 else bitNat mines (above - 1))
  have hright := sideRightNeighbor_summary .aboveIndex .abovePrevious mines
    c b.cols above s₂ S₂ (by simp) (by simp) hc hmAboveRight
    hS₂wit hS₂above hS₂rem (by simpa [s₂] using hleftSum)
    hS₂done.2.1 hS₂done.2.2 hleftBound
  rcases hright with ⟨S₃, hrightRun, hrightDone, hrightSum, _, hrightBound⟩
  have hrightLe :
      (if c + 1 < b.cols then
         (2 * (S₂ (.work .abovePrevious)).length + 4 * above + 4) +
         (6 * mines.length + 7 * (above + 1) + 6) + 2
       else 3) ≤ 10000 * W := by
    by_cases hcr : c + 1 < b.cols
    · simp [hcr]
      rcases hleftBound with ⟨_, _, _, hap, _⟩
      have haboveSucc : above + 1 < b.rows * b.cols := by
        have h := rowMajor_lt (r - 1) (c + 1) b.rows b.cols (by omega) hcr
        have heq := index_add_one_eq ((r - 1) * b.cols) c
        rw [heq]
        exact h
      unfold W workScale
      omega
    · simp [hcr]
      unfold W workScale
      omega
  have hrightRun' : Within
      (ifNonempty .colsRemaining
        (seq (preparePlusOne .aboveIndex .abovePrevious)
          (addBitAtIndex .abovePrevious)) vSkip)
      S₂ S₃ (10000 * W) :=
    within_mono hrightRun hrightLe
  have hseq := within_seq (within_seq hcenterRun' hleftRun') hrightRun'
  have hdone := neighborDone_trans hS₂done hrightDone
  have hfinal : Within checkAboveNeighbors S S₃ (50000 * W) := by
    rcases hseq with ⟨n, hrun, hn⟩
    have hW : 1 ≤ W := by unfold W workScale; omega
    refine ⟨n, ?_, by omega⟩
    simpa [checkAboveNeighbors] using hrun
  refine ⟨S₃, hfinal, hdone, ?_, hrightBound⟩
  rw [hrightSum]
  congr 1
  dsimp only [s₁, s₂, contribution, above]
  omega

theorem checkBelowNeighbors_summary (b : Board) (mines : List Bool) (r c s : ℕ)
    (S : VStacks) (hrBelow : r + 1 < b.rows) (hc : c < b.cols)
    (hmBelow : (r + 1) * b.cols + c < mines.length)
    (hmBelowLeft : c = 0 ∨ (r + 1) * b.cols + c - 1 < mines.length)
    (hmBelowRight : c + 1 < b.cols → (r + 1) * b.cols + c + 1 < mines.length)
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    let below := (r + 1) * b.cols + c
    let contribution :=
      (if c = 0 then 0 else bitNat mines (below - 1)) +
      bitNat mines below +
      (if c + 1 < b.cols then bitNat mines (below + 1) else 0)
    ∃ S', Within checkBelowNeighbors S S'
        (50000 * workScale b mines) ∧
      NeighborDone S S' ∧
      S' (.work .sum) = unary (s + contribution) ∧
      TempBounded mines S' := by
  dsimp only
  let below := (r + 1) * b.cols + c
  let contribution :=
    (if c = 0 then 0 else bitNat mines (below - 1)) +
    bitNat mines below +
    (if c + 1 < b.cols then bitNat mines (below + 1) else 0)
  let W := workScale b mines
  let m := r * b.cols + c
  have hmLt : m < b.rows * b.cols := rowMajor_lt r c b.rows b.cols (by omega) hc
  have hbelowLt : below < b.rows * b.cols := by
    exact rowMajor_lt (r + 1) c b.rows b.cols hrBelow hc
  have hcenter := prepareBelowCenter_summary b mines r c s S hc hmBelow
    hwit hcols hidx hsum hclean htmp3 hbound
  rcases hcenter with ⟨S₁, hcenterRun, hcenterDone, hcenterIdx, hcenterSum,
    hcenterBound⟩
  have hcenterLe :
      (2 * (S (.work .belowIndex)).length + 4 * m + 4 * b.cols + 5) +
        (6 * mines.length + 7 * below + 6) ≤ 10000 * W := by
    rcases hbound with ⟨_, _, hb, _, _⟩
    unfold W workScale
    dsimp only [m, below] at hmLt hbelowLt ⊢
    omega
  have hcenterRun' : Within
      (seq (prepareAddCols .index .cols .belowIndex)
        (addBitAtIndex .belowIndex)) S S₁ (10000 * W) :=
    within_mono hcenterRun hcenterLe
  have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hcenterDone.1).trans hwit
  have hS₁col : S₁ (.work .colIndex) = unary c :=
    (preserveTraversal_colIndex hcenterDone.1).trans hcol
  have hS₁rem : S₁ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hcenterDone.1).trans hrem
  have hmposBelow : c = 0 ∨ 0 < below := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      dsimp only [below]
      omega
  let s₁ := s + bitNat mines below
  have hleft := sideLeftNeighbor_summary .belowIndex .belowPrevious mines
    c b.cols below s₁ S₁ (by simp) (by simp) hc
    hmposBelow hmBelowLeft hS₁wit hcenterIdx hS₁col
    (by simpa [s₁] using hcenterSum)
    hcenterDone.2.1 hcenterDone.2.2 hcenterBound
  rcases hleft with ⟨S₂, hleftRun, hleftDone, hleftSum, hleftSrc, hleftBound⟩
  have hleftLe :
      (if c = 0 then 3
       else
         (2 * (S₁ (.work .belowPrevious)).length + 4 * below + 4) +
         (6 * mines.length + 7 * (below - 1) + 6) + 2) ≤ 10000 * W := by
    by_cases hc0 : c = 0
    · simp [hc0]
      unfold W workScale
      omega
    · simp [hc0]
      rcases hcenterBound with ⟨_, _, _, _, hbp⟩
      have hsuble : below - 1 ≤ below := Nat.sub_le _ _
      unfold W workScale
      omega
  have hleftRun' : Within
      (ifNonempty .colIndex
        (seq (prepareMinusOne .belowIndex .belowPrevious)
          (addBitAtIndex .belowPrevious)) vSkip)
      S₁ S₂ (10000 * W) :=
    within_mono hleftRun hleftLe
  have hS₂done : NeighborDone S S₂ :=
    neighborDone_trans hcenterDone hleftDone
  have hS₂below : S₂ (.work .belowIndex) = unary below :=
    hleftSrc.trans hcenterIdx
  have hS₂wit : S₂ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hS₂done.1).trans hwit
  have hS₂rem : S₂ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hS₂done.1).trans hrem
  let s₂ := s₁ + (if c = 0 then 0 else bitNat mines (below - 1))
  have hright := sideRightNeighbor_summary .belowIndex .belowPrevious mines
    c b.cols below s₂ S₂ (by simp) (by simp) hc hmBelowRight
    hS₂wit hS₂below hS₂rem (by simpa [s₂] using hleftSum)
    hS₂done.2.1 hS₂done.2.2 hleftBound
  rcases hright with ⟨S₃, hrightRun, hrightDone, hrightSum, _, hrightBound⟩
  have hrightLe :
      (if c + 1 < b.cols then
         (2 * (S₂ (.work .belowPrevious)).length + 4 * below + 4) +
         (6 * mines.length + 7 * (below + 1) + 6) + 2
       else 3) ≤ 10000 * W := by
    by_cases hcr : c + 1 < b.cols
    · simp [hcr]
      rcases hleftBound with ⟨_, _, _, _, hbp⟩
      have hbelowSucc : below + 1 < b.rows * b.cols := by
        have h := rowMajor_lt (r + 1) (c + 1) b.rows b.cols hrBelow hcr
        have heq := index_add_one_eq ((r + 1) * b.cols) c
        rw [heq]
        exact h
      unfold W workScale
      omega
    · simp [hcr]
      unfold W workScale
      omega
  have hrightRun' : Within
      (ifNonempty .colsRemaining
        (seq (preparePlusOne .belowIndex .belowPrevious)
          (addBitAtIndex .belowPrevious)) vSkip)
      S₂ S₃ (10000 * W) :=
    within_mono hrightRun hrightLe
  have hseq := within_seq (within_seq hcenterRun' hleftRun') hrightRun'
  have hdone := neighborDone_trans hS₂done hrightDone
  have hfinal : Within checkBelowNeighbors S S₃ (50000 * W) := by
    rcases hseq with ⟨n, hrun, hn⟩
    have hW : 1 ≤ W := by unfold W workScale; omega
    refine ⟨n, ?_, by omega⟩
    simpa [checkBelowNeighbors] using hrun
  refine ⟨S₃, hfinal, hdone, ?_, hrightBound⟩
  rw [hrightSum]
  congr 1
  dsimp only [s₁, s₂, contribution, below]
  omega

theorem checkNeighbors_summary (b : Board) (mines : List Bool) (r c s : ℕ)
    (S : VStacks) (hr : r < b.rows) (hc : c < b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hrow : S (.work .rowIndex) = unary r)
    (hrowsRem : S (.work .rowsRemaining) = unary (b.rows - r - 1))
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum : S (.work .sum) = unary s)
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    ∃ S', Within checkNeighbors S S'
        (500000 * workScale b mines) ∧
      NeighborDone S S' ∧
      S' (.work .sum) =
        unary (s + sameRowContribution b mines r c +
          aboveContribution b mines r c + belowContribution b mines r c) ∧
      TempBounded mines S' := by
  let W := workScale b mines
  let same := sameRowContribution b mines r c
  let above := aboveContribution b mines r c
  let below := belowContribution b mines r c
  let leftBit := if c = 0 then 0 else bitNat mines (r * b.cols + c - 1)
  let rightBit := if c + 1 < b.cols then bitNat mines (r * b.cols + c + 1) else 0
  let s₁ := s + leftBit
  let s₂ := s₁ + rightBit
  let s₃ := s₂ + above
  have hW : 1 ≤ W := by unfold W workScale; omega
  have hm : r * b.cols + c < mines.length := by
    have h := rowMajor_lt r c b.rows b.cols hr hc
    omega
  have hleft := checkSameLeft_summary b mines r c S s hr hc hm hwit hidx hcol hsum
    hclean htmp3 hbound
  rcases hleft with ⟨S₁, hleftRun, hleftDone, hleftSum, hleftBound⟩
  have hleftLe :
      (if c = 0 then 3
       else
         (2 * (S (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
         (6 * mines.length + 7 * (r * b.cols + c - 1) + 6) + 2) ≤ 10000 * W := by
    by_cases hc0 : c = 0
    · simp [hc0]
      unfold W workScale
      omega
    · simp [hc0]
      rcases hbound with ⟨hp, _, _, _, _⟩
      unfold W workScale
      omega
  have hleftRun' : Within checkSameLeft S S₁ (10000 * W) :=
    within_mono hleftRun hleftLe
  have hS₁sum : S₁ (.work .sum) = unary s₁ := by
    simpa [s₁, leftBit] using hleftSum
  have hS₁wit : S₁ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hleftDone.1).trans hwit
  have hS₁idx : S₁ (.work .index) = unary (r * b.cols + c) :=
    (preserveTraversal_index hleftDone.1).trans hidx
  have hS₁rem : S₁ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hleftDone.1).trans hrem
  have hmr : c + 1 < b.cols → r * b.cols + c + 1 < mines.length := by
    intro hcr
    have h := rowMajor_lt r (c + 1) b.rows b.cols hr hcr
    omega
  have hright := checkSameRight_summary b mines r c S₁ s₁ hc hmr hS₁wit hS₁idx
    hS₁rem hS₁sum hleftDone.2.1 hleftDone.2.2 hleftBound
  rcases hright with ⟨S₂, hrightRun, hrightDone, hrightSum, hrightBound⟩
  have hrightLe :
      (if c + 1 < b.cols then
         (2 * (S₁ (.work .previousIndex)).length + 4 * (r * b.cols + c) + 4) +
         (6 * mines.length + 7 * (r * b.cols + c + 1) + 6) + 2
       else 3) ≤ 10000 * W := by
    by_cases hcr : c + 1 < b.cols
    · simp [hcr]
      rcases hleftBound with ⟨hp, _, _, _, _⟩
      unfold W workScale
      omega
    · simp [hcr]
      unfold W workScale
      omega
  have hrightRun' : Within checkSameRight S₁ S₂ (10000 * W) :=
    within_mono hrightRun hrightLe
  have hS₂sum : S₂ (.work .sum) = unary s₂ := by
    simpa [s₂, rightBit] using hrightSum
  have hDone12 : NeighborDone S S₂ := neighborDone_trans hleftDone hrightDone
  have hS₂wit : S₂ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hDone12.1).trans hwit
  have hS₂cols : S₂ (.work .cols) = unary b.cols :=
    (preserveTraversal_cols hDone12.1).trans hcols
  have hS₂idx : S₂ (.work .index) = unary (r * b.cols + c) :=
    (preserveTraversal_index hDone12.1).trans hidx
  have hS₂col : S₂ (.work .colIndex) = unary c :=
    (preserveTraversal_colIndex hDone12.1).trans hcol
  have hS₂rem : S₂ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hDone12.1).trans hrem
  have hS₂row : S₂ (.work .rowIndex) = unary r :=
    (preserveTraversal_rowIndex hDone12.1).trans hrow
  have hS₂rowsRem : S₂ (.work .rowsRemaining) = unary (b.rows - r - 1) :=
    (preserveTraversal_rowsRemaining hDone12.1).trans hrowsRem
  have hAboveStep :
      ∃ S₃, Within (ifNonempty .rowIndex checkAboveNeighbors vSkip)
          S₂ S₃ (100000 * W) ∧
        NeighborDone S₂ S₃ ∧
        S₃ (.work .sum) = unary (s₂ + above) ∧
        TempBounded mines S₃ := by
    by_cases hr0 : r = 0
    · have hrow0 : S₂ (.work .rowIndex) = [] := by simp [hS₂row, hr0, unary]
      have hcond := lookupClean_condition hDone12.2.1
      have hskip := vSkip_exits (setWork S₂ .condition [])
      have hskip' : vSkip.Exits (setWork S₂ .condition []) 1 S₂ := by
        have hU : setWork S₂ .condition [] = S₂ :=
          setWork_same S₂ .condition [] hcond
        simpa [hU] using hskip
      have hif := within_ifNonempty_false (src := .rowIndex)
        (r₁ := checkAboveNeighbors) (r₂ := vSkip)
        (S := S₂) (S' := S₂) (n := 1) (B := 1)
        hrow0 hcond hskip' (by omega)
      have hclean2 := hDone12.2.1
      have ht2 := hDone12.2.2
      rcases hclean2 with ⟨hbt, htc, hsc, hco⟩
      refine ⟨S₂, ?_, ?_, ?_, hrightBound⟩
      · refine within_mono (by simpa [hr0] using hif) ?_
        omega
      · simp [NeighborDone, PreserveTraversal, LookupClean, hbt, htc, hsc, hco, ht2]
      · simpa [above, aboveContribution, hr0] using hS₂sum
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hrowne : S₂ (.work .rowIndex) ≠ [] := by
        rw [hS₂row]
        simp [unary]
        omega
      have hmAbove : (r - 1) * b.cols + c < mines.length := by
        have h := rowMajor_lt (r - 1) c b.rows b.cols (by omega) hc
        omega
      have hmAboveLeft : c = 0 ∨ (r - 1) * b.cols + c - 1 < mines.length := by
        by_cases hc0 : c = 0
        · exact Or.inl hc0
        · right
          have h := rowMajor_lt (r - 1) (c - 1) b.rows b.cols (by omega) (by omega)
          have heq := index_sub_one_eq ((r - 1) * b.cols) c (by omega)
          rw [heq]
          omega
      have hmAboveRight :
          c + 1 < b.cols → (r - 1) * b.cols + c + 1 < mines.length := by
        intro hcr
        have h := rowMajor_lt (r - 1) (c + 1) b.rows b.cols (by omega) hcr
        have heq := index_add_one_eq ((r - 1) * b.cols) c
        rw [heq]
        omega
      have hrun := checkAboveNeighbors_summary b mines r c s₂ S₂ hr hrpos hc
        hmAbove hmAboveLeft hmAboveRight hS₂wit hS₂cols hS₂idx hS₂col hS₂rem
        hS₂sum hDone12.2.1 hDone12.2.2 hrightBound
      rcases hrun with ⟨S₃, hAboveRun, hAboveDone, hAboveSum, hAboveBound⟩
      have hAbSum' : S₃ (.work .sum) = unary (s₂ + above) := by
        simpa [above, aboveContribution, hr0, s₂] using hAboveSum
      rcases hAboveRun with ⟨n, hrunExits, hn⟩
      have hrunCond : checkAboveNeighbors.Exits (setWork S₂ .condition []) n S₃ := by
        have hU : setWork S₂ .condition [] = S₂ :=
          setWork_same S₂ .condition [] (lookupClean_condition hDone12.2.1)
        simpa [hU] using hrunExits
      have hif := within_ifNonempty_true (src := .rowIndex)
        (r₁ := checkAboveNeighbors) (r₂ := vSkip)
        (S := S₂) (S' := S₃) (n := n) (B := 50000 * W)
        hrowne (lookupClean_condition hDone12.2.1) hrunCond hn
      refine ⟨S₃, ?_, hAboveDone, hAbSum', hAboveBound⟩
      refine within_mono hif ?_
      omega
  rcases hAboveStep with ⟨S₃, hAboveRun, hAboveDone, hS₃sum, hS₃bound⟩
  have hDone123 : NeighborDone S S₃ := neighborDone_trans hDone12 hAboveDone
  have hS₃wit : S₃ (.work .witness) = mines.map WorkSym.bit :=
    (preserveTraversal_witness hDone123.1).trans hwit
  have hS₃cols : S₃ (.work .cols) = unary b.cols :=
    (preserveTraversal_cols hDone123.1).trans hcols
  have hS₃idx : S₃ (.work .index) = unary (r * b.cols + c) :=
    (preserveTraversal_index hDone123.1).trans hidx
  have hS₃col : S₃ (.work .colIndex) = unary c :=
    (preserveTraversal_colIndex hDone123.1).trans hcol
  have hS₃rem : S₃ (.work .colsRemaining) = unary (b.cols - c - 1) :=
    (preserveTraversal_colsRemaining hDone123.1).trans hrem
  have hS₃rowsRem : S₃ (.work .rowsRemaining) = unary (b.rows - r - 1) :=
    (preserveTraversal_rowsRemaining hDone123.1).trans hrowsRem
  have hBelowStep :
      ∃ S₄, Within (ifNonempty .rowsRemaining checkBelowNeighbors vSkip)
          S₃ S₄ (100000 * W) ∧
        NeighborDone S₃ S₄ ∧
        S₄ (.work .sum) = unary (s₃ + below) ∧
        TempBounded mines S₄ := by
    by_cases hrb : r + 1 < b.rows
    · have hremne : S₃ (.work .rowsRemaining) ≠ [] := by
        rw [hS₃rowsRem]
        simp [unary]
        omega
      have hmBelow : (r + 1) * b.cols + c < mines.length := by
        have h := rowMajor_lt (r + 1) c b.rows b.cols hrb hc
        omega
      have hmBelowLeft : c = 0 ∨ (r + 1) * b.cols + c - 1 < mines.length := by
        by_cases hc0 : c = 0
        · exact Or.inl hc0
        · right
          have h := rowMajor_lt (r + 1) (c - 1) b.rows b.cols hrb (by omega)
          have heq := index_sub_one_eq ((r + 1) * b.cols) c (by omega)
          rw [heq]
          omega
      have hmBelowRight :
          c + 1 < b.cols → (r + 1) * b.cols + c + 1 < mines.length := by
        intro hcr
        have h := rowMajor_lt (r + 1) (c + 1) b.rows b.cols hrb hcr
        have heq := index_add_one_eq ((r + 1) * b.cols) c
        rw [heq]
        omega
      have hrun := checkBelowNeighbors_summary b mines r c s₃ S₃ hrb hc
        hmBelow hmBelowLeft hmBelowRight hS₃wit hS₃cols hS₃idx hS₃col hS₃rem
        (by simpa [s₃] using hS₃sum) hAboveDone.2.1 hAboveDone.2.2 hS₃bound
      rcases hrun with ⟨S₄, hBelowRun, hBelowDone, hBelowSum, hBelowBound⟩
      have hBeSum' : S₄ (.work .sum) = unary (s₃ + below) := by
        simpa [below, belowContribution, hrb, s₃] using hBelowSum
      rcases hBelowRun with ⟨n, hrunExits, hn⟩
      have hrunCond : checkBelowNeighbors.Exits (setWork S₃ .condition []) n S₄ := by
        have hU : setWork S₃ .condition [] = S₃ :=
          setWork_same S₃ .condition [] (lookupClean_condition hAboveDone.2.1)
        simpa [hU] using hrunExits
      have hif := within_ifNonempty_true (src := .rowsRemaining)
        (r₁ := checkBelowNeighbors) (r₂ := vSkip)
        (S := S₃) (S' := S₄) (n := n) (B := 50000 * W)
        hremne (lookupClean_condition hAboveDone.2.1) hrunCond hn
      refine ⟨S₄, ?_, hBelowDone, hBeSum', hBelowBound⟩
      refine within_mono hif ?_
      omega
    · have hrem0 : S₃ (.work .rowsRemaining) = [] := by
        rw [hS₃rowsRem]
        have hsub : b.rows - r - 1 = 0 := by omega
        rw [hsub]
        rfl
      have hcond := lookupClean_condition hAboveDone.2.1
      have hskip := vSkip_exits (setWork S₃ .condition [])
      have hskip' : vSkip.Exits (setWork S₃ .condition []) 1 S₃ := by
        have hU : setWork S₃ .condition [] = S₃ :=
          setWork_same S₃ .condition [] hcond
        simpa [hU] using hskip
      have hif := within_ifNonempty_false (src := .rowsRemaining)
        (r₁ := checkBelowNeighbors) (r₂ := vSkip)
        (S := S₃) (S' := S₃) (n := 1) (B := 1)
        hrem0 hcond hskip' (by omega)
      refine ⟨S₃, ?_, ?_, ?_, hS₃bound⟩
      · refine within_mono hif ?_
        omega
      · exact neighborDone_refl S₃ hAboveDone.2.1 hAboveDone.2.2
      · simpa [below, belowContribution, hrb, s₃] using hS₃sum
  rcases hBelowStep with ⟨S₄, hBelowRun, hBelowDone, hS₄sum, hS₄bound⟩
  have hdone := neighborDone_trans hDone123 hBelowDone
  have hbounded : Within checkNeighbors S S₄ (500000 * W) := by
    have h12 := within_seq hleftRun' hrightRun'
    have h123 := within_seq h12 hAboveRun
    have h1234 := within_seq h123 hBelowRun
    have h1234' : Within checkNeighbors S S₄
        (10000 * W + 10000 * W + 100000 * W + 100000 * W) := by
      simpa [checkNeighbors] using h1234
    exact within_mono h1234' (by omega)
  refine ⟨S₄, hbounded, hdone, ?_, hS₄bound⟩
  rw [hS₄sum]
  congr 1
  dsimp only [s₃, s₂, s₁, leftBit, rightBit, same, sameRowContribution]
  omega

theorem checkClue_summary (b : Board) (mines : List Bool) (r c : ℕ)
    (k : Fin 9) (S : VStacks) (hr : r < b.rows) (hc : c < b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hrow : S (.work .rowIndex) = unary r)
    (hrowsRem : S (.work .rowsRemaining) = unary (b.rows - r - 1))
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum0 : S (.work .sum) = [])
    (hclue0 : S (.work .clue) = [])
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S) :
    ∃ Sfin, Within (checkClue k) S Sfin (2000000 * workScale b mines) ∧
      PreserveCell S Sfin ∧
      LookupClean Sfin ∧
      Sfin (.work .tempCount3) = [] ∧
      Sfin (.work .sum) = [] ∧
      Sfin (.work .clue) = [] ∧
      TempBounded mines Sfin ∧
      (Sfin (.work .failed) = [] ↔
        S (.work .failed) = [] ∧
          mines.getD (r * b.cols + c) false = false ∧
          b.adjacentMines mines r c = k.val) := by
  let W := workScale b mines
  let idx := r * b.cols + c
  have hW : 1 ≤ W := by unfold W workScale; omega
  have hmIdx : idx < mines.length := by
    have h := rowMajor_lt r c b.rows b.cols hr hc
    dsimp only [idx]
    omega
  have hsumSame : setWork S .sum [] = S := setWork_same S .sum [] hsum0
  have hdrain : (drainWork .sum).Exits S 1 S := by
    have h := drainWork_exits .sum S
    simpa [hsum0, hsumSame] using h
  have hfalseSum := checkFalseAtIndex_summary .index mines idx S hmIdx
    (by simp [lookupSlots]) hwit hidx hclean htmp3 hbound
  rcases hfalseSum with ⟨S_f, hfalseRun, hcellF, hcleanF, htmp3F, hsumF,
    hclueF, hboundF, hfailedF⟩
  have htmp3F0 : S_f (.work .tempCount3) = [] := htmp3F.trans htmp3
  have hcellFcopy : PreserveCell S S_f := hcellF
  have hsumF0 : S_f (.work .sum) = [] := by rw [hsumF, hsum0]
  have hclueF0 : S_f (.work .clue) = [] := by rw [hclueF, hclue0]
  rcases hcellF with ⟨htokF, hwitF0, hrowsF0, hcolsF0, hrrF, hcrF, hriF,
    hciF, hidxF, hclF⟩
  have hwitF := hwitF0.trans hwit
  have hcolsF := hcolsF0.trans hcols
  have hidxF' := hidxF.trans hidx
  have hcolF := hciF.trans hcol
  have hremF := hcrF.trans hrem
  have hrowF := hriF.trans hrow
  have hrowsRemF := hrrF.trans hrowsRem
  have hsumFUnary : S_f (.work .sum) = unary 0 := by
    rw [hsumF0]
    rfl
  have hNbr := checkNeighbors_summary b mines r c 0 S_f hr hc hlenMines
    hrowF hrowsRemF hwitF hcolsF hidxF' hcolF hremF hsumFUnary
    hcleanF htmp3F0 hboundF
  rcases hNbr with ⟨S_n, hnbrRun, hnbrDone, hnbrSum, hnbrBound⟩
  let nbr := verifierAdjacentMines b mines r c
  have hNbrSum : S_n (.work .sum) = unary nbr := by
    rw [hnbrSum]
    congr 1
    rw [Nat.zero_add, contributions_eq_verifierAdjacent]
  have hNbrAdj : nbr = b.adjacentMines mines r c := by
    exact verifierAdjacentMines_eq_adjacentMines b mines r c hr hc
  have hNbrLe : nbr ≤ 8 := verifierAdjacentMines_le_eight b mines r c
  have hcellN : PreserveCell S S_n :=
    preserveCell_trans hcellFcopy (preserveCell_of_preserveTraversal hnbrDone.1)
  have hS_n_failed : S_n (.work .failed) = S_f (.work .failed) :=
    preserveTraversal_failed hnbrDone.1
  have hclueN : S_n (.work .clue) = [] := by
    rw [preserveTraversal_clue hnbrDone.1, hclueF0]
  have hfalseLe : 6 * mines.length + 7 * idx + 6 ≤ 10000 * W := by
    unfold W workScale
    dsimp only [idx] at hmIdx ⊢
    omega
  have hfalseRun' : Within (checkFalseAtIndex .index) S S_f (10000 * W) :=
    within_mono hfalseRun hfalseLe
  have hpushRaw := pushCount_exits .clue k.val S_n
  let S_p := setWork S_n .clue (unary k.val)
  have hpushRun : (pushCount .clue k.val).Exits S_n 1 S_p := by
    simpa [S_p, hclueN] using hpushRaw
  have hpref1 := within_seq (within_of_exits hdrain le_rfl) hfalseRun'
  have hpref2 := within_seq hpref1 hnbrRun
  have hpref3 := within_seq hpref2 (within_of_exits hpushRun le_rfl)
  have hPrefix : Within
      (seq (seq (seq (drainWork .sum) (checkFalseAtIndex .index)) checkNeighbors)
        (pushCount .clue k.val))
      S S_p (1000000 * W) :=
    within_mono hpref3 (by omega)
  have hSpSum : S_p (.work .sum) = unary nbr := by
    change setWork S_n .clue (unary k.val) (.work .sum) = unary nbr
    rw [setWork_of_ne (by decide : Slot.clue ≠ Slot.sum), hNbrSum]
  have hSpClue : S_p (.work .clue) = unary k.val := by
    simp [S_p, setWork]
  have hSpFailed : S_p (.work .failed) = S_n (.work .failed) := by
    change setWork S_n .clue (unary k.val) (.work .failed) = S_n (.work .failed)
    rw [setWork_of_ne (by decide : Slot.clue ≠ Slot.failed)]
  have hSpFailF : S_p (.work .failed) = S_f (.work .failed) :=
    hSpFailed.trans hS_n_failed
  have hSpClean : LookupClean S_p := by
    rcases hnbrDone.2.1 with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S_p, setWork, hbt, htc, hsc, hco]
  have hfailedF' :
      S_f (.work .failed) = [] ↔
        S (.work .failed) = [] ∧ mines.getD idx false = false := by
    have hbit : mines[idx] = mines.getD idx false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmIdx]
    rw [← hbit]
    exact hfailedF
  have hcondP := lookupClean_condition hSpClean
  have hPrefixTail : ∀ {Sfin : VStacks},
      Within (seq (compareCounts .sum .clue) (drainWork .clue)) S_p Sfin (1000000 * W) →
      Within (checkClue k) S Sfin (2000000 * W) := by
    intro Sfin htail
    have hAll := within_seq hPrefix htail
    exact within_mono hAll (by omega)
  by_cases hEq : nbr = k.val
  · have hcmp := compareCounts_exits_equal .sum .clue nbr S_p hSpSum
      (by rw [hSpClue, hEq]) hcondP
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let Sc := setWork (setWork (setWork S_p .sum []) .clue []) .failed (S_p (.work .failed))
    have hcmpRun : (compareCounts .sum .clue).Exits S_p (5 * nbr + 4) Sc := hcmp
    have hScClue : Sc (.work .clue) = [] := by simp [Sc, setWork]
    have hdrainRun : (drainWork .clue).Exits Sc 1 Sc := by
      have h := drainWork_exits .clue Sc
      simpa [hScClue, setWork_same Sc .clue [] hScClue] using h
    have htailExits := seq_exits _ _ hcmpRun hdrainRun
    have htail : Within (seq (compareCounts .sum .clue) (drainWork .clue))
        S_p Sc (1000000 * W) := by
      refine within_of_exits htailExits ?_
      unfold W workScale
      omega
    let Sfin := Sc
    have hfin : Sfin =
        setWork (setWork (setWork S_n .failed (S_f (.work .failed))) .sum []) .clue [] := by
      calc
        Sfin =
            setWork
              (setWork
                (setWork (setWork S_n .clue (unary k.val)) .sum [])
                .clue [])
              .failed (S_f (.work .failed)) := by
          simp [Sfin, Sc, S_p, setWork, hSpFailF, hS_n_failed]
        _ = setWork (setWork (setWork S_n .failed (S_f (.work .failed))) .sum []) .clue [] :=
          finishStacks_eq S_n (unary k.val) (S_f (.work .failed))
    have hEqAdj : b.adjacentMines mines r c = k.val := by
      rw [← hNbrAdj]
      exact hEq
    have hnew :
        S_f (.work .failed) = [] ↔
          S (.work .failed) = [] ∧
            mines.getD idx false = false ∧ b.adjacentMines mines r c = k.val := by
      constructor
      · intro h
        rcases (hfailedF'.1 h) with ⟨hf, hb⟩
        exact ⟨hf, hb, hEqAdj⟩
      · intro h
        exact hfailedF'.2 ⟨h.1, h.2.1⟩
    have hfinProp := clueFinished b mines r c k S S_n Sfin (S_f (.work .failed))
      hcellN hclueN hnbrDone.2.1 hnbrDone.2.2 hnbrBound hfin (by simpa [idx] using hnew)
    exact ⟨Sfin, hPrefixTail htail, by simpa [idx] using hfinProp⟩
  · by_cases hLeft : k.val < nbr
    · have hlen : k.val ≤ nbr := Nat.le_of_lt hLeft
      have hcmp := compareCounts_exits_left_longer .sum .clue nbr k.val S_p
        hSpSum hSpClue hcondP hlen
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let Sc := setWork
        (setWork (setWork S_p .sum []) .clue [])
        .failed (unary (nbr - k.val) ++ S_p (.work .failed))
      have hcmpRun : (compareCounts .sum .clue).Exits S_p (5 * nbr + 4) Sc := hcmp
      have hScClue : Sc (.work .clue) = [] := by simp [Sc, setWork]
      have hdrainRun : (drainWork .clue).Exits Sc 1 Sc := by
        have h := drainWork_exits .clue Sc
        simpa [hScClue, setWork_same Sc .clue [] hScClue] using h
      have htailExits := seq_exits _ _ hcmpRun hdrainRun
      have htail : Within (seq (compareCounts .sum .clue) (drainWork .clue))
          S_p Sc (1000000 * W) := by
        refine within_of_exits htailExits ?_
        unfold W workScale
        omega
      let Sfin := Sc
      let newFailed := unary (nbr - k.val) ++ S_f (.work .failed)
      have hfin : Sfin =
          setWork (setWork (setWork S_n .failed newFailed) .sum []) .clue [] := by
        calc
          Sfin =
              setWork
                (setWork
                  (setWork (setWork S_n .clue (unary k.val)) .sum [])
                  .clue [])
                .failed newFailed := by
            simp [Sfin, Sc, S_p, newFailed, setWork, hSpFailF, hS_n_failed]
          _ = setWork (setWork (setWork S_n .failed newFailed) .sum []) .clue [] :=
            finishStacks_eq S_n (unary k.val) newFailed
      have hnonempty : newFailed ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp [newFailed, unary] at hlen
        omega
      have hAdjNe : b.adjacentMines mines r c ≠ k.val := by
        rw [← hNbrAdj]
        omega
      have hnew : newFailed = [] ↔
          S (.work .failed) = [] ∧
            mines.getD idx false = false ∧ b.adjacentMines mines r c = k.val := by
        constructor
        · intro h
          exact (hnonempty h).elim
        · intro h
          exact (hAdjNe h.2.2).elim
      have hfinProp := clueFinished b mines r c k S S_n Sfin newFailed
        hcellN hclueN hnbrDone.2.1 hnbrDone.2.2 hnbrBound hfin (by simpa [idx] using hnew)
      exact ⟨Sfin, hPrefixTail htail, by simpa [idx] using hfinProp⟩
    · have hRight : nbr < k.val := by omega
      have hcmp := compareCounts_exits_right_longer .sum .clue nbr k.val S_p
        hSpSum hSpClue hcondP hRight
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases hcmp with ⟨Sc, hcmpRun, hScEq⟩
      have hScClue : Sc (.work .clue) = unary (k.val - nbr) := by
        rw [hScEq]
        simp [setWork3, setWork, unary, List.drop_replicate]
      let Sfin := setWork Sc .clue []
      have hdrainRun : (drainWork .clue).Exits Sc (2 * (k.val - nbr) + 1) Sfin := by
        have h := drainWork_exits .clue Sc
        rw [hScClue] at h
        simpa [Sfin, unary] using h
      have htailExits := seq_exits _ _ hcmpRun hdrainRun
      have htail : Within (seq (compareCounts .sum .clue) (drainWork .clue))
          S_p Sfin (1000000 * W) := by
        refine within_of_exits htailExits ?_
        unfold W workScale
        omega
      let newFailed := .one :: S_f (.work .failed)
      have hfin :
          Sfin = setWork (setWork (setWork S_n .failed newFailed) .sum []) .clue [] := by
        calc
          Sfin =
              setWork
                (setWork3 (setWork S_n .clue (unary k.val)) .sum []
                  .clue ((unary k.val).drop nbr)
                  .failed newFailed)
                .clue [] := by
            unfold Sfin
            rw [hScEq]
            simp [S_p, newFailed, hSpFailF]
          _ = setWork (setWork (setWork S_n .failed newFailed) .sum []) .clue [] := by
            simpa [setWork3] using
              (finishStacks_right_eq S_n (unary k.val) ((unary k.val).drop nbr) newFailed)
      have hAdjNe : b.adjacentMines mines r c ≠ k.val := by
        rw [← hNbrAdj]
        omega
      have hnew : newFailed = [] ↔
          S (.work .failed) = [] ∧
            mines.getD idx false = false ∧ b.adjacentMines mines r c = k.val := by
        constructor
        · intro h
          simp [newFailed] at h
        · intro h
          exact (hAdjNe h.2.2).elim
      have hfinProp := clueFinished b mines r c k S S_n Sfin newFailed
        hcellN hclueN hnbrDone.2.1 hnbrDone.2.2 hnbrBound hfin (by simpa [idx] using hnew)
      exact ⟨Sfin, hPrefixTail htail, by simpa [idx] using hfinProp⟩

theorem checkCell_summary (b : Board) (mines : List Bool) (r c : ℕ)
    (cell : Cell) (rest : List WorkSym) (S : VStacks)
    (hr : r < b.rows) (hc : c < b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hrow : S (.work .rowIndex) = unary r)
    (hrowsRem : S (.work .rowsRemaining) = unary (b.rows - r - 1))
    (hwit : S (.work .witness) = mines.map WorkSym.bit)
    (hcols : S (.work .cols) = unary b.cols)
    (hidx : S (.work .index) = unary (r * b.cols + c))
    (hcol : S (.work .colIndex) = unary c)
    (hrem : S (.work .colsRemaining) = unary (b.cols - c - 1))
    (hsum0 : S (.work .sum) = [])
    (hclue0 : S (.work .clue) = [])
    (hclean : LookupClean S) (htmp3 : S (.work .tempCount3) = [])
    (hbound : TempBounded mines S)
    (htokens : S (.work .tokens) = .tok (cellToken cell) :: rest)
    (hcellLen : r * b.cols + c < b.cells.length)
    (hcell : b.cells[r * b.cols + c] = cell) :
    ∃ S', Within checkCell S S' (4000000 * workScale b mines) ∧
      CellRestFrame S S' rest ∧
      LookupClean S' ∧
      S' (.work .tempCount3) = [] ∧
      S' (.work .sum) = [] ∧
      TempBounded mines S' ∧
      (S' (.work .failed) = [] ↔
        S (.work .failed) = [] ∧
          MinesweeperSemantic.cellChecksOut b mines (r * b.cols + c) = true) := by
  let W := workScale b mines
  have hW : 1 ≤ W := by unfold W workScale; omega
  cases cell with
  | covered =>
      let S_c := setWork S .tokens rest
      have hhandler : vSkip.Exits (setWork S .tokens rest) 1 S_c := by
        simpa [S_c] using vSkip_exits (setWork S .tokens rest)
      have hdisp := dispatch_exits (Γ := Alphabet) (.work .tokens)
        (fun
          | .tok .covered => vSkip
          | .tok (.clue k) => checkClue k
          | _ => pushFailure)
        S (.tok .covered) rest (by simpa [cellToken] using htokens) hhandler
      have hrun : checkCell.Exits S 2 S_c := by
        simpa [checkCell, S_c, setWork] using hdisp
      have hframe : CellRestFrame S S_c rest := by
        simp [CellRestFrame, S_c, setWork]
      have hcleanC : LookupClean S_c := by
        rcases hclean with ⟨hbt, htc, hsc, hco⟩
        simp [LookupClean, S_c, setWork, hbt, htc, hsc, hco]
      have htmp3C : S_c (.work .tempCount3) = [] := by
        simpa [S_c, setWork] using htmp3
      have hsumC : S_c (.work .sum) = [] := by
        simpa [S_c, setWork] using hsum0
      have hboundC : TempBounded mines S_c :=
        tempBounded_setWork_other hbound .tokens rest (by simp [TempIndexSlot])
      have hchecks :
          MinesweeperSemantic.cellChecksOut b mines (r * b.cols + c) = true := by
        simp [MinesweeperSemantic.cellChecksOut,
          List.getElem?_eq_getElem hcellLen, hcell]
      have hfailed : S_c (.work .failed) = [] ↔
          S (.work .failed) = [] ∧
            MinesweeperSemantic.cellChecksOut b mines (r * b.cols + c) = true := by
        simp [S_c, setWork, hchecks]
      refine ⟨S_c, ?_, hframe, hcleanC, htmp3C, hsumC, hboundC, hfailed⟩
      refine within_of_exits hrun ?_
      omega
  | clue k =>
      let S₀ := setWork S .tokens rest
      have hS₀row : S₀ (.work .rowIndex) = unary r := by
        change setWork S .tokens rest (.work .rowIndex) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.rowIndex), hrow]
      have hS₀rowsRem : S₀ (.work .rowsRemaining) = unary (b.rows - r - 1) := by
        change setWork S .tokens rest (.work .rowsRemaining) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.rowsRemaining), hrowsRem]
      have hS₀wit : S₀ (.work .witness) = mines.map WorkSym.bit := by
        change setWork S .tokens rest (.work .witness) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.witness), hwit]
      have hS₀cols : S₀ (.work .cols) = unary b.cols := by
        change setWork S .tokens rest (.work .cols) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.cols), hcols]
      have hS₀idx : S₀ (.work .index) = unary (r * b.cols + c) := by
        change setWork S .tokens rest (.work .index) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.index), hidx]
      have hS₀col : S₀ (.work .colIndex) = unary c := by
        change setWork S .tokens rest (.work .colIndex) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.colIndex), hcol]
      have hS₀rem : S₀ (.work .colsRemaining) = unary (b.cols - c - 1) := by
        change setWork S .tokens rest (.work .colsRemaining) = _
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.colsRemaining), hrem]
      have hS₀sum : S₀ (.work .sum) = [] := by
        change setWork S .tokens rest (.work .sum) = []
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.sum), hsum0]
      have hS₀clue : S₀ (.work .clue) = [] := by
        change setWork S .tokens rest (.work .clue) = []
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.clue), hclue0]
      have hS₀clean : LookupClean S₀ := by
        rcases hclean with ⟨hbt, htc, hsc, hco⟩
        simp [LookupClean, S₀, setWork, hbt, htc, hsc, hco]
      have hS₀tmp3 : S₀ (.work .tempCount3) = [] := by
        simpa [S₀, setWork] using htmp3
      have hS₀bound : TempBounded mines S₀ :=
        tempBounded_setWork_other hbound .tokens rest (by simp [TempIndexSlot])
      have hclueSum := checkClue_summary b mines r c k S₀ hr hc hlenMines
        hS₀row hS₀rowsRem hS₀wit hS₀cols hS₀idx hS₀col hS₀rem hS₀sum hS₀clue
        hS₀clean hS₀tmp3 hS₀bound
      rcases hclueSum with ⟨S', hclueWithin, hcellS', hcleanS', htmp3S', hsumS',
        _, hboundS', hfailedS'⟩
      rcases hclueWithin with ⟨n, hclueRun, hn⟩
      have hhandler : (checkClue k).Exits (setWork S .tokens rest) n S' := by
        simpa [S₀] using hclueRun
      have hdisp := dispatch_exits (Γ := Alphabet) (.work .tokens)
        (fun
          | .tok .covered => vSkip
          | .tok (.clue j) => checkClue j
          | _ => pushFailure)
        S (.tok (.clue k)) rest (by simpa [cellToken] using htokens) hhandler
      have hrun : checkCell.Exits S (n + 1) S' := by
        simpa [checkCell, S₀, Nat.add_comm] using hdisp
      have hS₀failed : S₀ (.work .failed) = S (.work .failed) := by
        change setWork S .tokens rest (.work .failed) = S (.work .failed)
        rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.failed)]
      have hsem := MinesweeperSemantic.cellChecksOut_eq_true_iff b mines (r * b.cols + c)
        hcellLen
      have hdiv := rowMajor_div_cols r c b.cols hc
      have hmod := rowMajor_mod_cols r c b.cols hc
      have hchecksIff :
          MinesweeperSemantic.cellChecksOut b mines (r * b.cols + c) = true ↔
            mines.getD (r * b.cols + c) false = false ∧
              b.adjacentMines mines r c = k.val := by
        rw [hsem]
        simp [hcell, hdiv, hmod, Board.hasMine]
      have hfailed :
          S' (.work .failed) = [] ↔
            S (.work .failed) = [] ∧
              MinesweeperSemantic.cellChecksOut b mines (r * b.cols + c) = true := by
        rw [hfailedS', hS₀failed]
        constructor
        · intro h
          refine ⟨h.1, ?_⟩
          exact hchecksIff.2 ⟨h.2.1, h.2.2⟩
        · intro h
          rcases h with ⟨hf, hchk⟩
          rcases hchecksIff.1 hchk with ⟨hb, ha⟩
          exact ⟨hf, hb, ha⟩
      have hframe : CellRestFrame S S' rest := by
        rcases hcellS' with ⟨ht, hw, hr', hc', hrr, hcr, hri, hci, hi, hcl, hout⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [S₀, setWork] using ht
        · rw [hw]; change setWork S .tokens rest (.work .witness) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.witness)]
        · rw [hr']; change setWork S .tokens rest (.work .rows) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.rows)]
        · rw [hc']; change setWork S .tokens rest (.work .cols) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.cols)]
        · rw [hrr]; change setWork S .tokens rest (.work .rowsRemaining) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.rowsRemaining)]
        · rw [hcr]; change setWork S .tokens rest (.work .colsRemaining) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.colsRemaining)]
        · rw [hri]; change setWork S .tokens rest (.work .rowIndex) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.rowIndex)]
        · rw [hci]; change setWork S .tokens rest (.work .colIndex) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.colIndex)]
        · rw [hi]; change setWork S .tokens rest (.work .index) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.index)]
        · rw [hcl]; change setWork S .tokens rest (.work .clue) = _
          rw [setWork_of_ne (by decide : Slot.tokens ≠ Slot.clue), hclue0]
        · rw [hout]
          change setWork S .tokens rest .output = S .output
          exact setWork_output S .tokens rest
      refine ⟨S', ?_, hframe, hcleanS', htmp3S', hsumS', hboundS', hfailed⟩
      refine within_of_exits hrun ?_
      omega

/-- Semantic validity of the first `k` row-major cells. -/
def PrefixValid (b : Board) (mines : List Bool) (k : ℕ) : Prop :=
  ∀ idx < k, MinesweeperSemantic.cellChecksOut b mines idx = true

theorem prefixValid_zero (b : Board) (mines : List Bool) :
    PrefixValid b mines 0 := by
  intro idx idxLt
  omega

theorem prefixValid_succ_iff (b : Board) (mines : List Bool) (k : ℕ) :
    PrefixValid b mines (k + 1) ↔
      PrefixValid b mines k ∧
        MinesweeperSemantic.cellChecksOut b mines k = true := by
  constructor
  · intro h
    refine ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · intro h j hj
    by_cases hjk : j < k
    · exact h.1 j hjk
    · have hjeq : j = k := by omega
      subst hjeq
      exact h.2

/-- Row-major traversal invariant at the start of processing cell `(r, c)`,
before `colsRemaining` is popped. -/
structure CellInv (b : Board) (mines : List Bool) (r c : ℕ) (S : VStacks) : Prop where
  tokens : S (.work .tokens) =
    ((b.cells.drop (r * b.cols + c)).map cellToken).map WorkSym.tok
  witness : S (.work .witness) = mines.map WorkSym.bit
  rows : S (.work .rows) = unary b.rows
  cols : S (.work .cols) = unary b.cols
  rowsRemaining : S (.work .rowsRemaining) = unary (b.rows - r - 1)
  rowIndex : S (.work .rowIndex) = unary r
  colIndex : S (.work .colIndex) = unary c
  colsRemaining : S (.work .colsRemaining) = unary (b.cols - c)
  index : S (.work .index) = unary (r * b.cols + c)
  clean : LookupClean S
  tmp3 : S (.work .tempCount3) = []
  sum : S (.work .sum) = []
  clue : S (.work .clue) = []
  output : S .output = []
  bound : TempBounded mines S
  failed : S (.work .failed) = [] ↔ PrefixValid b mines (r * b.cols + c)

/-- Traversal invariant at the start of an outer-loop row. -/
structure RowInv (b : Board) (mines : List Bool) (r : ℕ) (S : VStacks) : Prop where
  tokens : S (.work .tokens) =
    ((b.cells.drop (r * b.cols)).map cellToken).map WorkSym.tok
  witness : S (.work .witness) = mines.map WorkSym.bit
  rows : S (.work .rows) = unary b.rows
  cols : S (.work .cols) = unary b.cols
  rowsRemaining : S (.work .rowsRemaining) = unary (b.rows - r)
  rowIndex : S (.work .rowIndex) = unary r
  colIndexLen : (S (.work .colIndex)).length ≤ b.cols
  colsRemaining : S (.work .colsRemaining) = []
  index : S (.work .index) = unary (r * b.cols)
  clean : LookupClean S
  tmp3 : S (.work .tempCount3) = []
  sum : S (.work .sum) = []
  clue : S (.work .clue) = []
  output : S .output = []
  bound : TempBounded mines S
  failed : S (.work .failed) = [] ↔ PrefixValid b mines (r * b.cols)

/-- State immediately before `traverseBoard`, after shape and count checks. -/
structure FreshInv (b : Board) (mines : List Bool) (S : VStacks) : Prop where
  tokens : S (.work .tokens) = ((b.cells.map cellToken).map WorkSym.tok)
  witness : S (.work .witness) = mines.map WorkSym.bit
  rows : S (.work .rows) = unary b.rows
  cols : S (.work .cols) = unary b.cols
  rowsRemaining : S (.work .rowsRemaining) = []
  rowIndex : S (.work .rowIndex) = []
  colIndex : S (.work .colIndex) = []
  colsRemaining : S (.work .colsRemaining) = []
  index : S (.work .index) = []
  clean : LookupClean S
  tmp3 : S (.work .tempCount3) = []
  sum : S (.work .sum) = []
  clue : S (.work .clue) = []
  output : S .output = []
  bound : TempBounded mines S
  failed : S (.work .failed) = []

theorem cellStepBody_summary (b : Board) (mines : List Bool) (r c : ℕ)
    (S : VStacks) (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hr : r < b.rows) (hc : c < b.cols)
    (hinv : CellInv b mines r c S) :
    ∃ S', Within cellStepBody S S' (5000000 * workScale b mines) ∧
      CellInv b mines r (c + 1) S' := by
  let W := workScale b mines
  let k := r * b.cols + c
  have hW : 1 ≤ W := by unfold W workScale; omega
  have hkProd := rowMajor_lt r c b.rows b.cols hr hc
  have hkCells : k < b.cells.length := by dsimp only [k]; omega
  let cell := b.cells[k]
  let rest := ((b.cells.drop (k + 1)).map cellToken).map WorkSym.tok
  have hkc : 0 < b.cols - c := by omega
  have hpopTail : (S (.work .colsRemaining)).tail = unary (b.cols - c - 1) := by
    rw [hinv.colsRemaining]
    exact unary_tail (b.cols - c) hkc
  let S_p := setWork S .colsRemaining (unary (b.cols - c - 1))
  have hpopRun : (popWork .colsRemaining).Exits S 1 S_p := by
    have h := popWork_exits .colsRemaining S
    rw [hpopTail] at h
    simpa [S_p] using h
  have hSptok : S_p (.work .tokens) =
      ((b.cells.drop k).map cellToken).map WorkSym.tok := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.tokens), hinv.tokens]
  have hdrop := List.drop_eq_getElem_cons hkCells
  have htokHead : S_p (.work .tokens) = .tok (cellToken cell) :: rest := by
    rw [hSptok, hdrop, List.map_cons, List.map_cons]
  have hSpwit : S_p (.work .witness) = mines.map WorkSym.bit := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .witness) = _
    rw [setWork_of_ne (by decide), hinv.witness]
  have hSpcols : S_p (.work .cols) = unary b.cols := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .cols) = _
    rw [setWork_of_ne (by decide), hinv.cols]
  have hSprowsRem : S_p (.work .rowsRemaining) = unary (b.rows - r - 1) := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide), hinv.rowsRemaining]
  have hSprow : S_p (.work .rowIndex) = unary r := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .rowIndex) = _
    rw [setWork_of_ne (by decide), hinv.rowIndex]
  have hSpcol : S_p (.work .colIndex) = unary c := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .colIndex) = _
    rw [setWork_of_ne (by decide), hinv.colIndex]
  have hSprem : S_p (.work .colsRemaining) = unary (b.cols - c - 1) := by
    simp [S_p, setWork]
  have hSpidx : S_p (.work .index) = unary (r * b.cols + c) := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .index) = _
    rw [setWork_of_ne (by decide), hinv.index]
  have hSpsum : S_p (.work .sum) = [] := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .sum) = []
    rw [setWork_of_ne (by decide), hinv.sum]
  have hSpclue : S_p (.work .clue) = [] := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .clue) = []
    rw [setWork_of_ne (by decide), hinv.clue]
  have hSptmp3 : S_p (.work .tempCount3) = [] := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .tempCount3) = []
    rw [setWork_of_ne (by decide), hinv.tmp3]
  have hSpclean : LookupClean S_p := by
    rcases hinv.clean with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S_p, setWork, hbt, htc, hsc, hco]
  have hSpbound : TempBounded mines S_p :=
    tempBounded_setWork_other hinv.bound .colsRemaining (unary (b.cols - c - 1))
      (by simp [TempIndexSlot])
  have hSpfailed : S_p (.work .failed) = S (.work .failed) := by
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .failed) =
      S (.work .failed)
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.failed)]
  have hcellSum := checkCell_summary b mines r c cell rest S_p hr hc hlenMines
    hSprow hSprowsRem hSpwit hSpcols hSpidx hSpcol hSprem hSpsum hSpclue
    hSpclean hSptmp3 hSpbound htokHead hkCells (by rfl)
  rcases hcellSum with ⟨S_c, hcellWithin, hframe, hcleanC, htmp3C, hsumC,
    hboundC, hfailedC⟩
  rcases hcellWithin with ⟨nC, hcellRun, hnC⟩
  have htokne : S_p (.work .tokens) ≠ [] := by rw [htokHead]; simp
  have hrunCond : checkCell.Exits (setWork S_p .condition []) nC S_c := by
    have hU : setWork S_p .condition [] = S_p :=
      setWork_same S_p .condition [] (lookupClean_condition hSpclean)
    simpa [hU] using hcellRun
  have hifRun := ifNonempty_exits_true .tokens checkCell pushFailure S_p htokne
    (lookupClean_condition hSpclean) hrunCond
  rcases hframe with ⟨hTokensC, hWitC, hRowsC, hColsC, hRowsRemC, hColsRemC,
    hRowIdxC, hColIdxC, hIdxC, hClueC, hOutputC⟩
  have hSccol : S_c (.work .colIndex) = unary c := hColIdxC.trans hSpcol
  have hScidx : S_c (.work .index) = unary k := hIdxC.trans hSpidx
  let S_q := setWork S_c .colIndex (unary (c + 1))
  have hcolVal : unary 1 ++ S_c (.work .colIndex) = unary (c + 1) := by
    rw [hSccol, ← unary_append 1 c, Nat.add_comm 1 c]
  have hcolPush : (pushCount .colIndex 1).Exits S_c 1 S_q := by
    have h := pushCount_exits .colIndex 1 S_c
    rw [hcolVal] at h
    simpa [S_q] using h
  have hSqidx : S_q (.work .index) = unary k := by
    change setWork S_c .colIndex (unary (c + 1)) (.work .index) = unary k
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.index), hScidx]
  let S_r := setWork S_q .index (unary (k + 1))
  have hidxVal : unary 1 ++ S_q (.work .index) = unary (k + 1) := by
    rw [hSqidx, ← unary_append 1 k, Nat.add_comm 1 k]
  have hidxPush : (pushCount .index 1).Exits S_q 1 S_r := by
    have h := pushCount_exits .index 1 S_q
    rw [hidxVal] at h
    simpa [S_r] using h
  have hcomp := within_seq
    (within_seq
      (within_seq (within_of_exits hpopRun le_rfl)
        (within_ifNonempty_true (src := .tokens) (r₁ := checkCell)
          (r₂ := pushFailure) (S := S_p) (S' := S_c) (n := nC)
          (B := 4000000 * W) htokne (lookupClean_condition hSpclean) hrunCond hnC))
      (within_of_exits hcolPush le_rfl))
    (within_of_exits hidxPush le_rfl)
  have hWithin : Within cellStepBody S S_r (5000000 * W) := by
    have hcomp' : Within cellStepBody S S_r
        (1 + (4000000 * W + 2) + 1 + 1) := by
      simpa [cellStepBody] using hcomp
    exact within_mono hcomp' (by omega)
  have hkNext : r * b.cols + (c + 1) = k + 1 := by dsimp only [k]; omega
  have hSrtok : S_r (.work .tokens) = rest := by
    change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .tokens) = rest
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.tokens),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.tokens), hTokensC]
  have hSrclean : LookupClean S_r := by
    rcases hcleanC with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S_r, S_q, setWork, hbt, htc, hsc, hco]
  have hSrtmp3 : S_r (.work .tempCount3) = [] := by
    change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.tempCount3),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.tempCount3), htmp3C]
  have hSrsum : S_r (.work .sum) = [] := by
    change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.sum),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.sum), hsumC]
  have hSrclue : S_r (.work .clue) = [] := by
    change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.clue),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.clue), hClueC, hSpclue]
  have hSrout : S_r .output = [] := by
    change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      .output = []
    rw [setWork_output, setWork_output, hOutputC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) .output = []
    rw [setWork_output]
    exact hinv.output
  have hSrbound : TempBounded mines S_r := by
    exact tempBounded_setWork_other
      (tempBounded_setWork_other hboundC .colIndex (unary (c + 1))
        (by simp [TempIndexSlot]))
      Slot.index (unary (k + 1)) (by simp [TempIndexSlot])
  have hSrfailed : S_r (.work .failed) = [] ↔ PrefixValid b mines (k + 1) := by
    have hfailedEq : S_r (.work .failed) = S_c (.work .failed) := by
      change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
        (.work .failed) = S_c (.work .failed)
      rw [setWork_of_ne (by decide : Slot.index ≠ Slot.failed),
        setWork_of_ne (by decide : Slot.colIndex ≠ Slot.failed)]
    rw [hfailedEq, hfailedC, hSpfailed]
    rw [hinv.failed, prefixValid_succ_iff]
  refine ⟨S_r, hWithin, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSrclean, hSrtmp3, hSrsum,
    hSrclue, hSrout, hSrbound, ?_⟩
  · rw [hSrtok, hkNext]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .witness) = mines.map WorkSym.bit
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.witness),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.witness), hWitC, hSpwit]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .rows) = unary b.rows
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.rows),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rows), hRowsC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .rows) = _
    rw [setWork_of_ne (by decide), hinv.rows]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .cols) = unary b.cols
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.cols),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.cols), hColsC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .cols) = _
    rw [setWork_of_ne (by decide), hinv.cols]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .rowsRemaining) = unary (b.rows - r - 1)
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.rowsRemaining),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rowsRemaining), hRowsRemC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide), hinv.rowsRemaining]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .rowIndex) = unary r
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.rowIndex),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rowIndex), hRowIdxC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .rowIndex) = _
    rw [setWork_of_ne (by decide), hinv.rowIndex]
  · simp [S_r, S_q, setWork]
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .colsRemaining) = unary (b.cols - (c + 1))
    rw [setWork_of_ne (by decide : Slot.index ≠ Slot.colsRemaining),
      setWork_of_ne (by decide : Slot.colIndex ≠ Slot.colsRemaining), hColsRemC]
    change setWork S .colsRemaining (unary (b.cols - c - 1)) (.work .colsRemaining) = _
    rw [setWork_self]
    congr 1
  · change setWork (setWork S_c .colIndex (unary (c + 1))) .index (unary (k + 1))
      (.work .index) = unary (r * b.cols + (c + 1))
    rw [setWork_self, hkNext]
  · simpa [hkNext] using hSrfailed

noncomputable def cellRun (b : Board) (mines : List Bool) (r : ℕ)
    (S : VStacks) (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hr : r < b.rows) (hinv0 : CellInv b mines r 0 S) :
    (n : ℕ) → { S' : VStacks // n ≤ b.cols → CellInv b mines r n S' }
  | 0 => ⟨S, fun _ => hinv0⟩
  | n + 1 =>
      let prev := cellRun b mines r S hshape hlenMines hr hinv0 n
      if h : n < b.cols then
        let hstep := cellStepBody_summary b mines r n prev.1 hshape hlenMines hr h
          (prev.2 (by omega))
        ⟨Classical.choose hstep, fun _ => (Classical.choose_spec hstep).2⟩
      else
        ⟨prev.1, fun hle => by omega⟩

theorem cellLoop_summary (b : Board) (mines : List Bool) (r : ℕ)
    (S : VStacks) (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hr : r < b.rows) (hinv0 : CellInv b mines r 0 S) :
    ∃ S', Within cellLoop S S'
        (b.cols * (5000000 * workScale b mines) + b.cols + 1) ∧
      CellInv b mines r b.cols S' := by
  let W := workScale b mines
  let B := 5000000 * W
  let Sseq : ℕ → VStacks := fun i =>
    (cellRun b mines r S hshape hlenMines hr hinv0 i).1
  have hbody : ∀ i < b.cols, Within cellStepBody (Sseq i) (Sseq (i + 1)) B := by
    intro i hi
    let prev := cellRun b mines r S hshape hlenMines hr hinv0 i
    have hstep := cellStepBody_summary b mines r i prev.1 hshape hlenMines hr hi
      (prev.2 (by omega))
    have hSpec := Classical.choose_spec hstep
    have hnext : Sseq (i + 1) = Classical.choose hstep := by
      simp [Sseq, cellRun, hi, prev, hstep]
    rw [hnext]
    exact hSpec.1
  have htrue : ∀ i < b.cols, someWork ((Sseq i) (.work .colsRemaining)).head? = true := by
    intro i hi
    have hinv : CellInv b mines r i (Sseq i) :=
      (cellRun b mines r S hshape hlenMines hr hinv0 i).2 (by omega)
    rw [hinv.colsRemaining]
    have hpos : 0 < b.cols - i := by omega
    exact someWork_unary_head hpos
  have hfalse : someWork ((Sseq b.cols) (.work .colsRemaining)).head? = false := by
    have hinv : CellInv b mines r b.cols (Sseq b.cols) :=
      (cellRun b mines r S hshape hlenMines hr hinv0 b.cols).2 le_rfl
    rw [hinv.colsRemaining]
    have hsub : b.cols - b.cols = 0 := by omega
    rw [hsub]
    exact someWork_unary_zero
  have hloop := within_loopWhile (k := .work .colsRemaining) someWork cellStepBody
    b.cols B Sseq hbody htrue hfalse
  refine ⟨Sseq b.cols, ?_,
    (cellRun b mines r S hshape hlenMines hr hinv0 b.cols).2 le_rfl⟩
  simpa [cellLoop, B, Sseq, cellRun] using hloop

theorem row_end_index (r cols : ℕ) : r * cols + cols = (r + 1) * cols := by
  rw [Nat.add_mul]
  simp

theorem rowBody_summary (b : Board) (mines : List Bool) (r : ℕ)
    (S : VStacks) (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hr : r < b.rows) (hinv : RowInv b mines r S) :
    ∃ S', Within rowBody S S'
        (b.cols * (5000000 * workScale b mines) +
          2 * (5000000 * workScale b mines) +
          100 * workScale b mines) ∧
      RowInv b mines (r + 1) S' := by
  let W := workScale b mines
  have hW : 1 ≤ W := by unfold W workScale; omega
  let rowBudget := b.cols * (5000000 * W) + 2 * (5000000 * W) + 100 * W
  have hrowsPos : 0 < b.rows - r := by omega
  have hpopTail : (S (.work .rowsRemaining)).tail = unary (b.rows - r - 1) := by
    rw [hinv.rowsRemaining]
    exact unary_tail (b.rows - r) hrowsPos
  let S₁ := setWork S .rowsRemaining (unary (b.rows - r - 1))
  have hpopRun : (popWork .rowsRemaining).Exits S 1 S₁ := by
    have h := popWork_exits .rowsRemaining S
    rw [hpopTail] at h
    simpa [S₁] using h
  have hS₁colIndex : S₁ (.work .colIndex) = S (.work .colIndex) := by
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .colIndex) =
      S (.work .colIndex)
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.colIndex)]
  have hS₁cols : S₁ (.work .cols) = unary b.cols := by
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.cols), hinv.cols]
  have hdrainRaw := drainWork_exits .colIndex S₁
  let S₂ := setWork S₁ .colIndex []
  have hdrainWithin : Within (drainWork .colIndex) S₁ S₂ (2 * (b.cols + 1)) := by
    have hlen : (S₁ (.work .colIndex)).length ≤ b.cols := by
      rw [hS₁colIndex]
      exact hinv.colIndexLen
    have hbound : 2 * (S₁ (.work .colIndex)).length + 1 ≤ 2 * (b.cols + 1) := by omega
    exact within_of_exits hdrainRaw hbound
  have hS₂scratch : S₂ (.work .scratch) = [] := by
    change setWork S₁ .colIndex [] (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.scratch)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.scratch)]
    exact lookupClean_scratch hinv.clean
  have hS₂cols : S₂ (.work .cols) = unary b.cols := by
    change setWork S₁ .colIndex [] (.work .cols) = unary b.cols
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.cols), hS₁cols]
  have hS₂rem : S₂ (.work .colsRemaining) = [] := by
    change setWork S₁ .colIndex [] (.work .colsRemaining) = []
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.colsRemaining)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .colsRemaining) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.colsRemaining), hinv.colsRemaining]
  have hcopyRaw := copyCount_exits .cols .colsRemaining .scratch
    (by decide) (by decide) (by decide) S₂ hS₂scratch
  let S₃ := setWork S₂ .colsRemaining (unary b.cols)
  have hcopyRun : (copyCount .cols .colsRemaining .scratch).Exits S₂ (4 * b.cols + 2) S₃ := by
    rw [hS₂cols, hS₂rem, List.append_nil] at hcopyRaw
    simpa [S₃] using hcopyRaw
  have hS₃tokens : S₃ (.work .tokens) = ((b.cells.drop (r * b.cols)).map cellToken).map WorkSym.tok := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.tokens)]
    change setWork S₁ .colIndex [] (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.tokens)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tokens), hinv.tokens]
  have hS₃wit : S₃ (.work .witness) = mines.map WorkSym.bit := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.witness)]
    change setWork S₁ .colIndex [] (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.witness)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.witness), hinv.witness]
  have hS₃rows : S₃ (.work .rows) = unary b.rows := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .rows) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.rows)]
    change setWork S₁ .colIndex [] (.work .rows) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rows)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .rows) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.rows), hinv.rows]
  have hS₃cols : S₃ (.work .cols) = unary b.cols := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.cols), hS₂cols]
  have hS₃rowsRem : S₃ (.work .rowsRemaining) = unary (b.rows - r - 1) := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.rowsRemaining)]
    change setWork S₁ .colIndex [] (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rowsRemaining)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .rowsRemaining) = _
    rw [setWork_self]
  have hS₃rowIndex : S₃ (.work .rowIndex) = unary r := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .rowIndex) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.rowIndex)]
    change setWork S₁ .colIndex [] (.work .rowIndex) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.rowIndex)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .rowIndex) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.rowIndex), hinv.rowIndex]
  have hS₃colIndex : S₃ (.work .colIndex) = unary 0 := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .colIndex) = unary 0
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.colIndex)]
    simp [S₂, setWork, unary]
  have hS₃colsRem : S₃ (.work .colsRemaining) = unary b.cols := by
    simp [S₃, setWork]
  have hS₃index : S₃ (.work .index) = unary (r * b.cols) := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .index) = _
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.index)]
    change setWork S₁ .colIndex [] (.work .index) = _
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.index)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .index) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.index), hinv.index]
  have hS₃sum : S₃ (.work .sum) = [] := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.sum)]
    change setWork S₁ .colIndex [] (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.sum)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.sum), hinv.sum]
  have hS₃clue : S₃ (.work .clue) = [] := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.clue)]
    change setWork S₁ .colIndex [] (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.clue)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.clue), hinv.clue]
  have hS₃tmp3 : S₃ (.work .tempCount3) = [] := by
    change setWork S₂ .colsRemaining (unary b.cols) (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.tempCount3)]
    change setWork S₁ .colIndex [] (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.tempCount3)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tempCount3), hinv.tmp3]
  have hS₃clean : LookupClean S₃ := by
    rcases hinv.clean with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S₃, S₂, S₁, setWork, hbt, htc, hsc, hco]
  have hS₁bound : TempBounded mines S₁ :=
    tempBounded_setWork_other hinv.bound .rowsRemaining (unary (b.rows - r - 1))
      (by simp [TempIndexSlot])
  have hS₂bound : TempBounded mines S₂ :=
    tempBounded_setWork_other hS₁bound .colIndex [] (by simp [TempIndexSlot])
  have hS₃bound : TempBounded mines S₃ :=
    tempBounded_setWork_other hS₂bound .colsRemaining (unary b.cols)
      (by simp [TempIndexSlot])
  have hS₃failed : S₃ (.work .failed) = [] ↔ PrefixValid b mines (r * b.cols) := by
    have hfeq : S₃ (.work .failed) = S (.work .failed) := by
      change setWork S₂ .colsRemaining (unary b.cols) (.work .failed) =
        S (.work .failed)
      rw [setWork_of_ne (by decide : Slot.colsRemaining ≠ Slot.failed)]
      change setWork S₁ .colIndex [] (.work .failed) = S (.work .failed)
      rw [setWork_of_ne (by decide : Slot.colIndex ≠ Slot.failed)]
      change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .failed) =
        S (.work .failed)
      rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.failed)]
    rw [hfeq]
    simpa using hinv.failed
  have hS₃out : S₃ .output = [] := by
    simp [S₃, S₂, S₁, setWork, hinv.output]
  have hCell0 : CellInv b mines r 0 S₃ := by
    refine ⟨?_, hS₃wit, hS₃rows, hS₃cols, hS₃rowsRem, hS₃rowIndex, ?_,
      ?_, ?_, hS₃clean, hS₃tmp3, hS₃sum, hS₃clue, hS₃out, hS₃bound, ?_⟩
    · simpa using hS₃tokens
    · simpa using hS₃colIndex
    · simpa using hS₃colsRem
    · simpa using hS₃index
    · simpa using hS₃failed
  have hcellRunRaw := cellLoop_summary b mines r S₃ hshape hlenMines hr hCell0
  rcases hcellRunRaw with ⟨S₄, hloopRun, hCell4⟩
  have hS₄rowIndex : S₄ (.work .rowIndex) = unary r := hCell4.rowIndex
  let S₅ := setWork S₄ .rowIndex (unary (r + 1))
  have hrowPush : (pushCount .rowIndex 1).Exits S₄ 1 S₅ := by
    have h := pushCount_exits .rowIndex 1 S₄
    have hval : unary 1 ++ S₄ (.work .rowIndex) = unary (r + 1) := by
      rw [hS₄rowIndex, ← unary_append 1 r, Nat.add_comm 1 r]
    rw [hval] at h
    simpa [S₅] using h
  have hpopWithin : Within (popWork .rowsRemaining) S S₁ 1 :=
    within_of_exits hpopRun le_rfl
  have hcopyWithin : Within (copyCount .cols .colsRemaining .scratch) S₂ S₃
      (4 * b.cols + 2) :=
    within_of_exits hcopyRun le_rfl
  have hpushWithin : Within (pushCount .rowIndex 1) S₄ S₅ 1 :=
    within_of_exits hrowPush le_rfl
  have hcomp := within_seq
    (within_seq (within_seq (within_seq hpopWithin hdrainWithin) hcopyWithin) hloopRun)
    hpushWithin
  have hWithin : Within rowBody S S₅ rowBudget := by
    have hcomp' : Within rowBody S S₅
        (1 + 2 * (b.cols + 1) +
          (4 * b.cols + 2) +
          (b.cols * (5000000 * W) + b.cols + 1) + 1) := by
      simpa [rowBody] using hcomp
    exact within_mono hcomp' (by dsimp only [rowBudget, W, workScale]; omega)
  have hrowNext : r * b.cols + b.cols = (r + 1) * b.cols :=
    row_end_index r b.cols
  have hS₅tokens : S₅ (.work .tokens) =
      ((b.cells.drop ((r + 1) * b.cols)).map cellToken).map WorkSym.tok := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.tokens), hCell4.tokens, hrowNext]
  have hS₅wit : S₅ (.work .witness) = mines.map WorkSym.bit := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.witness), hCell4.witness]
  have hS₅rows : S₅ (.work .rows) = unary b.rows := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .rows) = _
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.rows), hCell4.rows]
  have hS₅cols : S₅ (.work .cols) = unary b.cols := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.cols), hCell4.cols]
  have hS₅rowsRem : S₅ (.work .rowsRemaining) = unary (b.rows - (r + 1)) := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .rowsRemaining) =
      unary (b.rows - (r + 1))
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.rowsRemaining), hCell4.rowsRemaining]
    rfl
  have hS₅rowIndex : S₅ (.work .rowIndex) = unary (r + 1) := by simp [S₅, setWork]
  have hS₅colIndexLen : (S₅ (.work .colIndex)).length ≤ b.cols := by
    change (setWork S₄ .rowIndex (unary (r + 1)) (.work .colIndex)).length ≤ b.cols
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.colIndex), hCell4.colIndex]
    simp [unary]
  have hS₅colsRem : S₅ (.work .colsRemaining) = [] := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .colsRemaining) = []
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.colsRemaining), hCell4.colsRemaining]
    have hzero : b.cols - b.cols = 0 := by omega
    rw [hzero]
    rfl
  have hS₅index : S₅ (.work .index) = unary ((r + 1) * b.cols) := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .index) = _
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.index), hCell4.index, hrowNext]
  have hS₅clean : LookupClean S₅ := by
    rcases hCell4.clean with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S₅, setWork, hbt, htc, hsc, hco]
  have hS₅tmp3 : S₅ (.work .tempCount3) = [] := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.tempCount3), hCell4.tmp3]
  have hS₅sum : S₅ (.work .sum) = [] := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.sum), hCell4.sum]
  have hS₅clue : S₅ (.work .clue) = [] := by
    change setWork S₄ .rowIndex (unary (r + 1)) (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.clue), hCell4.clue]
  have hS₅out : S₅ .output = [] := by
    change setWork S₄ .rowIndex (unary (r + 1)) .output = []
    rw [setWork_output]
    exact hCell4.output
  have hS₅bound : TempBounded mines S₅ :=
    tempBounded_setWork_other hCell4.bound .rowIndex (unary (r + 1))
      (by simp [TempIndexSlot])
  have hS₅failed : S₅ (.work .failed) = [] ↔ PrefixValid b mines ((r + 1) * b.cols) := by
    have hfeq : S₅ (.work .failed) = S₄ (.work .failed) := by
      change setWork S₄ .rowIndex (unary (r + 1)) (.work .failed) =
        S₄ (.work .failed)
      rw [setWork_of_ne (by decide : Slot.rowIndex ≠ Slot.failed)]
    rw [hfeq, hCell4.failed, hrowNext]
  refine ⟨S₅, hWithin, ?_⟩
  refine ⟨hS₅tokens, hS₅wit, hS₅rows, hS₅cols, hS₅rowsRem, hS₅rowIndex,
    hS₅colIndexLen, hS₅colsRem, hS₅index, hS₅clean, hS₅tmp3, hS₅sum,
    hS₅clue, hS₅out, hS₅bound, hS₅failed⟩

noncomputable def rowRun (b : Board) (mines : List Bool) (S : VStacks)
    (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hinv0 : RowInv b mines 0 S) :
    (n : ℕ) → { S' : VStacks // n ≤ b.rows → RowInv b mines n S' }
  | 0 => ⟨S, fun _ => hinv0⟩
  | n + 1 =>
      let prev := rowRun b mines S hshape hlenMines hinv0 n
      if h : n < b.rows then
        let hstep := rowBody_summary b mines n prev.1 hshape hlenMines h
          (prev.2 (by omega))
        ⟨Classical.choose hstep, fun _ => (Classical.choose_spec hstep).2⟩
      else
        ⟨prev.1, fun hle => by omega⟩

theorem traverseBoard_summary (b : Board) (mines : List Bool) (S : VStacks)
    (hshape : b.cells.length = b.rows * b.cols)
    (hlenMines : mines.length = b.rows * b.cols)
    (hinv : FreshInv b mines S) :
    ∃ S', Within traverseBoard S S' (traverseBudget b mines) ∧
      S' (.work .tokens) = [] ∧
      S' (.work .sum) = [] ∧
      S' (.work .clue) = [] ∧
      S' .output = S .output ∧
      LookupClean S' ∧
      TempBounded mines S' ∧
      (S' (.work .failed) = [] ↔ PrefixValid b mines b.cells.length) := by
  let W := workScale b mines
  have hW : 1 ≤ W := by unfold W workScale; omega
  have hcopyRaw := copyCount_exits .rows .rowsRemaining .scratch
    (by decide) (by decide) (by decide) S (lookupClean_scratch hinv.clean)
  let S₀ := setWork S .rowsRemaining (unary b.rows)
  have hcopyRun : (copyCount .rows .rowsRemaining .scratch).Exits S (4 * b.rows + 2) S₀ := by
    rw [hinv.rows, hinv.rowsRemaining, List.append_nil] at hcopyRaw
    simpa [S₀] using hcopyRaw
  have hS₀tokens : S₀ (.work .tokens) =
      ((b.cells.drop (0 * b.cols)).map cellToken).map WorkSym.tok := by
    change setWork S .rowsRemaining (unary b.rows) (.work .tokens) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tokens), hinv.tokens]
    simp
  have hS₀wit : S₀ (.work .witness) = mines.map WorkSym.bit := by
    change setWork S .rowsRemaining (unary b.rows) (.work .witness) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.witness), hinv.witness]
  have hS₀rows : S₀ (.work .rows) = unary b.rows := by
    change setWork S .rowsRemaining (unary b.rows) (.work .rows) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.rows), hinv.rows]
  have hS₀cols : S₀ (.work .cols) = unary b.cols := by
    change setWork S .rowsRemaining (unary b.rows) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.cols), hinv.cols]
  have hS₀rowsRem : S₀ (.work .rowsRemaining) = unary (b.rows - 0) := by
    simp [S₀, setWork]
  have hS₀rowIndex : S₀ (.work .rowIndex) = unary 0 := by
    change setWork S .rowsRemaining (unary b.rows) (.work .rowIndex) = unary 0
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.rowIndex), hinv.rowIndex]
    rfl
  have hS₀colIndexLen : (S₀ (.work .colIndex)).length ≤ b.cols := by
    change (setWork S .rowsRemaining (unary b.rows) (.work .colIndex)).length ≤ b.cols
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.colIndex), hinv.colIndex]
    simp
  have hS₀colsRem : S₀ (.work .colsRemaining) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .colsRemaining) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.colsRemaining),
      hinv.colsRemaining]
  have hS₀index : S₀ (.work .index) = unary (0 * b.cols) := by
    change setWork S .rowsRemaining (unary b.rows) (.work .index) = unary (0 * b.cols)
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.index), hinv.index]
    simp [unary]
  have hS₀clean : LookupClean S₀ := by
    rcases hinv.clean with ⟨hbt, htc, hsc, hco⟩
    simp [LookupClean, S₀, setWork, hbt, htc, hsc, hco]
  have hS₀tmp3 : S₀ (.work .tempCount3) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .tempCount3) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tempCount3), hinv.tmp3]
  have hS₀sum : S₀ (.work .sum) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .sum) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.sum), hinv.sum]
  have hS₀clue : S₀ (.work .clue) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .clue) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.clue), hinv.clue]
  have hS₀bound : TempBounded mines S₀ :=
    tempBounded_setWork_other hinv.bound .rowsRemaining (unary b.rows)
      (by simp [TempIndexSlot])
  have hS₀failed : S₀ (.work .failed) = [] ↔ PrefixValid b mines (0 * b.cols) := by
    have hfeq : S₀ (.work .failed) = S (.work .failed) := by
      change setWork S .rowsRemaining (unary b.rows) (.work .failed) = S (.work .failed)
      rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.failed)]
    rw [hfeq, hinv.failed]
    simp [prefixValid_zero]
  have hRow0 : RowInv b mines 0 S₀ := by
    have hS₀out : S₀ .output = [] := by
      change setWork S .rowsRemaining (unary b.rows) .output = []
      rw [setWork_output]
      exact hinv.output
    refine ⟨by simpa using hS₀tokens, hS₀wit, hS₀rows, hS₀cols, by simpa using hS₀rowsRem,
      by simpa using hS₀rowIndex, hS₀colIndexLen, hS₀colsRem,
      by simpa using hS₀index, hS₀clean, hS₀tmp3, hS₀sum, hS₀clue,
      hS₀out, hS₀bound, by simpa using hS₀failed⟩
  let Sseq : ℕ → VStacks := fun i =>
    (rowRun b mines S₀ hshape hlenMines hRow0 i).1
  have hbody : ∀ i < b.rows, Within rowBody (Sseq i) (Sseq (i + 1))
      (rowBudget b mines) := by
    intro i hi
    let prev := rowRun b mines S₀ hshape hlenMines hRow0 i
    have hstep := rowBody_summary b mines i prev.1 hshape hlenMines hi (prev.2 (by omega))
    have hSpec := Classical.choose_spec hstep
    have hnext : Sseq (i + 1) = Classical.choose hstep := by
      simp [Sseq, rowRun, hi, prev, hstep]
    rw [hnext]
    simpa [rowBudget, W] using hSpec.1
  have htrue : ∀ i < b.rows, someWork ((Sseq i) (.work .rowsRemaining)).head? = true := by
    intro i hi
    have hinvI : RowInv b mines i (Sseq i) :=
      (rowRun b mines S₀ hshape hlenMines hRow0 i).2 (by omega)
    rw [hinvI.rowsRemaining]
    exact someWork_unary_head (by omega)
  have hfalse : someWork ((Sseq b.rows) (.work .rowsRemaining)).head? = false := by
    have hinvI : RowInv b mines b.rows (Sseq b.rows) :=
      (rowRun b mines S₀ hshape hlenMines hRow0 b.rows).2 le_rfl
    rw [hinvI.rowsRemaining]
    have hsub : b.rows - b.rows = 0 := by omega
    rw [hsub]
    exact someWork_unary_zero
  have hloop := within_loopWhile (k := .work .rowsRemaining) someWork rowBody
    b.rows (rowBudget b mines) Sseq hbody htrue hfalse
  let Sfin := Sseq b.rows
  have hinvFin : RowInv b mines b.rows Sfin :=
    (rowRun b mines S₀ hshape hlenMines hRow0 b.rows).2 le_rfl
  have hcopyWithin : Within (copyCount .rows .rowsRemaining .scratch) S S₀
      (4 * b.rows + 2) :=
    within_of_exits hcopyRun le_rfl
  have hcomp := within_seq hcopyWithin hloop
  have hWithin : Within traverseBoard S Sfin (traverseBudget b mines) := by
    have hcomp' : Within traverseBoard S Sfin
        ((4 * b.rows + 2) + (b.rows * rowBudget b mines + b.rows + 1)) := by
      simpa [traverseBoard, Sfin, Sseq, rowRun] using hcomp
    simpa [traverseBudget] using hcomp'
  have hfinalTokens : Sfin (.work .tokens) = [] := by
    rw [hinvFin.tokens]
    have hrows : b.rows * b.cols = b.cells.length := hshape.symm
    rw [hrows, List.drop_length]
    rfl
  have hfinalFailed : Sfin (.work .failed) = [] ↔ PrefixValid b mines b.cells.length := by
    rw [hinvFin.failed, hshape]
  have hfinalOut : Sfin .output = S .output :=
    hinvFin.output.trans hinv.output.symm
  refine ⟨Sfin, hWithin, hfinalTokens, hinvFin.sum, hinvFin.clue, hfinalOut,
    hinvFin.clean, hinvFin.bound, hfinalFailed⟩

/-- Stacks used before shape checking that are never touched by the shape
computation. -/
def PreserveCore (S S' : VStacks) : Prop :=
  S' (.work .tokens) = S (.work .tokens) ∧
  S' (.work .witness) = S (.work .witness) ∧
  S' (.work .rows) = S (.work .rows) ∧
  S' (.work .cols) = S (.work .cols) ∧
  S' (.work .rowIndex) = S (.work .rowIndex) ∧
  S' (.work .colIndex) = S (.work .colIndex) ∧
  S' (.work .colsRemaining) = S (.work .colsRemaining) ∧
  S' (.work .index) = S (.work .index) ∧
  S' (.work .sum) = S (.work .sum) ∧
  S' (.work .clue) = S (.work .clue) ∧
  S' (.work .tempCount3) = S (.work .tempCount3) ∧
  S' (.work .bitTemp) = S (.work .bitTemp) ∧
  S' .output = S .output

theorem preserveCore_trans {S₀ S₁ S₂ : VStacks}
    (h₁ : PreserveCore S₀ S₁) (h₂ : PreserveCore S₁ S₂) :
    PreserveCore S₀ S₂ := by
  rcases h₁ with ⟨t, w, r, c, ri, ci, cr, i, su, cl, tc, bt, out⟩
  rcases h₂ with ⟨t', w', r', c', ri', ci', cr', i', su', cl', tc', bt', out'⟩
  simp [PreserveCore, t, w, r, c, ri, ci, cr, i, su, cl, tc, bt, out,
    t', w', r', c', ri', ci', cr', i', su', cl', tc', bt', out']

/-- Loop invariant while computing `rows * cols` into `expectedCells`. -/
structure ShapeBuildInv (b : Board) (r : ℕ) (S : VStacks) : Prop where
  rowsRemaining : S (.work .rowsRemaining) = unary (b.rows - r)
  cols : S (.work .cols) = unary b.cols
  expectedCells : S (.work .expectedCells) = unary (r * b.cols)
  tmpCount : S (.work .tempCount) = []
  scratch : S (.work .scratch) = []
  condition : S (.work .condition) = []

theorem shapeRowBody_summary (b : Board) (r : ℕ) (S : VStacks)
    (hr : r < b.rows) (hinv : ShapeBuildInv b r S) :
    ∃ S', Within shapeRowBody S S' (10 * b.cols + 7) ∧
      ShapeBuildInv b (r + 1) S' ∧
      PreserveCore S S' ∧
      S' (.work .failed) = S (.work .failed) ∧
      S' (.work .expectedScratch) = S (.work .expectedScratch) ∧
      (∀ t, TempIndexSlot t → S' (.work t) = S (.work t)) := by
  have hrowsPos : 0 < b.rows - r := by omega
  have hpopTail : (S (.work .rowsRemaining)).tail = unary (b.rows - r - 1) := by
    rw [hinv.rowsRemaining]
    exact unary_tail (b.rows - r) hrowsPos
  let S₁ := setWork S .rowsRemaining (unary (b.rows - r - 1))
  have hpopRun : (popWork .rowsRemaining).Exits S 1 S₁ := by
    have h := popWork_exits .rowsRemaining S
    rw [hpopTail] at h
    simpa [S₁] using h
  have hS₁tmp : S₁ (.work .tempCount) = [] := by
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .tempCount) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tempCount), hinv.tmpCount]
  have hS₁scr : S₁ (.work .scratch) = [] := by
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.scratch), hinv.scratch]
  have hS₁cols : S₁ (.work .cols) = unary b.cols := by
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.cols), hinv.cols]
  have hdrain1 : (drainWork .tempCount).Exits S₁ 1 S₁ := by
    have h := drainWork_exits .tempCount S₁
    rw [hS₁tmp] at h
    have hU : setWork S₁ .tempCount [] = S₁ :=
      setWork_same S₁ .tempCount [] hS₁tmp
    simpa [hU] using h
  have hcopy1Raw := copyCount_exits .cols .tempCount .scratch
    (by decide) (by decide) (by decide) S₁ hS₁scr
  let S₃ := setWork S₁ .tempCount (unary b.cols)
  have hcopy1 : (copyCount .cols .tempCount .scratch).Exits S₁ (4 * b.cols + 2) S₃ := by
    rw [hS₁cols, hS₁tmp, List.append_nil] at hcopy1Raw
    simpa [S₃] using hcopy1Raw
  have hS₃tmp : S₃ (.work .tempCount) = unary b.cols := by simp [S₃, setWork]
  have hS₃scr : S₃ (.work .scratch) = [] := by
    change setWork S₁ .tempCount (unary b.cols) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.scratch), hS₁scr]
  have hS₃exp : S₃ (.work .expectedCells) = unary (r * b.cols) := by
    change setWork S₁ .tempCount (unary b.cols) (.work .expectedCells) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.expectedCells)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .expectedCells) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.expectedCells), hinv.expectedCells]
  have hcopy2Raw := copyCount_exits .tempCount .expectedCells .scratch
    (by decide) (by decide) (by decide) S₃ hS₃scr
  have hsumUnary :
      unary b.cols ++ unary (r * b.cols) = unary ((r + 1) * b.cols) := by
    rw [← unary_append b.cols (r * b.cols), Nat.add_comm b.cols (r * b.cols),
      row_end_index r b.cols]
  let S₄ := setWork S₃ .expectedCells (unary ((r + 1) * b.cols))
  have hcopy2 : (copyCount .tempCount .expectedCells .scratch).Exits S₃
      (4 * b.cols + 2) S₄ := by
    rw [hS₃tmp, hS₃exp, hsumUnary] at hcopy2Raw
    simpa [S₄] using hcopy2Raw
  have hS₄tmp : S₄ (.work .tempCount) = unary b.cols := by
    change setWork S₃ .expectedCells (unary ((r + 1) * b.cols)) (.work .tempCount) = _
    rw [setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.tempCount), hS₃tmp]
  have hS₄exp : S₄ (.work .expectedCells) = unary ((r + 1) * b.cols) := by
    simp [S₄, setWork]
  have hdrain2Raw := drainWork_exits .tempCount S₄
  let S₅ := setWork S₄ .tempCount []
  have hdrain2 : (drainWork .tempCount).Exits S₄ (2 * b.cols + 1) S₅ := by
    rw [hS₄tmp] at hdrain2Raw
    simp only [unary_length] at hdrain2Raw
    simpa [S₅] using hdrain2Raw
  have hWithin : Within shapeRowBody S S₅ (10 * b.cols + 7) := by
    have hcomp := within_seq
      (within_seq
        (within_seq
          (within_seq (within_of_exits hpopRun le_rfl)
            (within_of_exits hdrain1 le_rfl))
          (within_of_exits hcopy1 le_rfl))
        (within_of_exits hcopy2 le_rfl))
      (within_of_exits hdrain2 le_rfl)
    have hcomp' : Within shapeRowBody S S₅
        (1 + 1 + (4 * b.cols + 2) + (4 * b.cols + 2) + (2 * b.cols + 1)) := by
      simpa [shapeRowBody] using hcomp
    exact within_mono hcomp' (by omega)
  have hrowsRem : S₅ (.work .rowsRemaining) = unary (b.rows - (r + 1)) := by
    change setWork S₄ .tempCount [] (.work .rowsRemaining) = unary (b.rows - (r + 1))
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.rowsRemaining)]
    change setWork S₃ .expectedCells (unary ((r + 1) * b.cols)) (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.rowsRemaining)]
    change setWork S₁ .tempCount (unary b.cols) (.work .rowsRemaining) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.rowsRemaining)]
    change S₁ (.work .rowsRemaining) = _
    simp [S₁, setWork]
    rfl
  have hcols : S₅ (.work .cols) = unary b.cols := by
    change setWork S₄ .tempCount [] (.work .cols) = unary b.cols
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.cols)]
    change setWork S₃ .expectedCells (unary ((r + 1) * b.cols)) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.cols)]
    change setWork S₁ .tempCount (unary b.cols) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.cols), hS₁cols]
  have htmp : S₅ (.work .tempCount) = [] := by simp [S₅, setWork]
  have hscr : S₅ (.work .scratch) = [] := by
    change setWork S₄ .tempCount [] (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.scratch)]
    change setWork S₃ .expectedCells (unary ((r + 1) * b.cols)) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.scratch)]
    change setWork S₁ .tempCount (unary b.cols) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.scratch), hS₁scr]
  have hcond : S₅ (.work .condition) = [] := by
    change setWork S₄ .tempCount [] (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.condition)]
    change setWork S₃ .expectedCells (unary ((r + 1) * b.cols)) (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.condition)]
    change setWork S₁ .tempCount (unary b.cols) (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.condition)]
    change setWork S .rowsRemaining (unary (b.rows - r - 1)) (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.condition), hinv.condition]
  have hcore : PreserveCore S S₅ := by
    simp [PreserveCore, S₅, S₄, S₃, S₁, setWork]
  have hfailedEq : S₅ (.work .failed) = S (.work .failed) := by
    simp [S₅, S₄, S₃, S₁, setWork]
  have hexpScratchEq : S₅ (.work .expectedScratch) = S (.work .expectedScratch) := by
    simp [S₅, S₄, S₃, S₁, setWork]
  have htempEq : ∀ t, TempIndexSlot t → S₅ (.work t) = S (.work t) := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [S₅, S₄, S₃, S₁, setWork]
  have hS₅exp : S₅ (.work .expectedCells) = unary ((r + 1) * b.cols) := by
    change setWork S₄ .tempCount [] (.work .expectedCells) = _
    rw [setWork_of_ne (by decide : Slot.tempCount ≠ Slot.expectedCells)]
    exact hS₄exp
  refine ⟨S₅, hWithin, ?_, hcore, hfailedEq, hexpScratchEq, htempEq⟩
  exact ⟨hrowsRem, hcols, hS₅exp, htmp, hscr, hcond⟩

def ShapeRunInv (b : Board) (n : ℕ) (S₀ S : VStacks) : Prop :=
  ShapeBuildInv b n S ∧
    PreserveCore S₀ S ∧
    S (.work .failed) = S₀ (.work .failed) ∧
    S (.work .expectedScratch) = S₀ (.work .expectedScratch) ∧
    (∀ t, TempIndexSlot t → S (.work t) = S₀ (.work t))

noncomputable def shapeRowRun (b : Board) (S₀ : VStacks)
    (hinv0 : ShapeBuildInv b 0 S₀) :
    (n : ℕ) → { S' : VStacks // n ≤ b.rows → ShapeRunInv b n S₀ S' }
  | 0 =>
      ⟨S₀, fun _ => ⟨hinv0, by simp [PreserveCore], rfl, rfl,
        fun _ _ => rfl⟩⟩
  | n + 1 =>
      let prev := shapeRowRun b S₀ hinv0 n
      if h : n < b.rows then
        let prevInv := prev.2 (by omega)
        let hstep := shapeRowBody_summary b n prev.1 h prevInv.1
        let S' := Classical.choose hstep
        have hSpec := Classical.choose_spec hstep
        ⟨S', fun _ =>
          ⟨hSpec.2.1,
            preserveCore_trans prevInv.2.1 hSpec.2.2.1,
            hSpec.2.2.2.1.trans prevInv.2.2.1,
            hSpec.2.2.2.2.1.trans prevInv.2.2.2.1,
            fun t ht => (hSpec.2.2.2.2.2 t ht).trans (prevInv.2.2.2.2 t ht)⟩⟩
      else
        ⟨prev.1, fun hle => by omega⟩

theorem multiplyRowsCols_summary (b : Board) (mines : List Bool) (S : VStacks)
    (hrows : S (.work .rows) = unary b.rows)
    (hcols : S (.work .cols) = unary b.cols)
    (hrowsRem0 : S (.work .rowsRemaining) = [])
    (hexp0 : S (.work .expectedCells) = [])
    (htmp0 : S (.work .tempCount) = [])
    (hscr0 : S (.work .scratch) = [])
    (hcond0 : S (.work .condition) = [])
    (hbound : TempBounded mines S) :
    ∃ S', Within multiplyRowsCols S S'
        ((4 * b.rows + 2) + (b.rows * (10 * b.cols + 7) + b.rows + 1)) ∧
      S' (.work .expectedCells) = unary (b.rows * b.cols) ∧
      S' (.work .rowsRemaining) = [] ∧
      S' (.work .tempCount) = [] ∧
      S' (.work .scratch) = [] ∧
      S' (.work .condition) = [] ∧
      PreserveCore S S' ∧
      S' (.work .failed) = S (.work .failed) ∧
      S' (.work .expectedScratch) = S (.work .expectedScratch) ∧
      TempBounded mines S' := by
  let B := 10 * b.cols + 7
  have hcopyRaw := copyCount_exits .rows .rowsRemaining .scratch
    (by decide) (by decide) (by decide) S hscr0
  let S₀ := setWork S .rowsRemaining (unary b.rows)
  have hcopyRun : (copyCount .rows .rowsRemaining .scratch).Exits S
      (4 * b.rows + 2) S₀ := by
    rw [hrows, hrowsRem0, List.append_nil] at hcopyRaw
    simpa [S₀] using hcopyRaw
  have hS₀rowsRem : S₀ (.work .rowsRemaining) = unary (b.rows - 0) := by
    simp [S₀, setWork]
  have hS₀cols : S₀ (.work .cols) = unary b.cols := by
    change setWork S .rowsRemaining (unary b.rows) (.work .cols) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.cols), hcols]
  have hS₀exp : S₀ (.work .expectedCells) = unary (0 * b.cols) := by
    change setWork S .rowsRemaining (unary b.rows) (.work .expectedCells) = _
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.expectedCells), hexp0]
    simp [unary]
  have hS₀tmp : S₀ (.work .tempCount) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .tempCount) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.tempCount), htmp0]
  have hS₀scr : S₀ (.work .scratch) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .scratch) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.scratch), hscr0]
  have hS₀cond : S₀ (.work .condition) = [] := by
    change setWork S .rowsRemaining (unary b.rows) (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.condition), hcond0]
  have hBuild0 : ShapeBuildInv b 0 S₀ :=
    ⟨hS₀rowsRem, hS₀cols, hS₀exp, hS₀tmp, hS₀scr, hS₀cond⟩
  have hCore0 : PreserveCore S S₀ := by
    simp [PreserveCore, S₀, setWork]
  have hFailed0 : S₀ (.work .failed) = S (.work .failed) := by
    change setWork S .rowsRemaining (unary b.rows) (.work .failed) = S (.work .failed)
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.failed)]
  have hExpScr0 : S₀ (.work .expectedScratch) = S (.work .expectedScratch) := by
    change setWork S .rowsRemaining (unary b.rows) (.work .expectedScratch) =
      S (.work .expectedScratch)
    rw [setWork_of_ne (by decide : Slot.rowsRemaining ≠ Slot.expectedScratch)]
  have hTemp0 : ∀ t, TempIndexSlot t → S₀ (.work t) = S (.work t) := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [S₀, setWork]
  have hRun0 : ShapeRunInv b 0 S S₀ :=
    ⟨hBuild0, hCore0, hFailed0, hExpScr0, hTemp0⟩
  let Sseq : ℕ → VStacks := fun i =>
    (shapeRowRun b S₀ hBuild0 i).1
  have hbody : ∀ i < b.rows, Within shapeRowBody (Sseq i) (Sseq (i + 1)) B := by
    intro i hi
    let prev := shapeRowRun b S₀ hBuild0 i
    have prevInv := prev.2 (by omega)
    have hstep := shapeRowBody_summary b i prev.1 hi prevInv.1
    have hSpec := Classical.choose_spec hstep
    have hnext : Sseq (i + 1) = Classical.choose hstep := by
      simp [Sseq, shapeRowRun, hi, prev, hstep]
    rw [hnext]
    exact hSpec.1
  have htrue : ∀ i < b.rows, someWork ((Sseq i) (.work .rowsRemaining)).head? = true := by
    intro i hi
    have hinvI : ShapeRunInv b i S₀ (Sseq i) :=
      (shapeRowRun b S₀ hBuild0 i).2 (by omega)
    rw [hinvI.1.rowsRemaining]
    exact someWork_unary_head (by omega)
  have hfalse : someWork ((Sseq b.rows) (.work .rowsRemaining)).head? = false := by
    have hinvI : ShapeRunInv b b.rows S₀ (Sseq b.rows) :=
      (shapeRowRun b S₀ hBuild0 b.rows).2 le_rfl
    rw [hinvI.1.rowsRemaining]
    have hsub : b.rows - b.rows = 0 := by omega
    rw [hsub]
    exact someWork_unary_zero
  have hloop := within_loopWhile (k := .work .rowsRemaining) someWork shapeRowBody
    b.rows B Sseq hbody htrue hfalse
  have hcopyWithin : Within (copyCount .rows .rowsRemaining .scratch) S S₀
      (4 * b.rows + 2) :=
    within_of_exits hcopyRun le_rfl
  have hcomp := within_seq hcopyWithin hloop
  let Sfin := Sseq b.rows
  have hWithin : Within multiplyRowsCols S Sfin
      ((4 * b.rows + 2) + (b.rows * (10 * b.cols + 7) + b.rows + 1)) := by
    simpa [multiplyRowsCols, B, Sfin, Sseq, shapeRowRun] using hcomp
  have hRunFin : ShapeRunInv b b.rows S₀ Sfin :=
    (shapeRowRun b S₀ hBuild0 b.rows).2 le_rfl
  have hFinExp : Sfin (.work .expectedCells) = unary (b.rows * b.cols) :=
    hRunFin.1.expectedCells
  have hFinRowsRem : Sfin (.work .rowsRemaining) = [] := by
    rw [hRunFin.1.rowsRemaining]
    have hsub : b.rows - b.rows = 0 := by omega
    rw [hsub]
    rfl
  have hFinCore : PreserveCore S Sfin :=
    preserveCore_trans hCore0 hRunFin.2.1
  have hFinFailedEq : Sfin (.work .failed) = S (.work .failed) :=
    hRunFin.2.2.1.trans hFailed0
  have hFinExpScrEq : Sfin (.work .expectedScratch) = S (.work .expectedScratch) :=
    hRunFin.2.2.2.1.trans hExpScr0
  have hFinTempEq : ∀ t, TempIndexSlot t → Sfin (.work t) = S (.work t) := by
    intro t ht
    exact (hRunFin.2.2.2.2 t ht).trans (hTemp0 t ht)
  have hFinBound : TempBounded mines Sfin :=
    tempBounded_of_tempPreserve hbound hFinTempEq
  refine ⟨Sfin, hWithin, hFinExp, hFinRowsRem, hRunFin.1.tmpCount,
    hRunFin.1.scratch, hRunFin.1.condition, hFinCore, hFinFailedEq,
    hFinExpScrEq, hFinBound⟩

/-- State after parsing, saving the cell count, and comparing cell and
certificate lengths. -/
structure SetupInv (b : Board) (mines : List Bool) (S : VStacks) : Prop where
  tokens : S (.work .tokens) = ((b.cells.map cellToken).map WorkSym.tok)
  witness : S (.work .witness) = mines.map WorkSym.bit
  rows : S (.work .rows) = unary b.rows
  cols : S (.work .cols) = unary b.cols
  rowsRemaining : S (.work .rowsRemaining) = []
  rowIndex : S (.work .rowIndex) = []
  colIndex : S (.work .colIndex) = []
  colsRemaining : S (.work .colsRemaining) = []
  index : S (.work .index) = []
  expectedCells : S (.work .expectedCells) = []
  tempCount : S (.work .tempCount) = []
  scratch : S (.work .scratch) = []
  condition : S (.work .condition) = []
  expectedScratch : S (.work .expectedScratch) = unary b.cells.length
  clean : LookupClean S
  tmp3 : S (.work .tempCount3) = []
  sum : S (.work .sum) = []
  clue : S (.work .clue) = []
  output : S .output = []
  bound : TempBounded mines S
  failed : S (.work .failed) = []

def shapeBudget (b : Board) : ℕ :=
  (4 * b.rows + 2) +
    (b.rows * (10 * b.cols + 7) + b.rows + 1) +
    (5 * (b.rows * b.cols) + 4)

theorem checkShape_summary (b : Board) (mines : List Bool) (S : VStacks)
    (hinv : SetupInv b mines S) :
    ∃ S', Within checkShape S S' (shapeBudget b) ∧
      (S' (.work .failed) = [] ↔ b.cells.length = b.rows * b.cols) ∧
      S' .output = S .output ∧
      S' (.work .condition) = [] ∧
      (S' (.work .failed) = [] → FreshInv b mines S') := by
  let m := b.rows * b.cols
  let n := b.cells.length
  have hmul := multiplyRowsCols_summary b mines S hinv.rows hinv.cols
    hinv.rowsRemaining hinv.expectedCells hinv.tempCount hinv.scratch
    hinv.condition hinv.bound
  rcases hmul with ⟨S₁, hmulRun, hexp1, hrowsRem1, htmp1, hscr1, hcond1,
    hcore1, hfail1, hexpScr1, hbound1⟩
  have hOut1 : S₁ .output = S .output := by
    rcases hcore1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hout⟩
    exact hout
  have hexpScr1' : S₁ (.work .expectedScratch) = unary n :=
    hexpScr1.trans hinv.expectedScratch
  have hfail1Empty : S₁ (.work .failed) = [] := by
    rw [hfail1]
    exact hinv.failed
  have hclean1 : LookupClean S₁ := by
    rcases hinv.clean with ⟨hbt, htc, hsc, hco⟩
    have hbt1 : S₁ (.work .bitTemp) = [] := by
      rcases hcore1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
      exact h.trans hbt
    exact ⟨hbt1, htmp1, hscr1, hcond1⟩
  have hshapeRun : ∀ {S' : VStacks},
      (compareCounts .expectedCells .expectedScratch).Exits S₁ (5 * m + 4) S' →
      Within checkShape S S' (shapeBudget b) := by
    intro S' hcmpRun
    have hcmpWithin : Within (compareCounts .expectedCells .expectedScratch)
        S₁ S' (5 * m + 4) := within_of_exits hcmpRun le_rfl
    have hAll := within_seq hmulRun hcmpWithin
    simpa [checkShape, shapeBudget, m] using hAll
  by_cases hEq : m = n
  · have hcmp := compareCounts_exits_equal .expectedCells .expectedScratch m S₁
      hexp1 (by rw [hexpScr1', hEq]) hcond1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let S₂ := setWork
      (setWork (setWork S₁ .expectedCells []) .expectedScratch [])
      .failed (S₁ (.work .failed))
    have hcmpRun : (compareCounts .expectedCells .expectedScratch).Exits S₁
        (5 * m + 4) S₂ := hcmp
    have hCore2 : PreserveCore S₁ S₂ := by
      simp [PreserveCore, S₂, setWork]
    have hCoreFin : PreserveCore S S₂ := preserveCore_trans hcore1 hCore2
    have hclean2 : LookupClean S₂ := by
      rcases hclean1 with ⟨hbt, htc, hsc, hco⟩
      simp [LookupClean, S₂, setWork, hbt, htc, hsc, hco]
    have htemp2 : ∀ t, TempIndexSlot t → S₂ (.work t) = S₁ (.work t) := by
      intro t ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [S₂, setWork]
    have hbound2 : TempBounded mines S₂ :=
      tempBounded_of_tempPreserve hbound1 htemp2
    have hrowsRem2 : S₂ (.work .rowsRemaining) = [] := by
      change setWork (setWork (setWork S₁ .expectedCells []) .expectedScratch [])
        .failed (S₁ (.work .failed)) (.work .rowsRemaining) = []
      rw [setWork_of_ne (by decide : Slot.failed ≠ Slot.rowsRemaining),
        setWork_of_ne (by decide : Slot.expectedScratch ≠ Slot.rowsRemaining),
        setWork_of_ne (by decide : Slot.expectedCells ≠ Slot.rowsRemaining), hrowsRem1]
    have hfail2 : S₂ (.work .failed) = [] := by
      simp [S₂, setWork, hfail1Empty]
    have hfresh : FreshInv b mines S₂ := by
      rcases hCoreFin with ⟨tEq, wEq, rEq, cEq, riEq, ciEq, crEq, iEq,
        suEq, clEq, tcEq, btEq, outEq⟩
      exact ⟨tEq.trans hinv.tokens, wEq.trans hinv.witness,
        rEq.trans hinv.rows, cEq.trans hinv.cols, hrowsRem2,
        riEq.trans hinv.rowIndex, ciEq.trans hinv.colIndex,
        crEq.trans hinv.colsRemaining, iEq.trans hinv.index, hclean2,
        tcEq.trans hinv.tmp3, suEq.trans hinv.sum, clEq.trans hinv.clue,
        outEq.trans hinv.output,
        hbound2, hfail2⟩
    have hOut2 : S₂ .output = S .output := by
      rcases hCoreFin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hout⟩
      exact hout
    have hCond2 : S₂ (.work .condition) = [] := by
      simp [S₂, setWork, hcond1]
    refine ⟨S₂, hshapeRun hcmpRun, ?_, hOut2, hCond2, fun _ => hfresh⟩
    constructor
    · intro _
      exact hEq.symm
    · intro _
      exact hfail2
  · by_cases hlt : m < n
    · have hcmp := compareCounts_exits_right_longer .expectedCells .expectedScratch
        m n S₁ hexp1 hexpScr1' hcond1 hlt
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases hcmp with ⟨S₂, hcmpRun, hS₂Eq⟩
      have hNonempty : S₂ (.work .failed) ≠ [] := by
        rw [hS₂Eq]
        simp [setWork3, setWork]
      have hiff : S₂ (.work .failed) = [] ↔ b.cells.length = b.rows * b.cols := by
        constructor
        · intro h
          exact (hNonempty h).elim
        · intro hnm
          have hmn : m = n := hnm.symm
          exact (hEq hmn).elim
      have hOut2 : S₂ .output = S .output := by
        rw [hS₂Eq]
        simp [setWork3, setWork]
        exact hOut1
      have hCond2 : S₂ (.work .condition) = [] := by
        rw [hS₂Eq]
        simp [setWork3, setWork, hcond1]
      exact ⟨S₂, hshapeRun hcmpRun, hiff, hOut2, hCond2, fun h => (hNonempty h).elim⟩
    · have hlen : n ≤ m := by omega
      have hlt' : n < m := by omega
      have hcmp := compareCounts_exits_left_longer .expectedCells .expectedScratch
        m n S₁ hexp1 hexpScr1' hcond1 hlen
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let S₂ := setWork
        (setWork (setWork S₁ .expectedCells []) .expectedScratch [])
        .failed (unary (m - n) ++ S₁ (.work .failed))
      have hcmpRun : (compareCounts .expectedCells .expectedScratch).Exits S₁
          (5 * m + 4) S₂ := hcmp
      have hNonempty : S₂ (.work .failed) ≠ [] := by
        intro h
        have hlen0 := congrArg List.length h
        simp [S₂, setWork, unary] at hlen0
        omega
      have hiff : S₂ (.work .failed) = [] ↔ b.cells.length = b.rows * b.cols := by
        constructor
        · intro h
          exact (hNonempty h).elim
        · intro hnm
          have hmn : m = n := hnm.symm
          exact (hEq hmn).elim
      have hOut2 : S₂ .output = S .output := by
        simp [S₂, setWork]
        exact hOut1
      have hCond2 : S₂ (.work .condition) = [] := by
        simp [S₂, setWork, hcond1]
      exact ⟨S₂, hshapeRun hcmpRun, hiff, hOut2, hCond2, fun h => (hNonempty h).elim⟩

def verifyBudget (b : Board) (mines : List Bool) : ℕ :=
  parseCost b mines + (4 * b.cells.length + 2) + (5 * b.cells.length + 4) +
    (2 + (shapeBudget b + (3 + traverseBudget b mines))) + 3

theorem emitResult_exits_nonempty (S : VStacks) (hfail : S (.work .failed) ≠ [])
    (hcond : S (.work .condition) = []) (hout : S .output = []) :
    emitResult.Exits S 3 (Function.update S Stack.output [false]) := by
  have hpushRaw := pushList_exits (Γ := Alphabet) Stack.output [false] S
  have hpush : (pushList Stack.output [false]).Exits S 1
      (Function.update S Stack.output [false]) := by
    simpa [hout] using hpushRaw
  have hpush' : (pushList Stack.output [false]).Exits
      (setWork S .condition []) 1 (Function.update S Stack.output [false]) := by
    have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
    simpa [hU] using hpush
  have hif := ifNonempty_exits_true .failed
    (pushList Stack.output [false]) (pushList Stack.output [true])
    S hfail hcond hpush'
  simpa [emitResult] using hif

theorem emitResult_exits_empty (S : VStacks) (hfail : S (.work .failed) = [])
    (hcond : S (.work .condition) = []) (hout : S .output = []) :
    emitResult.Exits S 3 (Function.update S Stack.output [true]) := by
  have hpushRaw := pushList_exits (Γ := Alphabet) Stack.output [true] S
  have hpush : (pushList Stack.output [true]).Exits S 1
      (Function.update S Stack.output [true]) := by
    simpa [hout] using hpushRaw
  have hpush' : (pushList Stack.output [true]).Exits
      (setWork S .condition []) 1 (Function.update S Stack.output [true]) := by
    have hU : setWork S .condition [] = S := setWork_same S .condition [] hcond
    simpa [hU] using hpush
  have hif := ifNonempty_exits_false .failed
    (pushList Stack.output [false]) (pushList Stack.output [true])
    S hfail hcond hpush'
  simpa [emitResult] using hif

theorem verifyRoutine_exits (b : Board) (mines : List Bool) :
    ∃ n Sfin,
      verifyRoutine.Exits
        (emptyVerifierStacks
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)))
        n Sfin ∧
      n ≤ verifyBudget b mines ∧
      Sfin .output = [MinesweeperSemantic.verify (b, mines)] := by
  let input :=
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines)
  let P := parsedStacks b mines
  let S₀ := setWork P .expectedScratch (unary b.cells.length)
  have hparse := parseBoardAndWitness_exits b mines
  have hparseW : Within parseBoardAndWitness (emptyVerifierStacks input)
      P (parseCost b mines) := by
    simpa [input, P] using within_of_exits hparse le_rfl
  have hsaveRaw := copyCount_exits .cellCount .expectedScratch .scratch
    (by decide) (by decide) (by decide) P (by rfl)
  have hsaveRun : saveCellCount.Exits P (4 * b.cells.length + 2) S₀ := by
    have hPcell : P (.work .cellCount) = unary b.cells.length := rfl
    have hPexp : P (.work .expectedScratch) = [] := rfl
    rw [hPcell, hPexp, List.append_nil] at hsaveRaw
    simpa [saveCellCount, S₀] using hsaveRaw
  have hPre : Within (seq parseBoardAndWitness saveCellCount)
      (emptyVerifierStacks input) S₀
      (parseCost b mines + (4 * b.cells.length + 2)) :=
    within_seq hparseW (within_of_exits hsaveRun le_rfl)
  have hS0cell : S₀ (.work .cellCount) = unary b.cells.length := by
    change setWork P .expectedScratch (unary b.cells.length) (.work .cellCount) = _
    rw [setWork_of_ne (by decide : Slot.expectedScratch ≠ Slot.cellCount)]
    rfl
  have hS0wit : S₀ (.work .witCount) = unary mines.length := by
    change setWork P .expectedScratch (unary b.cells.length) (.work .witCount) = _
    rw [setWork_of_ne (by decide : Slot.expectedScratch ≠ Slot.witCount)]
    rfl
  have hS0cond : S₀ (.work .condition) = [] := by
    change setWork P .expectedScratch (unary b.cells.length) (.work .condition) = []
    rw [setWork_of_ne (by decide : Slot.expectedScratch ≠ Slot.condition)]
    rfl
  have hS0out : S₀ .output = [] := by
    change setWork P .expectedScratch (unary b.cells.length) .output = []
    rw [setWork_output]
    rfl
  by_cases hLenEq : b.cells.length = mines.length
  · have hcmp := compareCounts_exits_equal .cellCount .witCount b.cells.length S₀
      hS0cell (by rw [hS0wit, hLenEq]) hS0cond
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let S₁ := setWork (setWork (setWork S₀ .cellCount []) .witCount [])
      .failed (S₀ (.work .failed))
    have hcmpRun : (compareCounts .cellCount .witCount).Exits S₀
        (5 * b.cells.length + 4) S₁ := hcmp
    have hcmpW : Within
        (seq (seq parseBoardAndWitness saveCellCount)
          (compareCounts .cellCount .witCount))
        (emptyVerifierStacks input) S₁
        (parseCost b mines + (4 * b.cells.length + 2) + (5 * b.cells.length + 4)) :=
      within_seq hPre (within_of_exits hcmpRun le_rfl)
    have hSetup : SetupInv b mines S₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩ <;>
        simp [S₁, S₀, setWork, P, parsedStacks, LookupClean, TempBounded]
    have hS1cond : S₁ (.work .condition) = [] := by
      change setWork (setWork (setWork S₀ .cellCount []) .witCount [])
        .failed (S₀ (.work .failed)) (.work .condition) = []
      rw [setWork_of_ne (by decide : Slot.failed ≠ Slot.condition),
        setWork_of_ne (by decide : Slot.witCount ≠ Slot.condition),
        setWork_of_ne (by decide : Slot.cellCount ≠ Slot.condition)]
      exact hS0cond
    have hS1out : S₁ .output = [] := by
      change setWork (setWork (setWork S₀ .cellCount []) .witCount [])
        .failed (S₀ (.work .failed)) .output = []
      rw [setWork_output, setWork_output, setWork_output]
      exact hS0out
    have hS1failEmpty : S₁ (.work .failed) = [] := by
      change setWork (setWork (setWork S₀ .cellCount []) .witCount [])
        .failed (S₀ (.work .failed)) (.work .failed) = []
      rw [setWork_self]
      change S₀ (.work .failed) = []
      change setWork P .expectedScratch (unary b.cells.length) (.work .failed) = []
      rw [setWork_of_ne (by decide : Slot.expectedScratch ≠ Slot.failed)]
      rfl
    rcases checkShape_summary b mines S₁ hSetup with
      ⟨S₂, hshapeWithin, hshapeFailIff, hshapeOut, hshapeCond, hfreshOn⟩
    by_cases hRect : b.cells.length = b.rows * b.cols
    · have hFail2Empty : S₂ (.work .failed) = [] := hshapeFailIff.2 hRect
      have hfresh2 : FreshInv b mines S₂ := hfreshOn hFail2Empty
      have hlenMines : mines.length = b.rows * b.cols := by omega
      rcases traverseBoard_summary b mines S₂ hRect hlenMines hfresh2 with
        ⟨S₃, htraverseWithin, _, _, _, htravOut, hclean3, _, hfail3⟩
      have htraverseWithin' : Within traverseBoard S₂ S₃ (traverseBudget b mines) :=
        by simpa [traverseBudget] using htraverseWithin
      rcases htraverseWithin' with ⟨nT, hTravRun, hnT⟩
      have hTravRun' : traverseBoard.Exits (setWork S₂ .condition []) nT S₃ := by
        have hU : setWork S₂ .condition [] = S₂ :=
          setWork_same S₂ .condition [] hshapeCond
        simpa [hU] using hTravRun
      have hInnerIf : Within (ifNonempty .failed vSkip traverseBoard) S₂ S₃
          (traverseBudget b mines + 2) :=
        within_ifNonempty_false (src := .failed) (r₁ := vSkip)
          (r₂ := traverseBoard) (S := S₂) (S' := S₃) (n := nT)
          (B := traverseBudget b mines) hFail2Empty hshapeCond hTravRun' hnT
      have hContinue : Within continueAfterLengths S₁ S₃
          (shapeBudget b + (traverseBudget b mines + 2)) := by
        have h : Within (seq checkShape (ifNonempty .failed vSkip traverseBoard))
            S₁ S₃ (shapeBudget b + (traverseBudget b mines + 2)) :=
          within_seq hshapeWithin hInnerIf
        simpa [continueAfterLengths] using h
      rcases hContinue with ⟨nC, hrunC, hnC⟩
      have hOuter : Within (ifNonempty .failed vSkip continueAfterLengths) S₁ S₃
          (2 + (shapeBudget b + (traverseBudget b mines + 2))) :=
        by
        simpa [Nat.add_comm] using
          (within_ifNonempty_false (src := .failed) (r₁ := vSkip)
            (r₂ := continueAfterLengths) (S := S₁) (S' := S₃) (n := nC)
            (B := shapeBudget b + (traverseBudget b mines + 2))
            hS1failEmpty hS1cond
            (by
              have hU : setWork S₁ .condition [] = S₁ :=
                setWork_same S₁ .condition [] hS1cond
              simpa [hU] using hrunC) hnC)
      have hPrefix : Within
          (seq (seq (seq parseBoardAndWitness saveCellCount)
            (compareCounts .cellCount .witCount))
            (ifNonempty .failed vSkip continueAfterLengths))
          (emptyVerifierStacks input) S₃
          ((parseCost b mines + (4 * b.cells.length + 2) +
            (5 * b.cells.length + 4)) +
            (2 + (shapeBudget b + (traverseBudget b mines + 2)))) :=
        within_seq hcmpW hOuter
      have hS3out : S₃ .output = [] := by
        have h := htravOut.trans hshapeOut
        rw [h, hS1out]
      have hS3cond : S₃ (.work .condition) = [] := lookupClean_condition hclean3
      have hverifyIff :
          MinesweeperSemantic.verify (b, mines) = true ↔
            PrefixValid b mines b.cells.length := by
        rw [MinesweeperSemantic.verify_eq_true_iff_assignment]
        constructor
        · rintro ⟨_, hassign⟩ idx hidx
          exact (MinesweeperSemantic.cellChecksOut_eq_true_iff b mines idx hidx).2
            (hassign.2 idx hidx)
        · intro hpref
          refine ⟨hRect, hLenEq.symm, ?_⟩
          intro idx hidx
          exact (MinesweeperSemantic.cellChecksOut_eq_true_iff b mines idx hidx).1
            (hpref idx hidx)
      by_cases hpref : PrefixValid b mines b.cells.length
      · have hFail3 : S₃ (.work .failed) = [] := hfail3.2 hpref
        have hem := emitResult_exits_empty S₃ hFail3 hS3cond hS3out
        let Sfin := Function.update S₃ Stack.output [true]
        have hAll : Within verifyRoutine (emptyVerifierStacks input) Sfin
            (verifyBudget b mines) := by
          have hseq := within_seq hPrefix (within_of_exits hem le_rfl)
          have hseq' : Within verifyRoutine (emptyVerifierStacks input) Sfin
              (((parseCost b mines + (4 * b.cells.length + 2) +
                (5 * b.cells.length + 4)) +
                (2 + (shapeBudget b + (traverseBudget b mines + 2)))) + 3) := by
            simpa [verifyRoutine] using hseq
          exact within_mono hseq' (by unfold verifyBudget; omega)
        rcases hAll with ⟨n, hrun, hn⟩
        refine ⟨n, Sfin, by simpa [input] using hrun, hn, ?_⟩
        simp [Sfin, hverifyIff.2 hpref]
      · have hFail3 : S₃ (.work .failed) ≠ [] := fun h => hpref (hfail3.1 h)
        have hem := emitResult_exits_nonempty S₃ hFail3 hS3cond hS3out
        let Sfin := Function.update S₃ Stack.output [false]
        have hverifyFalse : MinesweeperSemantic.verify (b, mines) ≠ true :=
          fun hv => hpref (hverifyIff.1 hv)
        have hverifyEq : MinesweeperSemantic.verify (b, mines) = false := by
          cases hv : MinesweeperSemantic.verify (b, mines) with
          | false => rfl
          | true => exact (hverifyFalse hv).elim
        have hAll : Within verifyRoutine (emptyVerifierStacks input) Sfin
            (verifyBudget b mines) := by
          have hseq := within_seq hPrefix (within_of_exits hem le_rfl)
          have hseq' : Within verifyRoutine (emptyVerifierStacks input) Sfin
              (((parseCost b mines + (4 * b.cells.length + 2) +
                (5 * b.cells.length + 4)) +
                (2 + (shapeBudget b + (traverseBudget b mines + 2)))) + 3) := by
            simpa [verifyRoutine] using hseq
          exact within_mono hseq' (by unfold verifyBudget; omega)
        rcases hAll with ⟨n, hrun, hn⟩
        refine ⟨n, Sfin, by simpa [input] using hrun, hn, ?_⟩
        simp [Sfin, hverifyEq]
    · have hFail2Nonempty : S₂ (.work .failed) ≠ [] :=
        fun h => hRect (hshapeFailIff.1 h)
      have hInnerIf' : Within (ifNonempty .failed vSkip traverseBoard) S₂ S₂ 3 := by
        rcases (within_ifNonempty_true (src := .failed) (r₁ := vSkip)
          (r₂ := traverseBoard) (S := S₂) (S' := S₂) (n := 1) (B := 1)
          hFail2Nonempty hshapeCond
          (by
            have hU : setWork S₂ .condition [] = S₂ :=
              setWork_same S₂ .condition [] hshapeCond
            have hskip := vSkip_exits (setWork S₂ .condition [])
            simpa [hU] using hskip) le_rfl) with ⟨n, hrun, hn⟩
        exact ⟨n, hrun, by omega⟩
      have hContinue : Within continueAfterLengths S₁ S₂ (shapeBudget b + 3) := by
        have h : Within (seq checkShape (ifNonempty .failed vSkip traverseBoard))
            S₁ S₂ (shapeBudget b + 3) :=
          within_seq hshapeWithin hInnerIf'
        simpa [continueAfterLengths] using h
      have hOuter : Within (ifNonempty .failed vSkip continueAfterLengths) S₁ S₂
          (2 + (shapeBudget b + 3)) := by
        rcases hContinue with ⟨nC, hrunC, hnC⟩
        have hU : setWork S₁ .condition [] = S₁ :=
          setWork_same S₁ .condition [] hS1cond
        have hC' : continueAfterLengths.Exits (setWork S₁ .condition []) nC S₂ := by
          simpa [hU] using hrunC
        simpa [Nat.add_comm] using
          (within_ifNonempty_false (src := .failed) (r₁ := vSkip)
            (r₂ := continueAfterLengths) (S := S₁) (S' := S₂) (n := nC)
            (B := shapeBudget b + 3) hS1failEmpty hS1cond hC' hnC)
      have hPrefix : Within
          (seq (seq (seq parseBoardAndWitness saveCellCount)
            (compareCounts .cellCount .witCount))
            (ifNonempty .failed vSkip continueAfterLengths))
          (emptyVerifierStacks input) S₂
          ((parseCost b mines + (4 * b.cells.length + 2) +
            (5 * b.cells.length + 4)) +
            (2 + (shapeBudget b + 3))) :=
        within_seq hcmpW hOuter
      have hS2out : S₂ .output = [] := hshapeOut.trans hS1out
      have hem := emitResult_exits_nonempty S₂ hFail2Nonempty hshapeCond hS2out
      let Sfin := Function.update S₂ Stack.output [false]
      have hverifyFalse : MinesweeperSemantic.verify (b, mines) ≠ true := by
        intro hv
        exact hRect ((MinesweeperSemantic.verify_eq_true_iff_assignment b mines).1 hv).1
      have hverifyEq : MinesweeperSemantic.verify (b, mines) = false := by
        cases hv : MinesweeperSemantic.verify (b, mines) with
        | false => rfl
        | true => exact (hverifyFalse hv).elim
      have hAll : Within verifyRoutine (emptyVerifierStacks input) Sfin
          (verifyBudget b mines) := by
        have hseq := within_seq hPrefix (within_of_exits hem le_rfl)
        have hseq' : Within verifyRoutine (emptyVerifierStacks input) Sfin
            (((parseCost b mines + (4 * b.cells.length + 2) +
              (5 * b.cells.length + 4)) +
              (2 + (shapeBudget b + 3))) + 3) := by
          simpa [verifyRoutine] using hseq
        exact within_mono hseq' (by unfold verifyBudget; omega)
      rcases hAll with ⟨n, hrun, hn⟩
      refine ⟨n, Sfin, by simpa [input] using hrun, hn, ?_⟩
      simp [Sfin, hverifyEq]
  · have hverifyFalse : MinesweeperSemantic.verify (b, mines) ≠ true := by
      intro hv
      rcases (MinesweeperSemantic.verify_eq_true_iff_assignment b mines).1 hv with
        ⟨_, hassign⟩
      exact hLenEq hassign.1.symm
    have hverifyEq : MinesweeperSemantic.verify (b, mines) = false := by
      cases hv : MinesweeperSemantic.verify (b, mines) with
      | false => rfl
      | true => exact (hverifyFalse hv).elim
    by_cases hlt : b.cells.length < mines.length
    · have hcmp := compareCounts_exits_right_longer .cellCount .witCount
        b.cells.length mines.length S₀ hS0cell hS0wit hS0cond hlt
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases hcmp with ⟨S₁, hcmpRun, hS₁Eq⟩
      have hFail1 : S₁ (.work .failed) ≠ [] := by
        rw [hS₁Eq]
        simp [setWork3, setWork]
      have hS1cond : S₁ (.work .condition) = [] := by
        rw [hS₁Eq]
        simp [setWork3, setWork, hS0cond]
      have hS1out : S₁ .output = [] := by
        rw [hS₁Eq]
        simp [setWork3, setWork, hS0out]
      have hcmpW : Within
          (seq (seq parseBoardAndWitness saveCellCount)
            (compareCounts .cellCount .witCount))
          (emptyVerifierStacks input) S₁
          (parseCost b mines + (4 * b.cells.length + 2) +
            (5 * b.cells.length + 4)) :=
        within_seq hPre (within_of_exits hcmpRun le_rfl)
      have hOuter' : Within (ifNonempty .failed vSkip continueAfterLengths) S₁ S₁ 3 := by
        rcases (within_ifNonempty_true (src := .failed) (r₁ := vSkip)
          (r₂ := continueAfterLengths) (S := S₁) (S' := S₁) (n := 1) (B := 1)
          hFail1 hS1cond
          (by
            have hU : setWork S₁ .condition [] = S₁ :=
              setWork_same S₁ .condition [] hS1cond
            have hskip := vSkip_exits (setWork S₁ .condition [])
            simpa [hU] using hskip) le_rfl) with ⟨n, hrun, hn⟩
        exact ⟨n, hrun, by omega⟩
      have hPrefix := within_seq hcmpW hOuter'
      have hem := emitResult_exits_nonempty S₁ hFail1 hS1cond hS1out
      let Sfin := Function.update S₁ Stack.output [false]
      have hAll : Within verifyRoutine (emptyVerifierStacks input) Sfin
          (verifyBudget b mines) := by
        have hseq := within_seq hPrefix (within_of_exits hem le_rfl)
        have hseq' : Within verifyRoutine (emptyVerifierStacks input) Sfin
            ((parseCost b mines + (4 * b.cells.length + 2) +
              (5 * b.cells.length + 4) + 3) + 3) := by
          simpa [verifyRoutine] using hseq
        exact within_mono hseq' (by unfold verifyBudget; omega)
      rcases hAll with ⟨n, hrun, hn⟩
      refine ⟨n, Sfin, by simpa [input] using hrun, hn, ?_⟩
      simp [Sfin, hverifyEq]
    · have hlen : mines.length ≤ b.cells.length := by omega
      have hcmp := compareCounts_exits_left_longer .cellCount .witCount
        b.cells.length mines.length S₀ hS0cell hS0wit hS0cond hlen
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let S₁ := setWork (setWork (setWork S₀ .cellCount []) .witCount [])
        .failed (unary (b.cells.length - mines.length) ++ S₀ (.work .failed))
      have hcmpRun : (compareCounts .cellCount .witCount).Exits S₀
          (5 * b.cells.length + 4) S₁ := hcmp
      have hFail1 : S₁ (.work .failed) ≠ [] := by
        intro h
        have hlen0 := congrArg List.length h
        simp [S₁, setWork, parsedStacks, unary] at hlen0
        omega
      have hS1cond : S₁ (.work .condition) = [] := by
        change setWork (setWork (setWork S₀ .cellCount []) .witCount [])
          .failed (unary (b.cells.length - mines.length) ++ S₀ (.work .failed))
          (.work .condition) = []
        rw [setWork_of_ne (by decide : Slot.failed ≠ Slot.condition),
          setWork_of_ne (by decide : Slot.witCount ≠ Slot.condition),
          setWork_of_ne (by decide : Slot.cellCount ≠ Slot.condition)]
        exact hS0cond
      have hS1out : S₁ .output = [] := by
        change setWork (setWork (setWork S₀ .cellCount []) .witCount [])
          .failed (unary (b.cells.length - mines.length) ++ S₀ (.work .failed))
          .output = []
        rw [setWork_output, setWork_output, setWork_output]
        exact hS0out
      have hcmpW : Within
          (seq (seq parseBoardAndWitness saveCellCount)
            (compareCounts .cellCount .witCount))
          (emptyVerifierStacks input) S₁
          (parseCost b mines + (4 * b.cells.length + 2) +
            (5 * b.cells.length + 4)) :=
        within_seq hPre (within_of_exits hcmpRun le_rfl)
      have hOuter' : Within (ifNonempty .failed vSkip continueAfterLengths) S₁ S₁ 3 := by
        rcases (within_ifNonempty_true (src := .failed) (r₁ := vSkip)
          (r₂ := continueAfterLengths) (S := S₁) (S' := S₁) (n := 1) (B := 1)
          hFail1 hS1cond
          (by
            have hU : setWork S₁ .condition [] = S₁ :=
              setWork_same S₁ .condition [] hS1cond
            have hskip := vSkip_exits (setWork S₁ .condition [])
            simpa [hU] using hskip) le_rfl) with ⟨n, hrun, hn⟩
        exact ⟨n, hrun, by omega⟩
      have hPrefix := within_seq hcmpW hOuter'
      have hem := emitResult_exits_nonempty S₁ hFail1 hS1cond hS1out
      let Sfin := Function.update S₁ Stack.output [false]
      have hAll : Within verifyRoutine (emptyVerifierStacks input) Sfin
          (verifyBudget b mines) := by
        have hseq := within_seq hPrefix (within_of_exits hem le_rfl)
        have hseq' : Within verifyRoutine (emptyVerifierStacks input) Sfin
            ((parseCost b mines + (4 * b.cells.length + 2) +
              (5 * b.cells.length + 4) + 3) + 3) := by
          simpa [verifyRoutine] using hseq
        exact within_mono hseq' (by unfold verifyBudget; omega)
      rcases hAll with ⟨n, hrun, hn⟩
      refine ⟨n, Sfin, by simpa [input] using hrun, hn, ?_⟩
      simp [Sfin, hverifyEq]

def allSlots : List Slot :=
  [.tokens, .tokensRev, .tokenScratch, .witness, .witnessRev, .witnessScratch,
   .bitTemp, .rows, .rowsRemaining, .cols, .colsRemaining, .cellCount, .witCount,
   .rowIndex, .colIndex, .index, .aboveIndex, .belowIndex, .previousIndex,
   .abovePrevious, .belowPrevious, .expectedCells, .expectedScratch, .tempCount,
   .tempCount2, .tempCount3, .scratch, .sum, .clue, .failed, .condition]

theorem allSlots_complete (s : Slot) : s ∈ allSlots := by
  cases s <;> simp [allSlots]

def slotLengthSum (slots : List Slot) (S : VStacks) : ℕ :=
  (slots.map fun s => (S (.work s)).length).sum

theorem slotLengthSum_setWork_empty_le (slots : List Slot) (S : VStacks) (s : Slot) :
    slotLengthSum slots (setWork S s []) ≤ slotLengthSum slots S := by
  unfold slotLengthSum
  apply List.sum_le_sum
  intro t _
  by_cases hts : t = s
  · subst hts
    simp [setWork]
  · rw [setWork_of_ne (fun h : s = t => hts h.symm)]

def drainSlots : List Slot → VRoutine
  | [] => vSkip
  | s :: ss => seq (drainWork s) (drainSlots ss)

theorem drainSlots_exits (slots : List Slot) (S : VStacks) :
    ∃ n S', (drainSlots slots).Exits S n S' ∧
      n ≤ 1 + slots.length + 2 * slotLengthSum slots S ∧
      (∀ s ∈ slots, S' (.work s) = []) ∧
      S' .output = S .output ∧
      S' .input = S .input ∧
      (∀ t, t ∉ slots → S' (.work t) = S (.work t)) := by
  induction slots generalizing S with
  | nil =>
      refine ⟨1, S, ?_, ?_, ?_, rfl, rfl, ?_⟩
      · simpa [drainSlots] using vSkip_exits S
      · simp [slotLengthSum]
      · simp
      · simp
  | cons s ss ih =>
      let S₁ := setWork S s []
      have hdrain : (drainWork s).Exits S (2 * (S (.work s)).length + 1) S₁ :=
        drainWork_exits s S
      rcases ih S₁ with ⟨n₂, S₂, hrun₂, hbound₂, hclear₂, hout₂, hin₂, hother₂⟩
      have hsumLe : slotLengthSum ss S₁ ≤ slotLengthSum ss S :=
        slotLengthSum_setWork_empty_le ss S s
      have hsumCons : slotLengthSum (s :: ss) S =
          (S (.work s)).length + slotLengthSum ss S := by
        simp [slotLengthSum]
      have hbound : (2 * (S (.work s)).length + 1) + n₂ ≤
          1 + (ss.length + 1) + 2 * slotLengthSum (s :: ss) S := by
        rw [hsumCons]
        omega
      have hrun := seq_exits _ _ hdrain hrun₂
      refine ⟨(2 * (S (.work s)).length + 1) + n₂, S₂, ?_, by simpa [Nat.add_assoc] using hbound, ?_,
        hout₂.trans (setWork_output S s []), hin₂.trans (setWork_input S s []), ?_⟩
      · simpa [drainSlots] using hrun
      · intro t ht
        rcases List.mem_cons.mp ht with hts | htss
        · subst t
          by_cases hs : s ∈ ss
          · exact hclear₂ s hs
          · rw [hother₂ s hs]
            simp [S₁, setWork]
        · exact hclear₂ t htss
      · intro t ht
        have htne : t ≠ s := fun h => ht (by simp [h])
        have htss : t ∉ ss := fun h => ht (List.mem_cons_of_mem s h)
        rw [hother₂ t htss]
        change setWork S s [] (.work t) = S (.work t)
        rw [setWork_of_ne (fun h : s = t => htne h.symm)]

def clearWorkspace : VRoutine := drainSlots allSlots

theorem clearWorkspace_exits (S : VStacks) :
    ∃ n S', clearWorkspace.Exits S n S' ∧
      n ≤ 1 + allSlots.length + 2 * slotLengthSum allSlots S ∧
      (∀ s : Slot, S' (.work s) = []) ∧
      S' .output = S .output ∧
      S' .input = S .input := by
  rcases drainSlots_exits allSlots S with ⟨n, S', hrun, hbound, hclear, hout, hin, _⟩
  exact ⟨n, S', hrun, hbound, fun s => hclear s (allSlots_complete s), hout, hin⟩

def clearInput : VRoutine := drain Stack.input

theorem clearInput_exits (S : VStacks) :
    clearInput.Exits S (2 * (S Stack.input).length + 1)
      (Function.update S Stack.input []) := by
  simpa [clearInput] using drain_exits Stack.input S

def verifyMachineRoutine : VRoutine :=
  seq verifyRoutine (seq clearInput clearWorkspace)

theorem pair_encoding_length (b : Board) (mines : List Bool) :
    ((PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines)).length =
      b.rows + b.cols + b.cells.length + mines.length + 2 := by
  rw [verifier_input_eq]
  simp [List.length_append, List.length_map]
  omega

theorem verifyBudget_le_poly (b : Board) (mines : List Bool) :
    verifyBudget b mines ≤
      let L := ((PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding).encode (b, mines)).length
      1000000000 * L ^ 4 := by
  let L := ((PairEncoding.finEncoding Board.finEncoding
    EncodedLanguage.certificateEncoding).encode (b, mines)).length
  change verifyBudget b mines ≤ 1000000000 * L ^ 4
  have hL : L = b.rows + b.cols + b.cells.length + mines.length + 2 :=
    pair_encoding_length b mines
  have hL2 : 2 ≤ L := by omega
  have hR : b.rows ≤ L := by omega
  have hC : b.cols ≤ L := by omega
  have hX : b.cells.length ≤ L := by omega
  have hY : mines.length ≤ L := by omega
  have hRC : b.rows * b.cols ≤ L ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hR hC
  have hLleSq : L ≤ L ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_right L (by omega : 1 ≤ L)
  have hLsqGe4 : 4 ≤ L ^ 2 := by
    rw [pow_two]
    have h := Nat.mul_le_mul hL2 hL2
    norm_num at h
    exact h
  have hpow24 : L ^ 2 ≤ L ^ 4 :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 4)
  have hLle4 : L ≤ L ^ 4 := hLleSq.trans hpow24
  have hL4pos : 1 ≤ L ^ 4 := by omega
  have hW : workScale b mines ≤ 10 * L ^ 2 := by
    unfold workScale
    omega
  have hrow : rowBudget b mines ≤ 200000000 * L ^ 3 := by
    have hcoef : 5000000 * b.cols + 10000100 ≤ 20000000 * L := by omega
    have hmul1 : (5000000 * b.cols + 10000100) * workScale b mines ≤
        (20000000 * L) * workScale b mines :=
      Nat.mul_le_mul_right _ hcoef
    have hmul2 : (20000000 * L) * workScale b mines ≤
        (20000000 * L) * (10 * L ^ 2) :=
      Nat.mul_le_mul_left _ hW
    have heq : rowBudget b mines =
        (5000000 * b.cols + 10000100) * workScale b mines := by
      unfold rowBudget
      ring
    calc
      rowBudget b mines = (5000000 * b.cols + 10000100) * workScale b mines := heq
      _ ≤ (20000000 * L) * workScale b mines := hmul1
      _ ≤ (20000000 * L) * (10 * L ^ 2) := hmul2
      _ = 200000000 * L ^ 3 := by ring
  have htrav : traverseBudget b mines ≤ 300000000 * L ^ 4 := by
    have hRrow : b.rows * rowBudget b mines ≤ 200000000 * L ^ 4 := by
      calc
        b.rows * rowBudget b mines ≤ L * (200000000 * L ^ 3) :=
          Nat.mul_le_mul hR hrow
        _ = 200000000 * L ^ 4 := by ring
    unfold traverseBudget
    omega
  have hshape : shapeBudget b ≤ 50 * L ^ 2 := by
    have hcoef10 : 10 * b.cols + 7 ≤ 10 * L + 7 := by omega
    have hR10 : b.rows * (10 * b.cols + 7) ≤ 10 * L ^ 2 + 7 * L := by
      calc
        b.rows * (10 * b.cols + 7) ≤ L * (10 * L + 7) :=
          Nat.mul_le_mul hR hcoef10
        _ = 10 * L ^ 2 + 7 * L := by ring
    unfold shapeBudget
    omega
  have hPS : parseCost b mines + (4 * b.cells.length + 2) +
      (5 * b.cells.length + 4) ≤ 100 * L ^ 2 := by
    dsimp only [parseCost]
    omega
  have hPS4 : parseCost b mines + (4 * b.cells.length + 2) +
      (5 * b.cells.length + 4) ≤ 100 * L ^ 4 :=
    hPS.trans (Nat.mul_le_mul_left 100 hpow24)
  have hshape4 : shapeBudget b ≤ 50 * L ^ 4 :=
    hshape.trans (Nat.mul_le_mul_left 50 hpow24)
  have hmid :
      parseCost b mines + (4 * b.cells.length + 2) +
          (5 * b.cells.length + 4) +
        (2 + (shapeBudget b + (3 + traverseBudget b mines))) + 3 ≤
      100 * L ^ 4 + (2 + (50 * L ^ 4 + (3 + 300000000 * L ^ 4))) + 3 := by
    omega
  have hfin :
      100 * L ^ 4 + (2 + (50 * L ^ 4 + (3 + 300000000 * L ^ 4))) + 3 ≤
        1000000000 * L ^ 4 := by
    omega
  unfold verifyBudget
  exact hmid.trans hfin

noncomputable def routinePushBound (r : VRoutine) : ℕ :=
  let : Fintype r.Λ := r.ΛFin
  Finset.univ.sup fun label => MachineRuntime.stmtPushBound (r.program label)

theorem stmtPushBound_le_routinePushBound (r : VRoutine) (label : r.Λ) :
    MachineRuntime.stmtPushBound (r.program label) ≤ routinePushBound r := by
  let : Fintype r.Λ := r.ΛFin
  exact Finset.le_sup (f := fun current =>
      MachineRuntime.stmtPushBound (r.program current)) (Finset.mem_univ label)

theorem routine_step_stack_length_le (r : VRoutine)
    (cfg next : Turing.TM2.Cfg Alphabet r.Λ r.σ) (target : Stack)
    (hstep : Turing.TM2.step r.program cfg = some next) :
    (next.stk target).length ≤
      (cfg.stk target).length + routinePushBound r := by
  cases cfg with
  | mk label state contents =>
      cases label with
      | none => simp [Turing.TM2.step] at hstep
      | some label =>
          simp only [Turing.TM2.step] at hstep
          injection hstep with hnext
          subst hnext
          exact (MachineRuntime.stepAux_stack_length_le
              (r.program label) state contents target).trans
            (Nat.add_le_add_left
              (stmtPushBound_le_routinePushBound r label) _)

private theorem routine_iterate_bind_none {α : Type} (step : α → Option α)
    (steps : ℕ) :
    (flip Option.bind step)^[steps] none = none := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply]
      exact ih

theorem routine_run_stack_length_le (r : VRoutine) (steps : ℕ)
    (cfg finalCfg : Turing.TM2.Cfg Alphabet r.Λ r.σ) (target : Stack)
    (hrun :
      (flip Option.bind (Turing.TM2.step r.program))^[steps]
        (some cfg) = some finalCfg) :
    (finalCfg.stk target).length ≤
      (cfg.stk target).length + steps * routinePushBound r := by
  induction steps generalizing cfg with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
      subst finalCfg
      simp
  | succ steps ih =>
      rw [Function.iterate_succ_apply] at hrun
      change
        (flip Option.bind (Turing.TM2.step r.program))^[steps]
          (Turing.TM2.step r.program cfg) = some finalCfg at hrun
      cases hstep : Turing.TM2.step r.program cfg with
      | none =>
          rw [hstep, routine_iterate_bind_none] at hrun
          contradiction
      | some next =>
          rw [hstep] at hrun
          calc
            (finalCfg.stk target).length
                ≤ (next.stk target).length +
                    steps * routinePushBound r := ih next hrun
            _ ≤ ((cfg.stk target).length + routinePushBound r) +
                    steps * routinePushBound r :=
              Nat.add_le_add_right
                (routine_step_stack_length_le r cfg next target hstep) _
            _ = (cfg.stk target).length +
                    (Nat.succ steps) * routinePushBound r := by
              rw [Nat.succ_mul]
              omega

theorem routine_exits_stack_length_le (r : VRoutine) (S S' : VStacks)
    (n : ℕ) (h : r.Exits S n S') (target : Stack) :
    (S' target).length ≤
      (S target).length + n * routinePushBound r := by
  rcases h with ⟨v', hrun⟩
  exact routine_run_stack_length_le r n
    ⟨some r.entry, r.init, S⟩ ⟨none, v', S'⟩ target hrun

theorem slotLengthSum_le (slots : List Slot) (S : VStacks) (m : ℕ)
    (h : ∀ s ∈ slots, (S (.work s)).length ≤ m) :
    slotLengthSum slots S ≤ slots.length * m := by
  unfold slotLengthSum
  calc
    (slots.map fun s => (S (.work s)).length).sum
        ≤ (slots.map fun _ => m).sum := by
          apply List.sum_le_sum
          intro s hs
          exact h s hs
    _ = slots.length * m := by simp

theorem verifyRoutine_exits_bounded (b : Board) (mines : List Bool) :
    ∃ n Sfin,
      verifyRoutine.Exits
        (emptyVerifierStacks
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)))
        n Sfin ∧
      n ≤ verifyBudget b mines ∧
      Sfin .output = [MinesweeperSemantic.verify (b, mines)] ∧
      (∀ s : Slot, (Sfin (.work s)).length ≤
        n * routinePushBound verifyRoutine) ∧
      (Sfin .input).length ≤
        ((PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding).encode (b, mines)).length +
          n * routinePushBound verifyRoutine := by
  rcases verifyRoutine_exits b mines with ⟨n, Sfin, hrun, hn, hout⟩
  refine ⟨n, Sfin, hrun, hn, hout, ?_, ?_⟩
  · intro s
    have h := routine_exits_stack_length_le verifyRoutine _ _ n hrun (.work s)
    simpa [emptyVerifierStacks] using h
  · have h := routine_exits_stack_length_le verifyRoutine _ _ n hrun .input
    simpa [emptyVerifierStacks] using h

def finalVerifierStacks (answer : Bool) : VStacks
  | .output => [answer]
  | _ => []

theorem initList_verifyMachine_eq (input : List (Sum Token Bool)) :
    (Turing.initList
      (Routines.toMachine verifyMachineRoutine Stack.input Stack.output) input).stk =
        emptyVerifierStacks input := by
  funext k
  cases k <;> simp [Turing.initList, Routines.toMachine, emptyVerifierStacks]

theorem haltList_verifyMachine_eq (answer : Bool) :
    (Turing.haltList
      (Routines.toMachine verifyMachineRoutine Stack.input Stack.output) [answer]).stk =
        finalVerifierStacks answer := by
  funext k
  cases k <;> simp [Turing.haltList, Routines.toMachine, finalVerifierStacks]

noncomputable def verifyInputAlphabet :
    Alphabet Stack.input ≃
      (PairEncoding.finEncoding Board.finEncoding
        EncodedLanguage.certificateEncoding).Γ :=
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def verifyOutputAlphabet :
    Alphabet Stack.output ≃ boolEncoding.Γ :=
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem verifyMachineRoutine_exits_bounded (b : Board) (mines : List Bool) :
    ∃ T,
      verifyMachineRoutine.Exits
        (emptyVerifierStacks
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)))
        T
        (finalVerifierStacks (MinesweeperSemantic.verify (b, mines))) ∧
      T ≤
        (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)).length ^ 5 := by
  let input :=
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines)
  let L := input.length
  let R := routinePushBound verifyRoutine
  let answer := MinesweeperSemantic.verify (b, mines)
  rcases verifyRoutine_exits_bounded b mines with
    ⟨n, S₁, hrun, hnBudget, hout, hwork, hinput⟩
  let S₂ := Function.update S₁ Stack.input []
  have hI : clearInput.Exits S₁ (2 * (S₁ Stack.input).length + 1) S₂ :=
    clearInput_exits S₁
  rcases clearWorkspace_exits S₂ with
    ⟨nW, S₃, hW, hWbound, hWclear, hWout, hWin⟩
  let T := n + ((2 * (S₁ Stack.input).length + 1) + nW)
  have hseq : verifyMachineRoutine.Exits
      (emptyVerifierStacks input) T S₃ := by
    have h2 : (seq clearInput clearWorkspace).Exits S₁
        ((2 * (S₁ Stack.input).length + 1) + nW) S₃ :=
      seq_exits _ _ hI hW
    have h1 := seq_exits verifyRoutine (seq clearInput clearWorkspace) hrun h2
    simpa [verifyMachineRoutine, T, input] using h1
  have hS₂in : S₂ .input = [] := by simp [S₂]
  have hS₂out : S₂ .output = [answer] := by
    change Function.update S₁ Stack.input [] Stack.output = [answer]
    rw [Function.update_of_ne (by decide : Stack.output ≠ Stack.input)]
    exact hout
  have hS₃in : S₃ .input = [] := hWin.trans hS₂in
  have hS₃out : S₃ .output = [answer] := hWout.trans hS₂out
  have hFinal : S₃ = finalVerifierStacks answer := by
    funext k
    cases k with
    | input => simpa [finalVerifierStacks] using hS₃in
    | output => simpa [finalVerifierStacks] using hS₃out
    | work s => simpa [finalVerifierStacks] using hWclear s
  have hsum : slotLengthSum allSlots S₂ ≤ 31 * (n * R) := by
    have hraw := slotLengthSum_le allSlots S₂ (n * R) (by
      intro s _hs
      have hsame : S₂ (.work s) = S₁ (.work s) := by
        change Function.update S₁ Stack.input [] (.work s) = S₁ (.work s)
        exact Function.update_of_ne
          (f := S₁) (a := Stack.work s) (a' := Stack.input)
          (by intro h; cases h) []
      rw [hsame]
      exact hwork s)
    simpa [allSlots] using hraw
  have h2sum : 2 * slotLengthSum allSlots S₂ ≤ 62 * (n * R) := by
    calc
      2 * slotLengthSum allSlots S₂
          ≤ 2 * (31 * (n * R)) := Nat.mul_le_mul_left 2 hsum
      _ = 62 * (n * R) := by ring
  have hWle : nW ≤ 32 + 62 * (n * R) := by
    have hlen : allSlots.length = 31 := by decide
    have hrhs :
        1 + allSlots.length + 2 * slotLengthSum allSlots S₂ ≤
          32 + 62 * (n * R) := by
      rw [hlen]
      calc
        1 + 31 + 2 * slotLengthSum allSlots S₂
            ≤ 1 + 31 + 62 * (n * R) := Nat.add_le_add_left h2sum (1 + 31)
        _ = 32 + 62 * (n * R) := by ring
    exact hWbound.trans hrhs
  have hmul2 : 2 * (S₁ .input).length ≤ 2 * (L + n * R) :=
    Nat.mul_le_mul_left 2 hinput
  have hIle :
      2 * (S₁ .input).length + 1 ≤ 2 * L + 2 * (n * R) + 1 := by
    calc
      2 * (S₁ .input).length + 1 ≤ 2 * (L + n * R) + 1 :=
        Nat.add_le_add_right hmul2 1
      _ = 2 * L + 2 * (n * R) + 1 := by ring
  have hTle :
      T ≤ 2 * L + 33 + n * (1 + 64 * R) := by
    calc
      T = n + ((2 * (S₁ .input).length + 1) + nW) := rfl
      _ ≤ n + ((2 * L + 2 * (n * R) + 1) +
            (32 + 62 * (n * R))) :=
        Nat.add_le_add_left (Nat.add_le_add hIle hWle) n
      _ = 2 * L + 33 + n * (1 + 64 * R) := by ring
  have hL2 : 2 ≤ L := by
    have := pair_encoding_length b mines
    simp [L, input]
    omega
  have hL4le5 : L ^ 4 ≤ L ^ 5 :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 4 ≤ 5)
  have hLle2 : L ≤ L ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_right L (by omega : 1 ≤ L)
  have hL2le4 : L ^ 2 ≤ L ^ 4 :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 4)
  have hLle5 : L ≤ L ^ 5 := hLle2.trans (hL2le4.trans hL4le5)
  have h1le5 : 1 ≤ L ^ 5 := by
    have hpos : 0 < L ^ 5 := pow_pos (by omega : 0 < L) 5
    omega
  have hlin : 2 * L + 33 ≤ 35 * L ^ 5 := by
    have h2L : 2 * L ≤ 2 * L ^ 5 := Nat.mul_le_mul_left 2 hLle5
    have h33 : 33 ≤ 33 * L ^ 5 := by
      calc
        33 = 33 * 1 := by ring
        _ ≤ 33 * L ^ 5 := Nat.mul_le_mul_left 33 h1le5
    omega
  have hn5 : n ≤ 1000000000 * L ^ 5 :=
    hnBudget.trans (by
      have hB := verifyBudget_le_poly b mines
      simp only [input, L] at hB
      exact hB.trans (Nat.mul_le_mul_left 1000000000 hL4le5))
  have hnR :
      n * (1 + 64 * R) ≤ 1000000000 * (1 + 64 * R) * L ^ 5 := by
    calc
      n * (1 + 64 * R) ≤ (1000000000 * L ^ 5) * (1 + 64 * R) :=
        Nat.mul_le_mul_right (1 + 64 * R) hn5
      _ = 1000000000 * (1 + 64 * R) * L ^ 5 := by ring
  have hmain :
      (2 * L + 33) + n * (1 + 64 * R) ≤
        (1000000000 * (1 + 64 * R) + 35) * L ^ 5 := by
    calc
      (2 * L + 33) + n * (1 + 64 * R)
          ≤ 35 * L ^ 5 + 1000000000 * (1 + 64 * R) * L ^ 5 :=
        Nat.add_le_add hlin hnR
      _ = (1000000000 * (1 + 64 * R) + 35) * L ^ 5 := by ring
  have hcoef :
      1000000000 * (1 + 64 * R) + 35 ≤
        1000000000000 * (R + 1) + 1000 := by
    omega
  have hcoef' :
      (1000000000 * (1 + 64 * R) + 35) * L ^ 5 ≤
        (1000000000000 * (R + 1) + 1000) * L ^ 5 :=
    Nat.mul_le_mul_right (L ^ 5) hcoef
  refine ⟨T, by simpa [hFinal, input, answer] using hseq, ?_⟩
  calc
    T ≤ 2 * L + 33 + n * (1 + 64 * R) := hTle
    _ = (2 * L + 33) + n * (1 + 64 * R) := by ring
    _ ≤ (1000000000 * (1 + 64 * R) + 35) * L ^ 5 := hmain
    _ ≤ (1000000000000 * (R + 1) + 1000) * L ^ 5 := hcoef'
    _ = (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
          ((PairEncoding.finEncoding Board.finEncoding
            EncodedLanguage.certificateEncoding).encode (b, mines)).length ^ 5 := by
      simp [R, L, input]

structure VerifyMachineRunData (b : Board) (mines : List Bool) : Type where
  steps : ℕ
  eval_eq :
    (flip Option.bind
        (Routines.toMachine verifyMachineRoutine Stack.input Stack.output).step)^[steps]
      (some (Turing.initList
        (Routines.toMachine verifyMachineRoutine Stack.input Stack.output)
        ((PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding).encode (b, mines)))) =
    some (Turing.haltList
      (Routines.toMachine verifyMachineRoutine Stack.input Stack.output)
      [MinesweeperSemantic.verify (b, mines)])
  bound_le :
    steps ≤
      (1000000000000 * (routinePushBound verifyRoutine + 1) + 1000) *
        ((PairEncoding.finEncoding Board.finEncoding
          EncodedLanguage.certificateEncoding).encode (b, mines)).length ^ 5

theorem verifyMachine_run_nonempty (b : Board) (mines : List Bool) :
    Nonempty (VerifyMachineRunData b mines) := by
  let input :=
    (PairEncoding.finEncoding Board.finEncoding
      EncodedLanguage.certificateEncoding).encode (b, mines)
  let answer := MinesweeperSemantic.verify (b, mines)
  let hExists := verifyMachineRoutine_exits_bounded b mines
  let T := Classical.choose hExists
  have hSpec := Classical.choose_spec hExists
  have hExit := hSpec.1
  have hT := hSpec.2
  have hCanonical :
      verifyMachineRoutine.Exits
        (Turing.initList
          (Routines.toMachine verifyMachineRoutine Stack.input Stack.output) input).stk T
        (Turing.haltList
          (Routines.toMachine verifyMachineRoutine Stack.input Stack.output) [answer]).stk := by
    rw [initList_verifyMachine_eq, haltList_verifyMachine_eq]
    simpa [input, answer] using hExit
  let hTo := Routines.toMachine_outputsInTime verifyMachineRoutine
    Stack.input Stack.output input [answer] T (by
      exact hCanonical)
  have hToSteps : hTo.steps = T := rfl
  have hEval := hTo.evals_in_steps
  rw [hToSteps] at hEval
  refine ⟨{ steps := T, eval_eq := ?_, bound_le := hT }⟩
  simpa [input, answer] using hEval

end LeanNPHardness.MinesweeperVerifier
