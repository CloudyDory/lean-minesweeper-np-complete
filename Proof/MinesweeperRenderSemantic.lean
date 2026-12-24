import Proof.MinesweeperRotate

/-!
# Semantic correctness of the concrete Minesweeper renderer

This file connects the concrete `7 × 7` tiles and the coarse port framework.
It proves:

* every well-formed coarse tile orientation satisfies the expected local
  relation whenever its concrete `7 × 7` board is consistent, and conversely
  every admissible abstract port assignment has a consistent concrete lift;
* consistency of `renderGrid grid` is equivalent to satisfiability of the
  coarse grid constraints for every positive-size rectangular grid.
-/

namespace LeanNPHardness.MinesweeperRender

open MinesweeperStatement
open MinesweeperGrid

/-- Clockwise rotation of a boundary direction. -/
def rotateDirCW : Dir → Dir
  | .top => .right
  | .right => .bottom
  | .bottom => .left
  | .left => .top

/-- Counter-clockwise rotation of a boundary direction. -/
def rotateDirCCW : Dir → Dir
  | .top => .left
  | .right => .top
  | .bottom => .right
  | .left => .bottom

/-- Rotate a tuple of abstract port bits clockwise. -/
def rotatePortsCW (p : Ports) : Ports where
  top := p.left
  right := p.top
  bottom := p.right
  left := p.bottom

/-- Inverse (counter-clockwise) rotation of abstract port bits. -/
def rotatePortsCCW (p : Ports) : Ports where
  top := p.right
  right := p.bottom
  bottom := p.left
  left := p.top

@[simp] theorem rotatePortsCW_rotatePortsCCW (p : Ports) :
    rotatePortsCW (rotatePortsCCW p) = p := by
  cases p
  rfl

@[simp] theorem rotatePortsCCW_rotatePortsCW (p : Ports) :
    rotatePortsCCW (rotatePortsCW p) = p := by
  cases p
  rfl

@[simp] theorem rotatePortsCW_get (p : Ports) (d : Dir) :
    (rotatePortsCW p).get (rotateDirCW d) = p.get d := by
  cases d <;> rfl

@[simp] theorem rotatePortsCW_get_ccw (p : Ports) (d : Dir) :
    (rotatePortsCW p).get d = p.get (rotateDirCCW d) := by
  cases d <;> rfl

@[simp] theorem rotateDirCW_ccw (d : Dir) : rotateDirCW (rotateDirCCW d) = d := by
  cases d <;> rfl

@[simp] theorem rotateDirCCW_cw (d : Dir) : rotateDirCCW (rotateDirCW d) = d := by
  cases d <;> rfl

@[simp] theorem rotateDirCW_injective : Function.Injective rotateDirCW := by
  intro a b h
  cases a <;> cases b <;> simp_all [rotateDirCW]

/-- Clockwise rotation of an abstract tile description. -/
def rotateTileCW : Tile → Tile
  | .empty => .empty
  | .terminal d => .terminal (rotateDirCW d)
  | .straight .horizontal => .straight .vertical
  | .straight .vertical => .straight .horizontal
  | .turn d₁ d₂ => .turn (rotateDirCW d₁) (rotateDirCW d₂)
  | .split => .split
  | .clause missing => .clause (rotateDirCW missing)

/-- The representable non-degenerate tile orientations.  Turn tiles must have
two distinct side ports. -/
def wellFormedTile : Tile → Prop
  | .turn d₁ d₂ => d₁ ≠ d₂
  | _ => True

/-- Tiles whose concrete board changes orientation under a quarter turn.
The empty and split tiles use fixed boards and are handled by their
rotation-invariant relations. -/
def rotatesBoard : Tile → Prop
  | .empty => False
  | .split => False
  | _ => True

@[simp] theorem active_rotateTileCW (t : Tile) (d : Dir) :
    (rotateTileCW t).active (rotateDirCW d) = t.active d := by
  cases t with
  | empty => cases d <;> rfl
  | terminal port => cases port <;> cases d <;> rfl
  | straight axis => cases axis <;> cases d <;> rfl
  | turn first second => cases first <;> cases second <;> cases d <;> rfl
  | split => cases d <;> rfl
  | clause missing => cases missing <;> cases d <;> rfl

@[simp] theorem active_rotateTileCW_ccw (t : Tile) (d : Dir) :
    (rotateTileCW t).active d = t.active (rotateDirCCW d) := by
  cases t with
  | empty => cases d <;> rfl
  | terminal port => cases port <;> cases d <;> rfl
  | straight axis => cases axis <;> cases d <;> rfl
  | turn first second => cases first <;> cases second <;> cases d <;> rfl
  | split => cases d <;> rfl
  | clause missing => cases missing <;> cases d <;> rfl

theorem rotateTileCW_rel_iff (t : Tile) (p : Ports) :
    (rotateTileCW t).rel (rotatePortsCW p) ↔ t.rel p := by
  rcases p with ⟨top, right, bottom, left⟩
  cases t with
  | empty =>
      simp [rotateTileCW, Tile.rel]
  | terminal d =>
      cases d <;> simp [rotateTileCW, Tile.rel]
  | straight axis =>
      cases axis <;>
        simp only [rotateTileCW, Tile.rel, rotatePortsCW] <;>
        omega
  | turn d₁ d₂ =>
      cases d₁ <;> cases d₂ <;>
        simp only [rotateTileCW, Tile.rel, rotatePortsCW_get] <;>
        omega
  | split =>
      simp only [rotateTileCW, Tile.rel, rotatePortsCW]
      constructor
      · rintro ⟨hlr, hbt, hsum⟩
        refine ⟨hbt.symm, hlr, ?_⟩
        rw [← hbt]
        omega
      · rintro ⟨htb, hlr, hsum⟩
        refine ⟨hlr, htb.symm, ?_⟩
        rw [← htb]
        omega
  | clause missing =>
      cases missing <;>
        simp only [rotateTileCW, Tile.rel, clausePortSum, rotatePortsCW, rotateDirCW] <;>
        omega

theorem rotateTileCW_inactiveFixed_iff (t : Tile) (p : Ports) :
    (rotateTileCW t).inactiveFixed (rotatePortsCW p) ↔ t.inactiveFixed p := by
  unfold Tile.inactiveFixed
  constructor
  · intro h d hd
    have h' := h (rotateDirCW d) (by simpa using hd)
    simpa using h'
  · intro h d hd
    have h' := h (rotateDirCCW d) (by simpa using hd)
    simpa using h'

theorem rotateTileCW_fullRel_iff (t : Tile) (p : Ports) :
    (rotateTileCW t).fullRel (rotatePortsCW p) ↔ t.fullRel p := by
  simp only [Tile.fullRel, rotateTileCW_rel_iff,
    rotateTileCW_inactiveFixed_iff]

/-- The concrete renderer commutes with one abstract clockwise rotation on
all well-formed tiles. -/
theorem tileBoard_rotateTileCW (t : Tile) (hwf : wellFormedTile t)
    (hrb : rotatesBoard t) :
    tileBoard (rotateTileCW t) = rotateCW (tileBoard t) := by
  cases t with
  | empty => exact False.elim hrb
  | terminal d => cases d <;> decide
  | straight axis => cases axis <;> decide
  | turn d₁ d₂ =>
      cases d₁ <;> cases d₂
      all_goals simp_all [wellFormedTile]
      all_goals decide
  | split => exact False.elim hrb
  | clause missing => cases missing <;> decide

/-- Port bits of a rotated mine assignment are the rotated original port
bits. -/
theorem portBits_rotateMinesCW (mines : List Bool) :
    portBits (rotateMinesCW mines) = rotatePortsCW (portBits mines) := by
  simp only [portBits, rotatePortsCW]
  rw [Ports.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using rotateMinesCW_getD mines (r := 0) (c := 3) (by decide) (by decide)
  · simpa using rotateMinesCW_getD mines (r := 3) (c := 6) (by decide) (by decide)
  · simpa using rotateMinesCW_getD mines (r := 6) (c := 3) (by decide) (by decide)
  · simpa using rotateMinesCW_getD mines (r := 3) (c := 0) (by decide) (by decide)

private lemma complete_with_length {b : Board} {t : Tile}
    (hb : b.cells.length = 49)
    (h : ∀ p : Ports, t.fullRel p →
      ∃ mines, b.AssignmentConsistent mines ∧ portBits mines = p) :
    ∀ p : Ports, t.fullRel p →
      ∃ mines, mines.length = 49 ∧ b.AssignmentConsistent mines ∧ portBits mines = p := by
  intro p hp
  obtain ⟨mines, hcons, hports⟩ := h p hp
  refine ⟨mines, ?_, hcons, hports⟩
  have := hcons.1
  simpa [hb] using this

private lemma base_empty_sound :
    ∀ m, m.length = 49 → emptyTile.AssignmentConsistent m →
      Tile.empty.fullRel (portBits m) :=
  fun m _ h => emptyTile_fullRel m h

private lemma base_terminal_sound :
    ∀ m, m.length = 49 → terminalTile.AssignmentConsistent m →
      (Tile.terminal .right).fullRel (portBits m) :=
  fun m _ h => terminalTile_fullRel m h

private lemma base_straight_sound :
    ∀ m, m.length = 49 → straightTile.AssignmentConsistent m →
      (Tile.straight .horizontal).fullRel (portBits m) :=
  fun m _ h => straightTile_fullRel m h

private lemma base_split_sound :
    ∀ m, m.length = 49 → splitTile.AssignmentConsistent m →
      Tile.split.fullRel (portBits m) :=
  fun m _ h => splitTile_fullRel m h

private lemma base_clause_sound :
    ∀ m, m.length = 49 → clauseTile.AssignmentConsistent m →
      (Tile.clause .bottom).fullRel (portBits m) :=
  fun m _ h => clauseTile_fullRel m h

private lemma base_turn_sound :
    ∀ m, m.length = 49 → turnTile.AssignmentConsistent m →
      (Tile.turn .top .left).fullRel (portBits m) :=
  fun m _ h => turnTile_fullRel m h

private lemma base_empty_complete :
    ∀ p : Ports, Tile.empty.fullRel p →
      ∃ m, emptyTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => emptyTile_complete hp

private lemma base_terminal_complete :
    ∀ p : Ports, (Tile.terminal .right).fullRel p →
      ∃ m, terminalTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => terminalTile_complete hp

private lemma base_straight_complete :
    ∀ p : Ports, (Tile.straight .horizontal).fullRel p →
      ∃ m, straightTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => straightTile_complete hp

private lemma base_split_complete :
    ∀ p : Ports, Tile.split.fullRel p →
      ∃ m, splitTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => splitTile_complete hp

private lemma base_clause_complete :
    ∀ p : Ports, (Tile.clause .bottom).fullRel p →
      ∃ m, clauseTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => clauseTile_complete hp

private lemma base_turn_complete :
    ∀ p : Ports, (Tile.turn .top .left).fullRel p →
      ∃ m, turnTile.AssignmentConsistent m ∧ portBits m = p :=
  fun _ hp => turnTile_complete hp

/-- Transport local soundness through one clockwise rotation. -/
private lemma sound_rotateCW {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hsound : ∀ m, m.length = 49 → b.AssignmentConsistent m →
      t.fullRel (portBits m)) :
    ∀ m, m.length = 49 → (rotateCW b).AssignmentConsistent m →
      (rotateTileCW t).fullRel (portBits m) := by
  intro m hm hrot
  let m0 := rotateMinesCW (rotateMinesCW (rotateMinesCW m))
  have hm0 : m0.length = 49 := by simp [m0, rotateMinesCW_length]
  have hrotm0 : rotateMinesCW m0 = m := by
    dsimp [m0]
    exact rotateMinesCW4_eq m hm
  have hsame : (rotateCW b).AssignmentConsistent (rotateMinesCW m0) := by
    rw [hrotm0]
    exact hrot
  have hb0 : b.AssignmentConsistent m0 :=
    (rotateCW_assignmentConsistent_iff b m0 hrows hcols hb hm0 hint).1 hsame
  have hrel0 := hsound m0 hm0 hb0
  have hrel1 : (rotateTileCW t).fullRel (rotatePortsCW (portBits m0)) :=
    (rotateTileCW_fullRel_iff t (portBits m0)).2 hrel0
  have hp : portBits m = rotatePortsCW (portBits m0) := by
    rw [← hrotm0]
    exact portBits_rotateMinesCW m0
  rwa [hp]

private lemma sound_rotateCW2 {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hsound : ∀ m, m.length = 49 → b.AssignmentConsistent m →
      t.fullRel (portBits m)) :
    ∀ m, m.length = 49 → (rotateCW2 b).AssignmentConsistent m →
      (rotateTileCW (rotateTileCW t)).fullRel (portBits m) := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have h1 : ∀ m, m.length = 49 → (rotateCW b).AssignmentConsistent m →
      (rotateTileCW t).fullRel (portBits m) :=
    sound_rotateCW (b := b) (t := t) hrows hcols hb hint hsound
  have h2 : ∀ m, m.length = 49 → (rotateCW (rotateCW b)).AssignmentConsistent m →
      (rotateTileCW (rotateTileCW t)).fullRel (portBits m) :=
    sound_rotateCW (b := rotateCW b) (t := rotateTileCW t) rfl rfl hb1 hint1 h1
  exact h2

private lemma sound_rotateCW3 {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hsound : ∀ m, m.length = 49 → b.AssignmentConsistent m →
      t.fullRel (portBits m)) :
    ∀ m, m.length = 49 → (rotateCW3 b).AssignmentConsistent m →
      (rotateTileCW (rotateTileCW (rotateTileCW t))).fullRel (portBits m) := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hint2 : CluesInterior (rotateCW2 b) := cluesInterior_rotateCW hb1 hint1
  have hb2 : (rotateCW2 b).cells.length = 49 := by simp [rotateCW2, rotateCW]
  have h1 : ∀ m, m.length = 49 → (rotateCW b).AssignmentConsistent m →
      (rotateTileCW t).fullRel (portBits m) :=
    sound_rotateCW (b := b) (t := t) hrows hcols hb hint hsound
  have h2 : ∀ m, m.length = 49 → (rotateCW (rotateCW b)).AssignmentConsistent m →
      (rotateTileCW (rotateTileCW t)).fullRel (portBits m) :=
    sound_rotateCW (b := rotateCW b) (t := rotateTileCW t) rfl rfl hb1 hint1 h1
  have h3 : ∀ m, m.length = 49 →
      (rotateCW (rotateCW (rotateCW b))).AssignmentConsistent m →
      (rotateTileCW (rotateTileCW (rotateTileCW t))).fullRel (portBits m) :=
    sound_rotateCW (b := rotateCW2 b) (t := rotateTileCW (rotateTileCW t))
      rfl rfl hb2 hint2 h2
  exact h3

/-- Transport local completeness through one clockwise rotation. -/
private lemma complete_rotateCW {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hcomplete : ∀ p : Ports, t.fullRel p →
      ∃ m, m.length = 49 ∧ b.AssignmentConsistent m ∧ portBits m = p) :
    ∀ p : Ports, (rotateTileCW t).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW b).AssignmentConsistent m ∧
        portBits m = p := by
  intro p hp
  let q := rotatePortsCCW p
  have hqcw : rotatePortsCW q = p := rotatePortsCW_rotatePortsCCW p
  have hqrel : t.fullRel q := by
    apply (rotateTileCW_fullRel_iff t q).1
    rwa [hqcw]
  obtain ⟨m0, hm0, hcons0, hport0⟩ := hcomplete q hqrel
  refine ⟨rotateMinesCW m0, by simp [rotateMinesCW_length], ?_, ?_⟩
  · apply (rotateCW_assignmentConsistent_iff b m0 hrows hcols hb hm0 hint).2
    exact hcons0
  · rw [portBits_rotateMinesCW, hport0, hqcw]

private lemma complete_rotateCW2 {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hcomplete : ∀ p : Ports, t.fullRel p →
      ∃ m, m.length = 49 ∧ b.AssignmentConsistent m ∧ portBits m = p) :
    ∀ p : Ports, (rotateTileCW (rotateTileCW t)).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW2 b).AssignmentConsistent m ∧
        portBits m = p := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have h1 : ∀ p : Ports, (rotateTileCW t).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW b).AssignmentConsistent m ∧ portBits m = p :=
    complete_rotateCW (b := b) (t := t) hrows hcols hb hint hcomplete
  have h2 : ∀ p : Ports, (rotateTileCW (rotateTileCW t)).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW (rotateCW b)).AssignmentConsistent m ∧
        portBits m = p :=
    complete_rotateCW (b := rotateCW b) (t := rotateTileCW t) rfl rfl hb1 hint1 h1
  exact h2

private lemma complete_rotateCW3 {b : Board} {t : Tile}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hcomplete : ∀ p : Ports, t.fullRel p →
      ∃ m, m.length = 49 ∧ b.AssignmentConsistent m ∧ portBits m = p) :
    ∀ p : Ports, (rotateTileCW (rotateTileCW (rotateTileCW t))).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW3 b).AssignmentConsistent m ∧
        portBits m = p := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hint2 : CluesInterior (rotateCW2 b) := cluesInterior_rotateCW hb1 hint1
  have hb2 : (rotateCW2 b).cells.length = 49 := by simp [rotateCW2, rotateCW]
  have h1 : ∀ p : Ports, (rotateTileCW t).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW b).AssignmentConsistent m ∧ portBits m = p :=
    complete_rotateCW (b := b) (t := t) hrows hcols hb hint hcomplete
  have h2 : ∀ p : Ports, (rotateTileCW (rotateTileCW t)).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW (rotateCW b)).AssignmentConsistent m ∧
        portBits m = p :=
    complete_rotateCW (b := rotateCW b) (t := rotateTileCW t) rfl rfl hb1 hint1 h1
  have h3 : ∀ p : Ports, (rotateTileCW (rotateTileCW (rotateTileCW t))).fullRel p →
      ∃ m, m.length = 49 ∧ (rotateCW (rotateCW (rotateCW b))).AssignmentConsistent m ∧
        portBits m = p :=
    complete_rotateCW (b := rotateCW2 b) (t := rotateTileCW (rotateTileCW t))
      rfl rfl hb2 hint2 h2
  exact h3

lemma turn_swap_fullRel_iff (d₁ d₂ : Dir) (p : Ports) :
    (Tile.turn d₁ d₂).fullRel p ↔ (Tile.turn d₂ d₁).fullRel p := by
  simp only [Tile.fullRel, Tile.rel, Tile.inactiveFixed, Tile.active]
  constructor
  · rintro ⟨hrel, hfix⟩
    refine ⟨?_, ?_⟩
    · omega
    · intro d hd
      apply hfix d
      simpa [or_comm] using hd
  · rintro ⟨hrel, hfix⟩
    refine ⟨?_, ?_⟩
    · omega
    · intro d hd
      apply hfix d
      simpa [or_comm] using hd

lemma turn_top_bottom_fullRel_iff (p : Ports) :
    (Tile.turn .top .bottom).fullRel p ↔ (Tile.straight .vertical).fullRel p := by
  unfold Tile.fullRel
  constructor <;> rintro ⟨hrel, hfix⟩ <;> refine ⟨?_, ?_⟩
  · simp only [Tile.rel, Ports.get] at hrel ⊢
    omega
  · intro d hd
    exact hfix d (by simpa [Tile.active] using hd)
  · simp only [Tile.rel, Ports.get] at hrel ⊢
    omega
  · intro d hd
    exact hfix d (by simpa [Tile.active] using hd)

lemma turn_bottom_top_fullRel_iff (p : Ports) :
    (Tile.turn .bottom .top).fullRel p ↔ (Tile.straight .vertical).fullRel p := by
  rw [turn_swap_fullRel_iff]
  exact turn_top_bottom_fullRel_iff p

lemma turn_left_right_fullRel_iff (p : Ports) :
    (Tile.turn .left .right).fullRel p ↔ (Tile.straight .horizontal).fullRel p := by
  unfold Tile.fullRel
  constructor <;> rintro ⟨hrel, hfix⟩ <;> refine ⟨?_, ?_⟩
  · simp only [Tile.rel, Ports.get] at hrel ⊢
    omega
  · intro d hd
    exact hfix d (by simpa [Tile.active] using hd)
  · simp only [Tile.rel, Ports.get] at hrel ⊢
    omega
  · intro d hd
    exact hfix d (by simpa [Tile.active] using hd)

lemma turn_right_left_fullRel_iff (p : Ports) :
    (Tile.turn .right .left).fullRel p ↔ (Tile.straight .horizontal).fullRel p := by
  rw [turn_swap_fullRel_iff]
  exact turn_left_right_fullRel_iff p

private lemma terminalTile_cluesInterior : CluesInterior terminalTile := by
  unfold CluesInterior
  decide

private lemma straightTile_cluesInterior : CluesInterior straightTile := by
  unfold CluesInterior
  decide

private lemma turnTile_cluesInterior : CluesInterior turnTile := by
  unfold CluesInterior
  decide

private lemma clauseTile_cluesInterior : CluesInterior clauseTile := by
  unfold CluesInterior
  decide

theorem tileBoard_fullRel_of_assignment (t : Tile) (hwf : wellFormedTile t)
    (mines : List Bool) (hm : mines.length = 49)
    (h : (tileBoard t).AssignmentConsistent mines) :
    t.fullRel (portBits mines) := by
  have hterminal :
      ∀ m, m.length = 49 → (rotateCW terminalTile).AssignmentConsistent m →
        (Tile.terminal .bottom).fullRel (portBits m) :=
    sound_rotateCW (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_sound
  have hterminal2 :
      ∀ m, m.length = 49 → (rotateCW2 terminalTile).AssignmentConsistent m →
        (Tile.terminal .left).fullRel (portBits m) :=
    sound_rotateCW2 (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_sound
  have hterminal3 :
      ∀ m, m.length = 49 → (rotateCW3 terminalTile).AssignmentConsistent m →
        (Tile.terminal .top).fullRel (portBits m) :=
    sound_rotateCW3 (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_sound
  have hstraightV :
      ∀ m, m.length = 49 → (rotateCW straightTile).AssignmentConsistent m →
        (Tile.straight .vertical).fullRel (portBits m) :=
    sound_rotateCW (b := straightTile) (t := Tile.straight .horizontal)
      rfl rfl (by decide) straightTile_cluesInterior base_straight_sound
  have hturn1 :
      ∀ m, m.length = 49 → (rotateCW turnTile).AssignmentConsistent m →
        (Tile.turn .right .top).fullRel (portBits m) :=
    sound_rotateCW (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_sound
  have hturn2 :
      ∀ m, m.length = 49 → (rotateCW2 turnTile).AssignmentConsistent m →
        (Tile.turn .bottom .right).fullRel (portBits m) :=
    sound_rotateCW2 (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_sound
  have hturn3 :
      ∀ m, m.length = 49 → (rotateCW3 turnTile).AssignmentConsistent m →
        (Tile.turn .left .bottom).fullRel (portBits m) :=
    sound_rotateCW3 (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_sound
  have hclause1 :
      ∀ m, m.length = 49 → (rotateCW clauseTile).AssignmentConsistent m →
        (Tile.clause .left).fullRel (portBits m) :=
    sound_rotateCW (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_sound
  have hclause2 :
      ∀ m, m.length = 49 → (rotateCW2 clauseTile).AssignmentConsistent m →
        (Tile.clause .top).fullRel (portBits m) :=
    sound_rotateCW2 (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_sound
  have hclause3 :
      ∀ m, m.length = 49 → (rotateCW3 clauseTile).AssignmentConsistent m →
        (Tile.clause .right).fullRel (portBits m) :=
    sound_rotateCW3 (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_sound
  cases t with
  | empty => exact base_empty_sound mines hm h
  | terminal d =>
      cases d
      · exact hterminal3 mines hm h
      · exact base_terminal_sound mines hm h
      · exact hterminal mines hm h
      · exact hterminal2 mines hm h
  | straight axis =>
      cases axis
      · exact hstraightV mines hm h
      · exact base_straight_sound mines hm h
  | turn d₁ d₂ =>
      cases d₁ with
      | top =>
          cases d₂ with
          | top => exact False.elim (hwf rfl)
          | right => exact (turn_swap_fullRel_iff .top .right _).2 (hturn1 mines hm h)
          | bottom => exact (turn_top_bottom_fullRel_iff _).2 (hstraightV mines hm h)
          | left => exact base_turn_sound mines hm h
      | right =>
          cases d₂ with
          | top => exact hturn1 mines hm h
          | right => exact False.elim (hwf rfl)
          | bottom => exact (turn_swap_fullRel_iff .right .bottom _).2 (hturn2 mines hm h)
          | left => exact (turn_right_left_fullRel_iff _).2 (base_straight_sound mines hm h)
      | bottom =>
          cases d₂ with
          | top => exact (turn_bottom_top_fullRel_iff _).2 (hstraightV mines hm h)
          | right => exact hturn2 mines hm h
          | bottom => exact False.elim (hwf rfl)
          | left => exact (turn_swap_fullRel_iff .bottom .left _).2 (hturn3 mines hm h)
      | left =>
          cases d₂ with
          | top => exact (turn_swap_fullRel_iff .top .left _).1 (base_turn_sound mines hm h)
          | right => exact (turn_left_right_fullRel_iff _).2 (base_straight_sound mines hm h)
          | bottom => exact hturn3 mines hm h
          | left => exact False.elim (hwf rfl)
  | split => exact base_split_sound mines hm h
  | clause missing =>
      cases missing
      · exact hclause2 mines hm h
      · exact hclause3 mines hm h
      · exact base_clause_sound mines hm h
      · exact hclause1 mines hm h

private lemma base_empty_complete_len :
    ∀ p : Ports, Tile.empty.fullRel p →
      ∃ m, m.length = 49 ∧ emptyTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := emptyTile) (by decide) base_empty_complete

private lemma base_terminal_complete_len :
    ∀ p : Ports, (Tile.terminal .right).fullRel p →
      ∃ m, m.length = 49 ∧ terminalTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := terminalTile) (by decide) base_terminal_complete

private lemma base_straight_complete_len :
    ∀ p : Ports, (Tile.straight .horizontal).fullRel p →
      ∃ m, m.length = 49 ∧ straightTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := straightTile) (by decide) base_straight_complete

private lemma base_split_complete_len :
    ∀ p : Ports, Tile.split.fullRel p →
      ∃ m, m.length = 49 ∧ splitTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := splitTile) (by decide) base_split_complete

private lemma base_clause_complete_len :
    ∀ p : Ports, (Tile.clause .bottom).fullRel p →
      ∃ m, m.length = 49 ∧ clauseTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := clauseTile) (by decide) base_clause_complete

private lemma base_turn_complete_len :
    ∀ p : Ports, (Tile.turn .top .left).fullRel p →
      ∃ m, m.length = 49 ∧ turnTile.AssignmentConsistent m ∧ portBits m = p :=
  complete_with_length (b := turnTile) (by decide) base_turn_complete

theorem tileBoard_complete (t : Tile) (hwf : wellFormedTile t) {p : Ports}
    (hp : t.fullRel p) :
    ∃ mines, mines.length = 49 ∧ (tileBoard t).AssignmentConsistent mines ∧
      portBits mines = p := by
  have cterminal :
      ∀ q : Ports, (Tile.terminal .bottom).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW terminalTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_complete_len
  have cterminal2 :
      ∀ q : Ports, (Tile.terminal .left).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW2 terminalTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW2 (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_complete_len
  have cterminal3 :
      ∀ q : Ports, (Tile.terminal .top).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW3 terminalTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW3 (b := terminalTile) (t := Tile.terminal .right)
      rfl rfl (by decide) terminalTile_cluesInterior base_terminal_complete_len
  have cstraightV :
      ∀ q : Ports, (Tile.straight .vertical).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW straightTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW (b := straightTile) (t := Tile.straight .horizontal)
      rfl rfl (by decide) straightTile_cluesInterior base_straight_complete_len
  have cturn1 :
      ∀ q : Ports, (Tile.turn .right .top).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW turnTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_complete_len
  have cturn2 :
      ∀ q : Ports, (Tile.turn .bottom .right).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW2 turnTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW2 (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_complete_len
  have cturn3 :
      ∀ q : Ports, (Tile.turn .left .bottom).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW3 turnTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW3 (b := turnTile) (t := Tile.turn .top .left)
      rfl rfl (by decide) turnTile_cluesInterior base_turn_complete_len
  have cclause1 :
      ∀ q : Ports, (Tile.clause .left).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW clauseTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_complete_len
  have cclause2 :
      ∀ q : Ports, (Tile.clause .top).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW2 clauseTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW2 (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_complete_len
  have cclause3 :
      ∀ q : Ports, (Tile.clause .right).fullRel q →
        ∃ m, m.length = 49 ∧ (rotateCW3 clauseTile).AssignmentConsistent m ∧
          portBits m = q :=
    complete_rotateCW3 (b := clauseTile) (t := Tile.clause .bottom)
      rfl rfl (by decide) clauseTile_cluesInterior base_clause_complete_len
  cases t with
  | empty => exact base_empty_complete_len p hp
  | terminal d =>
      cases d
      · exact cterminal3 p hp
      · exact base_terminal_complete_len p hp
      · exact cterminal p hp
      · exact cterminal2 p hp
  | straight axis =>
      cases axis
      · exact cstraightV p hp
      · exact base_straight_complete_len p hp
  | turn d₁ d₂ =>
      cases d₁ with
      | top =>
          cases d₂ with
          | top => exact False.elim (hwf rfl)
          | right => exact cturn1 p ((turn_swap_fullRel_iff .top .right p).1 hp)
          | bottom => exact cstraightV p ((turn_top_bottom_fullRel_iff p).1 hp)
          | left => exact base_turn_complete_len p hp
      | right =>
          cases d₂ with
          | top => exact cturn1 p hp
          | right => exact False.elim (hwf rfl)
          | bottom => exact cturn2 p ((turn_swap_fullRel_iff .right .bottom p).1 hp)
          | left => exact base_straight_complete_len p ((turn_right_left_fullRel_iff p).1 hp)
      | bottom =>
          cases d₂ with
          | top => exact cstraightV p ((turn_bottom_top_fullRel_iff p).1 hp)
          | right => exact cturn2 p hp
          | bottom => exact False.elim (hwf rfl)
          | left => exact cturn3 p ((turn_swap_fullRel_iff .bottom .left p).1 hp)
      | left =>
          cases d₂ with
          | top => exact base_turn_complete_len p ((turn_swap_fullRel_iff .top .left p).2 hp)
          | right => exact base_straight_complete_len p ((turn_left_right_fullRel_iff p).1 hp)
          | bottom => exact cturn3 p hp
          | left => exact False.elim (hwf rfl)
  | split => exact base_split_complete_len p hp
  | clause missing =>
      cases missing
      · exact cclause2 p hp
      · exact cclause3 p hp
      · exact base_clause_complete_len p hp
      · exact cclause1 p hp

lemma wellFormedTile_of_assignment (t : Tile) (mines : List Bool)
    (h : (tileBoard t).AssignmentConsistent mines) :
    wellFormedTile t := by
  cases t with
  | empty => trivial
  | terminal d => trivial
  | straight axis => trivial
  | turn d₁ d₂ =>
      intro hd
      subst hd
      have h' : impossible7.AssignmentConsistent mines := by
        simpa [tileBoard] using h
      exact impossible7_inconsistent mines h'
  | split => trivial
  | clause missing => trivial

lemma wellFormedTile_of_fullRel {t : Tile} {p : Ports} (hp : t.fullRel p) :
    wellFormedTile t := by
  cases t with
  | empty => trivial
  | terminal d => trivial
  | straight axis => trivial
  | turn d₁ d₂ =>
      intro hd
      subst hd
      have hr := hp.1
      simp only [Tile.rel, Ports.get] at hr
      omega
  | split => trivial
  | clause missing => trivial

theorem tileBoard_complete_any (t : Tile) {p : Ports} (hp : t.fullRel p) :
    ∃ mines, mines.length = 49 ∧ (tileBoard t).AssignmentConsistent mines ∧
      portBits mines = p :=
  tileBoard_complete t (wellFormedTile_of_fullRel hp) hp

theorem tileBoard_fullRel_of_assignment_any (t : Tile) (mines : List Bool)
    (hm : mines.length = 49) (h : (tileBoard t).AssignmentConsistent mines) :
    t.fullRel (portBits mines) :=
  tileBoard_fullRel_of_assignment t (wellFormedTile_of_assignment t mines h) mines hm h

def fullPorts (t : Tile) (p : Ports) : Ports where
  top := if t.active .top then p.top else true
  right := if t.active .right then p.right else true
  bottom := if t.active .bottom then p.bottom else true
  left := if t.active .left then p.left else true

private lemma fullPorts_get_active (t : Tile) (p : Ports) (d : Dir)
    (hd : t.active d = true) : (fullPorts t p).get d = p.get d := by
  cases d <;> simp [fullPorts, Ports.get, hd]

lemma tileBoard_fullRel_extendPorts {t : Tile} {p : Ports} (h : t.rel p) :
    t.fullRel (fullPorts t p) := by
  constructor
  · cases t with
    | empty => trivial
    | terminal d => trivial
    | straight axis =>
        cases axis <;> simpa [Tile.rel, fullPorts, Tile.active, Ports.get] using h
    | turn d₁ d₂ =>
        rcases p with ⟨top, right, bottom, left⟩
        cases d₁ <;> cases d₂ <;>
          simpa [Tile.rel, fullPorts, Tile.active, Ports.get] using h
    | split =>
        rcases p with ⟨top, right, bottom, left⟩
        simpa [Tile.rel, fullPorts, Tile.active, Ports.get] using h
    | clause missing =>
        cases missing <;>
          simpa [Tile.rel, clausePortSum, fullPorts, Tile.active, Ports.get] using h
  · intro d hd
    cases d <;> simp [fullPorts, Ports.get, hd]

lemma fullPorts_get_active_eq (t : Tile) (p : Ports) (d : Dir)
    (hd : t.active d = true) : (fullPorts t p).get d = p.get d :=
  fullPorts_get_active t p d hd

/-! ## Restricting a rendered board to one tile -/

/-- Read a mine from a global rendered mine list at global coordinates. -/
def globalMine (cols : ℕ) (mines : List Bool) (r c : ℕ) : Bool :=
  mines.getD (r * (8 * cols - 1) + c) false

/-- Extract the row-major `7 × 7` mine assignment of one coarse tile from a
global rendered mine list. -/
def tileMines {rows cols : ℕ} (mines : List Bool) (tr tc : ℕ) : List Bool :=
  List.ofFn fun i : Fin 49 =>
    globalMine cols mines (8 * tr + i.val / 7) (8 * tc + i.val % 7)

private lemma div7_mul_add (a r : ℕ) (hr : r < 7) : (a * 7 + r) / 7 = a := by
  rw [show a * 7 + r = 7 * a + r by omega]
  rw [Nat.mul_add_div (m := 7) (by decide) a r, Nat.div_eq_of_lt hr, Nat.add_zero]

private lemma mod7_mul_add (a r : ℕ) (hr : r < 7) : (a * 7 + r) % 7 = r :=
  Nat.mul_add_mod_of_lt hr

private lemma div_mul_add_of_lt (W a c : ℕ) (hW : 0 < W) (hc : c < W) :
    (a * W + c) / W = a := by
  rw [Nat.mul_comm a W]
  rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hc, Nat.add_zero]

private lemma mod_mul_add_of_lt (W a c : ℕ) (hc : c < W) :
    (a * W + c) % W = c :=
  Nat.mul_add_mod_of_lt hc

private lemma div8_mul_add (a r : ℕ) (hr : r < 8) : (8 * a + r) / 8 = a := by
  rw [Nat.mul_add_div (m := 8) (by decide) a r, Nat.div_eq_of_lt hr, Nat.add_zero]

private lemma mod8_mul_add (a r : ℕ) (hr : r < 8) : (8 * a + r) % 8 = r := by
  rw [Nat.mul_comm 8 a]
  exact Nat.mul_add_mod_of_lt hr

lemma tileMines_length {rows cols : ℕ} (mines : List Bool) (tr tc : ℕ) :
    (tileMines (rows := rows) (cols := cols) mines tr tc).length = 49 := by
  simp [tileMines]

lemma tileMines_getD {rows cols : ℕ} (mines : List Bool) {tr tc dr dc : ℕ}
    (hdr : dr < 7) (hdc : dc < 7) :
    (tileMines (rows := rows) (cols := cols) mines tr tc).getD (dr * 7 + dc) false =
      globalMine cols mines (8 * tr + dr) (8 * tc + dc) := by
  have hidx : dr * 7 + dc < 49 := by omega
  rw [List.getD_eq_getElem?_getD]
  simp only [tileMines, List.getElem?_ofFn, dif_pos hidx]
  have hdiv : (dr * 7 + dc) / 7 = dr := div7_mul_add dr dc hdc
  have hmod : (dr * 7 + dc) % 7 = dc := mod7_mul_add dr dc hdc
  simp [hdiv, hmod]

lemma coarsePosition_tile {rows cols tr tc dr dc : ℕ}
    (htr : tr < rows) (htc : tc < cols) (hdr : dr < 7) (hdc : dc < 7) :
    coarsePosition (8 * tr + dr) (8 * tc + dc) =
      some ((tr, tc), (dr, dc)) := by
  have hrd : (8 * tr + dr) % 8 = dr := mod8_mul_add tr dr (by omega)
  have hcd : (8 * tc + dc) % 8 = dc := mod8_mul_add tc dc (by omega)
  have hrq : (8 * tr + dr) / 8 = tr := div8_mul_add tr dr (by omega)
  have hcq : (8 * tc + dc) / 8 = tc := div8_mul_add tc dc (by omega)
  simp [coarsePosition, hrd, hcd, hrq, hcq, hdr, hdc]

lemma fineCell_tile {rows cols : ℕ} (grid : Grid rows cols) {tr tc dr dc : ℕ}
    (htr : tr < rows) (htc : tc < cols) (hdr : dr < 7) (hdc : dc < 7) :
    fineCell grid (8 * tr + dr) (8 * tc + dc) =
      get7 (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)) dr dc := by
  unfold fineCell
  rw [coarsePosition_tile htr htc hdr hdc]
  simp [htr, htc]

lemma renderGrid_cells_getElem {rows cols : ℕ} (grid : Grid rows cols)
    {idx : ℕ} (hidx : idx < (renderGrid grid).cells.length) :
    (renderGrid grid).cells[idx]'hidx =
      fineCell grid (idx / (8 * cols - 1)) (idx % (8 * cols - 1)) := by
  rw [List.getElem_eq_getD Cell.covered, renderGrid_cells_getD grid hidx]

private def cellBitAt (width : ℕ) (mines : List Bool) (r c : ℕ) : ℕ :=
  if mines.getD (r * width + c) false then 1 else 0

private def neighborCoord (x offset : ℕ) : Option ℕ :=
  if offset = 0 then
    if x = 0 then none else some (x - 1)
  else if offset = 1 then
    some x
  else
    some (x + 1)

private def offsetMine (b : Board) (mines : List Bool)
    (nr nc : Option ℕ) : ℕ :=
  match nr, nc with
  | some r, some c =>
      if r < b.rows ∧ c < b.cols ∧ mines.getD (r * b.cols + c) false then 1 else 0
  | _, _ => 0

private lemma adjacentMines_eq_offsets (b : Board) (mines : List Bool) (r c : ℕ) :
    b.adjacentMines mines r c =
      offsetMine b mines (neighborCoord r 0) (neighborCoord c 0) +
      offsetMine b mines (neighborCoord r 0) (neighborCoord c 1) +
      offsetMine b mines (neighborCoord r 0) (neighborCoord c 2) +
      offsetMine b mines (neighborCoord r 1) (neighborCoord c 0) +
      offsetMine b mines (neighborCoord r 1) (neighborCoord c 2) +
      offsetMine b mines (neighborCoord r 2) (neighborCoord c 0) +
      offsetMine b mines (neighborCoord r 2) (neighborCoord c 1) +
      offsetMine b mines (neighborCoord r 2) (neighborCoord c 2) := by
  unfold Board.adjacentMines
  simp [Finset.sum_product, Finset.sum_range_succ, neighborCoord, offsetMine,
    Board.hasMine]
  ac_rfl

private lemma adjacentMines_eq_eight (b : Board) (mines : List Bool) {r c : ℕ}
    (hr0 : 0 < r) (hr2 : r + 1 < b.rows)
    (hc0 : 0 < c) (hc2 : c + 1 < b.cols) :
    b.adjacentMines mines r c =
      cellBitAt b.cols mines (r - 1) (c - 1) +
      cellBitAt b.cols mines (r - 1) c +
      cellBitAt b.cols mines (r - 1) (c + 1) +
      cellBitAt b.cols mines r (c - 1) +
      cellBitAt b.cols mines r (c + 1) +
      cellBitAt b.cols mines (r + 1) (c - 1) +
      cellBitAt b.cols mines (r + 1) c +
      cellBitAt b.cols mines (r + 1) (c + 1) := by
  have hr1 : r < b.rows := by omega
  have hrm1 : r - 1 < b.rows := by omega
  have hc1 : c < b.cols := by omega
  have hcm1 : c - 1 < b.cols := by omega
  have hrm : r ≠ 0 := by omega
  have hcm : c ≠ 0 := by omega
  unfold Board.adjacentMines cellBitAt Board.hasMine
  simp [Finset.sum_product, Finset.sum_range_succ, hrm, hcm,
    hrm1, hr1, hr2, hcm1, hc1, hc2]
  ac_rfl

private lemma cellBitAt_render_tile {rows cols : ℕ} {grid : Grid rows cols}
    (mines : List Bool) (tr tc : ℕ) {dr dc : ℕ} (hdr : dr < 7) (hdc : dc < 7) :
    cellBitAt (8 * cols - 1) mines (8 * tr + dr) (8 * tc + dc) =
      cellBitAt 7 (tileMines (rows := rows) (cols := cols) mines tr tc) dr dc := by
  unfold cellBitAt
  have h := tileMines_getD (rows := rows) (cols := cols) (mines := mines)
    (tr := tr) (tc := tc) (hdr := hdr) (hdc := hdc)
  rw [show (tileMines (rows := rows) (cols := cols) mines tr tc).getD
        (dr * 7 + dc) false =
      mines.getD ((8 * tr + dr) * (8 * cols - 1) + (8 * tc + dc)) false by
    simpa [globalMine] using h]

private lemma cellBitAt_render_tile_width {rows cols : ℕ} {grid : Grid rows cols}
    (mines : List Bool) (tr tc : ℕ) {dr dc : ℕ} (hdr : dr < 7) (hdc : dc < 7) :
    cellBitAt (renderGrid grid).cols mines (8 * tr + dr) (8 * tc + dc) =
      cellBitAt 7 (tileMines (rows := rows) (cols := cols) mines tr tc) dr dc :=
  cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
    mines tr tc hdr hdc

private lemma tileBoard_rows_cols (t : Tile) :
    (tileBoard t).rows = 7 ∧ (tileBoard t).cols = 7 := by
  cases t with
  | empty => exact ⟨rfl, rfl⟩
  | terminal d => cases d <;> exact ⟨rfl, rfl⟩
  | straight axis => cases axis <;> exact ⟨rfl, rfl⟩
  | turn d₁ d₂ => cases d₁ <;> cases d₂ <;> exact ⟨rfl, rfl⟩
  | split => exact ⟨rfl, rfl⟩
  | clause missing => cases missing <;> exact ⟨rfl, rfl⟩

private lemma tileBoard_cells_length (t : Tile) :
    (tileBoard t).cells.length = 49 := by
  cases t with
  | empty => decide
  | terminal d => cases d <;> decide
  | straight axis => cases axis <;> decide
  | turn d₁ d₂ => cases d₁ <;> cases d₂ <;> decide
  | split => decide
  | clause missing => cases missing <;> decide

private lemma tileBoard_cluesInterior (t : Tile) (hwf : wellFormedTile t) :
    CluesInterior (tileBoard t) := by
  cases t with
  | empty => unfold CluesInterior; decide
  | terminal d => cases d <;> (unfold CluesInterior; decide)
  | straight axis => cases axis <;> (unfold CluesInterior; decide)
  | turn d₁ d₂ =>
      cases d₁ <;> cases d₂
      all_goals try (exfalso; exact hwf rfl)
      all_goals (unfold CluesInterior; decide)
  | split => unfold CluesInterior; decide
  | clause missing => cases missing <;> (unfold CluesInterior; decide)

/-- Every non-port boundary cell of a rendered tile is a fixed mine. -/
def boundaryFrameFixed (mines : List Bool) : Prop :=
  ∀ i : Fin 49, isBorderFin i = true → i.val ∉ [3, 21, 27, 45] →
    bit mines i.val = 1

private lemma boundaryFrameFixed_of_fixedBoundary {mines : List Bool} {ports : List Nat}
    (hf : FixedBoundary mines ports)
    (hports : ∀ j ∈ ports, j = 3 ∨ j = 21 ∨ j = 27 ∨ j = 45) :
    boundaryFrameFixed mines := by
  intro i hi hnot
  apply fixedBoundary_one hf i hi
  intro hip
  apply hnot
  rcases hports i.val hip with h | h | h | h <;> simp [h]

private lemma borderFin_of_rotIndex {i : Fin 49} (hi : isBorderFin i = true) :
    isBorderFin ⟨rotIndex i.val, rotIndex_lt i.isLt⟩ = true := by
  fin_cases i <;> simp_all [isBorderFin, rotIndex]

private lemma notMid_of_rotIndex {i : Fin 49}
    (hi : i.val ∉ [3, 21, 27, 45]) :
    rotIndex i.val ∉ [3, 21, 27, 45] := by
  fin_cases i <;> simp_all [rotIndex]

private lemma rot_mid_of_mid_rotIndex {i : Fin 49}
    (hi : rotIndex i.val ∈ [3, 21, 27, 45]) :
    i.val ∈ [3, 21, 27, 45] := by
  fin_cases i <;> simp_all [rotIndex]

theorem boundaryFrameFixed_rotateMinesCW (mines : List Bool)
    (h : boundaryFrameFixed mines) :
    boundaryFrameFixed (rotateMinesCW mines) := by
  intro i hi hni
  let j : Fin 49 := ⟨rotIndex i.val, rotIndex_lt i.isLt⟩
  have hbj : bit mines j.val = 1 :=
    h j (borderFin_of_rotIndex hi) (notMid_of_rotIndex hni)
  have hval := (bit_eq_one_iff mines j.val).1 hbj
  rw [bit]
  rw [rotateMinesCW_getD_general mines i.isLt]
  simpa [j, rotIndex] using hval

private lemma base_empty_frame :
    ∀ m, m.length = 49 → emptyTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (emptyTile_sound m h) (by decide)

private lemma base_terminal_frame :
    ∀ m, m.length = 49 → terminalTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (terminalTile_sound m h) (by decide)

private lemma base_straight_frame :
    ∀ m, m.length = 49 → straightTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (straightTile_sound m h).1 (by decide)

private lemma base_split_frame :
    ∀ m, m.length = 49 → splitTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (splitTile_sound m h).1 (by decide)

private lemma base_clause_frame :
    ∀ m, m.length = 49 → clauseTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (clauseTile_sound m h).1 (by decide)

private lemma base_turn_frame :
    ∀ m, m.length = 49 → turnTile.AssignmentConsistent m → boundaryFrameFixed m :=
  fun m _ h => boundaryFrameFixed_of_fixedBoundary (turnTile_sound m h).1 (by decide)

private lemma frame_rotateCW {b : Board}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hframe : ∀ m, m.length = 49 → b.AssignmentConsistent m → boundaryFrameFixed m) :
    ∀ m, m.length = 49 → (rotateCW b).AssignmentConsistent m → boundaryFrameFixed m := by
  intro m hm hrot
  let m0 := rotateMinesCW (rotateMinesCW (rotateMinesCW m))
  have hm0 : m0.length = 49 := by simp [m0, rotateMinesCW_length]
  have hrotm0 : rotateMinesCW m0 = m := by
    dsimp [m0]
    exact rotateMinesCW4_eq m hm
  have hsame : (rotateCW b).AssignmentConsistent (rotateMinesCW m0) := by
    rw [hrotm0]
    exact hrot
  have hb0 : b.AssignmentConsistent m0 :=
    (rotateCW_assignmentConsistent_iff b m0 hrows hcols hb hm0 hint).1 hsame
  have hfr := boundaryFrameFixed_rotateMinesCW m0 (hframe m0 hm0 hb0)
  rwa [hrotm0] at hfr

private lemma frame_rotateCW2 {b : Board}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hframe : ∀ m, m.length = 49 → b.AssignmentConsistent m → boundaryFrameFixed m) :
    ∀ m, m.length = 49 → (rotateCW2 b).AssignmentConsistent m → boundaryFrameFixed m := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have h1 : ∀ m, m.length = 49 → (rotateCW b).AssignmentConsistent m →
      boundaryFrameFixed m :=
    frame_rotateCW hrows hcols hb hint hframe
  exact frame_rotateCW (b := rotateCW b) rfl rfl hb1 hint1 h1

private lemma frame_rotateCW3 {b : Board}
    (hrows : b.rows = 7) (hcols : b.cols = 7) (hb : b.cells.length = 49)
    (hint : CluesInterior b)
    (hframe : ∀ m, m.length = 49 → b.AssignmentConsistent m → boundaryFrameFixed m) :
    ∀ m, m.length = 49 → (rotateCW3 b).AssignmentConsistent m → boundaryFrameFixed m := by
  have hint1 : CluesInterior (rotateCW b) := cluesInterior_rotateCW hb hint
  have hb1 : (rotateCW b).cells.length = 49 := by simp [rotateCW]
  have hint2 : CluesInterior (rotateCW2 b) := cluesInterior_rotateCW hb1 hint1
  have hb2 : (rotateCW2 b).cells.length = 49 := by simp [rotateCW2, rotateCW]
  have h2 : ∀ m, m.length = 49 → (rotateCW2 b).AssignmentConsistent m →
      boundaryFrameFixed m :=
    frame_rotateCW (b := rotateCW b) rfl rfl hb1 hint1
      (frame_rotateCW hrows hcols hb hint hframe)
  exact frame_rotateCW (b := rotateCW2 b) rfl rfl hb2 hint2 h2

lemma adjacentMines_embedded_tile {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols)
    {dr dc : ℕ} (hdr0 : 0 < dr) (hdr : dr < 6)
    (hdc0 : 0 < dc) (hdc : dc < 6) :
    (renderGrid grid).adjacentMines mines (8 * tr + dr) (8 * tc + dc) =
      (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)).adjacentMines
        (tileMines (rows := rows) (cols := cols) mines tr tc) dr dc := by
  have hR0 : 0 < 8 * tr + dr := by omega
  have hR2 : 8 * tr + dr + 1 < (renderGrid grid).rows := by
    simp [renderGrid]
    omega
  have hC0 : 0 < 8 * tc + dc := by omega
  have hC2 : 8 * tc + dc + 1 < (renderGrid grid).cols := by
    simp [renderGrid]
    omega
  rw [adjacentMines_eq_eight (renderGrid grid) mines hR0 hR2 hC0 hC2]
  have hd2 : dr + 1 < 7 := by omega
  have hc2 : dc + 1 < 7 := by omega
  have hRsub : 8 * tr + dr - 1 = 8 * tr + (dr - 1) := by omega
  have hCsub : 8 * tc + dc - 1 = 8 * tc + (dc - 1) := by omega
  have hRadd : 8 * tr + dr + 1 = 8 * tr + (dr + 1) := by omega
  have hCadd : 8 * tc + dc + 1 = 8 * tc + (dc + 1) := by omega
  let tb := tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)
  have htb_rows : tb.rows = 7 := (tileBoard_rows_cols _).1
  have htb_cols : tb.cols = 7 := (tileBoard_rows_cols _).2
  rw [show (renderGrid grid).cols = 8 * cols - 1 from rfl]
  simp only [hRsub, hCsub, hRadd, hCadd]
  rw [cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr - 1) (dc := dc - 1)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr - 1) (dc := dc)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr - 1) (dc := dc + 1)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr) (dc := dc - 1)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr) (dc := dc + 1)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr + 1) (dc := dc - 1)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr + 1) (dc := dc)
        (by omega) (by omega),
    cellBitAt_render_tile (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := dr + 1) (dc := dc + 1)
        (by omega) (by omega)]
  rw [adjacentMines_eq_eight tb (tileMines (rows := rows) (cols := cols) mines tr tc)
    hdr0 (by rw [htb_rows]; omega) hdc0 (by rw [htb_cols]; omega)]
  rw [htb_cols]

lemma tileMines_assignmentConsistent {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols)
    (hwf : wellFormedTile (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)) :
    (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)).AssignmentConsistent
      (tileMines (rows := rows) (cols := cols) mines tr tc) := by
  let t := grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩
  let tb := tileBoard t
  let lmines := tileMines (rows := rows) (cols := cols) mines tr tc
  have htb_rows : tb.rows = 7 := (tileBoard_rows_cols t).1
  have htb_cols : tb.cols = 7 := (tileBoard_rows_cols t).2
  have htb_cells : tb.cells.length = 49 := tileBoard_cells_length t
  have hlocalLen : lmines.length = tb.cells.length := by
    dsimp [lmines]
    rw [tileMines_length, htb_cells]
  refine ⟨hlocalLen, ?_⟩
  intro idx hidx
  have hidx49 : idx < 49 := by
    have h := hidx
    rw [tileBoard_cells_length] at h
    exact h
  let dr := idx / 7
  let dc := idx % 7
  have hdr : dr < 7 := by
    have := Nat.div_lt_iff_lt_mul (k := 7) (x := idx) (y := 7) (by decide)
    exact this.2 (by omega)
  have hdc : dc < 7 := Nat.mod_lt idx (by decide)
  have hidxeq : idx = dr * 7 + dc := by
    dsimp [dr, dc]
    have := Nat.div_add_mod idx 7
    omega
  let W := 8 * cols - 1
  let R := 8 * tr + dr
  let C := 8 * tc + dc
  let G := R * W + C
  have hWpos : 0 < W := by
    dsimp [W]
    omega
  have hRlt : R < 8 * rows - 1 := by
    dsimp [R]
    omega
  have hClt : C < W := by
    dsimp [C, W]
    omega
  have hHpos : 0 < 8 * rows - 1 := by
    dsimp [R] at hRlt
    omega
  have hGdiv : G / W = R := div_mul_add_of_lt W R C hWpos hClt
  have hGmod : G % W = C := mod_mul_add_of_lt W R C hClt
  have hGlen : G < (renderGrid grid).cells.length := by
    rw [renderGrid_cells_length]
    change G < (8 * rows - 1) * (8 * cols - 1)
    have hRsucc : R + 1 ≤ 8 * rows - 1 := by omega
    calc
      G = R * W + C := rfl
      _ < R * W + W := Nat.add_lt_add_left hClt _
      _ = (R + 1) * W := by ring
      _ ≤ (8 * rows - 1) * W := Nat.mul_le_mul_right W hRsucc
      _ = (8 * rows - 1) * (8 * cols - 1) := by rfl
  have hglobCell : (renderGrid grid).cells[G]'hGlen = fineCell grid R C := by
    rw [renderGrid_cells_getElem]
    change fineCell grid (G / W) (G % W) = fineCell grid R C
    rw [hGdiv, hGmod]
  have hglobCell2 : (renderGrid grid).cells[G]'hGlen = get7 tb dr dc := by
    rw [hglobCell, fineCell_tile (grid := grid) htr htc hdr hdc]
  have hlocalCell : tb.cells[idx]'hidx = get7 tb dr dc := by
    rw [List.getElem_eq_getD Cell.covered]
    dsimp [get7]
    rw [hidxeq]
  have hcellEq : tb.cells[idx]'hidx = (renderGrid grid).cells[G]'hGlen :=
    hlocalCell.trans hglobCell2.symm
  have hMine : Board.hasMine lmines idx = Board.hasMine mines G := by
    rw [hidxeq]
    simp only [Board.hasMine]
    dsimp [lmines, G, R, C]
    rw [tileMines_getD (rows := rows) (cols := cols) (mines := mines)
      (tr := tr) (tc := tc) (dr := dr) (dc := dc) hdr hdc]
    rfl
  cases hloc : tb.cells[idx]'hidx with
  | covered => simp
  | clue k =>
      have hglob : (renderGrid grid).cells[G]'hGlen = .clue k := by
        rw [← hcellEq]
        exact hloc
      have hmatch := hglobal.2 G hGlen
      rw [hglob] at hmatch
      simp only at hmatch
      have hlocD : tb.cells.getD idx .covered = .clue k := by
        rw [← List.getElem_eq_getD (h := hidx) Cell.covered]
        exact hloc
      have hcoords := clue_interior_of_cluesInterior
        (tileBoard_cluesInterior t hwf) hidx49 hlocD
      have hdr0 : 0 < dr := by
        dsimp [dr]
        exact hcoords.1
      have hdr6 : dr < 6 := by
        dsimp [dr]
        exact hcoords.2.1
      have hdc0 : 0 < dc := by
        dsimp [dc]
        exact hcoords.2.2.1
      have hdc6 : dc < 6 := by
        dsimp [dc]
        exact hcoords.2.2.2
      simp only [hloc]
      constructor
      · rw [hMine]
        exact hmatch.1
      · have hcount := hmatch.2
        rw [show (renderGrid grid).cols = W from rfl, hGdiv, hGmod] at hcount
        dsimp [R, C] at hcount
        rw [htb_cols]
        rw [← adjacentMines_embedded_tile (grid := grid) (mines := mines)
          (tr := tr) (tc := tc) htr htc hdr0 hdr6 hdc0 hdc6]
        exact hcount

theorem tileBoard_frameFixed_of_assignment (t : Tile) (mines : List Bool)
    (hm : mines.length = 49) (h : (tileBoard t).AssignmentConsistent mines) :
    boundaryFrameFixed mines := by
  have hterminal1 := frame_rotateCW (b := terminalTile)
    rfl rfl (by decide) terminalTile_cluesInterior base_terminal_frame
  have hterminal2 := frame_rotateCW2 (b := terminalTile)
    rfl rfl (by decide) terminalTile_cluesInterior base_terminal_frame
  have hterminal3 := frame_rotateCW3 (b := terminalTile)
    rfl rfl (by decide) terminalTile_cluesInterior base_terminal_frame
  have hstraightV := frame_rotateCW (b := straightTile)
    rfl rfl (by decide) straightTile_cluesInterior base_straight_frame
  have hturn1 := frame_rotateCW (b := turnTile)
    rfl rfl (by decide) turnTile_cluesInterior base_turn_frame
  have hturn2 := frame_rotateCW2 (b := turnTile)
    rfl rfl (by decide) turnTile_cluesInterior base_turn_frame
  have hturn3 := frame_rotateCW3 (b := turnTile)
    rfl rfl (by decide) turnTile_cluesInterior base_turn_frame
  have hclause1 := frame_rotateCW (b := clauseTile)
    rfl rfl (by decide) clauseTile_cluesInterior base_clause_frame
  have hclause2 := frame_rotateCW2 (b := clauseTile)
    rfl rfl (by decide) clauseTile_cluesInterior base_clause_frame
  have hclause3 := frame_rotateCW3 (b := clauseTile)
    rfl rfl (by decide) clauseTile_cluesInterior base_clause_frame
  cases t with
  | empty => exact base_empty_frame mines hm h
  | terminal d =>
      cases d
      · exact hterminal3 mines hm h
      · exact base_terminal_frame mines hm h
      · exact hterminal1 mines hm h
      · exact hterminal2 mines hm h
  | straight axis =>
      cases axis
      · exact hstraightV mines hm h
      · exact base_straight_frame mines hm h
  | turn d₁ d₂ =>
      cases d₁ with
      | top =>
          cases d₂ with
          | top => exact False.elim (impossible7_inconsistent mines h)
          | right => exact hturn1 mines hm h
          | bottom => exact hstraightV mines hm h
          | left => exact base_turn_frame mines hm h
      | right =>
          cases d₂ with
          | top => exact hturn1 mines hm h
          | right => exact False.elim (impossible7_inconsistent mines h)
          | bottom => exact hturn2 mines hm h
          | left => exact base_straight_frame mines hm h
      | bottom =>
          cases d₂ with
          | top => exact hstraightV mines hm h
          | right => exact hturn2 mines hm h
          | bottom => exact False.elim (impossible7_inconsistent mines h)
          | left => exact hturn3 mines hm h
      | left =>
          cases d₂ with
          | top => exact base_turn_frame mines hm h
          | right => exact base_straight_frame mines hm h
          | bottom => exact hturn3 mines hm h
          | left => exact False.elim (impossible7_inconsistent mines h)
  | split => exact base_split_frame mines hm h
  | clause missing =>
      cases missing
      · exact hclause2 mines hm h
      · exact hclause3 mines hm h
      · exact base_clause_frame mines hm h
      · exact hclause1 mines hm h

private lemma int_ofNat_add_neg_one (r : ℕ) (hr : 0 < r) :
    Int.ofNat r + (-1) = Int.ofNat (r - 1) := by
  cases r with
  | zero => omega
  | succ r => simp

private lemma int_ofNat_add_one (r : ℕ) :
    Int.ofNat r + 1 = Int.ofNat (r + 1) := by
  simp

private lemma addOffset_nn (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    addOffset r c (-1, -1) = some (r - 1, c - 1) := by
  unfold addOffset
  have h1 := int_ofNat_add_neg_one r hr
  have h2 := int_ofNat_add_neg_one c hc
  rw [h1, h2]
  simp [Int.toNat_natCast]

private lemma addOffset_nz (r c : ℕ) (hr : 0 < r) :
    addOffset r c (-1, 0) = some (r - 1, c) := by
  unfold addOffset
  have h1 := int_ofNat_add_neg_one r hr
  rw [h1]
  simp [Int.toNat_natCast]

private lemma addOffset_np (r c : ℕ) (hr : 0 < r) :
    addOffset r c (-1, 1) = some (r - 1, c + 1) := by
  unfold addOffset
  have h1 := int_ofNat_add_neg_one r hr
  have h2 := int_ofNat_add_one c
  rw [h1, h2]
  simp [Int.toNat_natCast]
  omega

private lemma addOffset_zn (r c : ℕ) (hc : 0 < c) :
    addOffset r c (0, -1) = some (r, c - 1) := by
  unfold addOffset
  have h2 := int_ofNat_add_neg_one c hc
  rw [h2]
  simp [Int.toNat_natCast]

private lemma addOffset_zp (r c : ℕ) :
    addOffset r c (0, 1) = some (r, c + 1) := by
  unfold addOffset
  have h2 := int_ofNat_add_one c
  rw [h2]
  simp [Int.toNat_natCast]
  omega

private lemma addOffset_pn (r c : ℕ) (hc : 0 < c) :
    addOffset r c (1, -1) = some (r + 1, c - 1) := by
  unfold addOffset
  have h1 := int_ofNat_add_one r
  have h2 := int_ofNat_add_neg_one c hc
  rw [h1, h2]
  simp [Int.toNat_natCast]
  omega

private lemma addOffset_pz (r c : ℕ) :
    addOffset r c (1, 0) = some (r + 1, c) := by
  unfold addOffset
  have h1 := int_ofNat_add_one r
  rw [h1]
  simp [Int.toNat_natCast]
  omega

private lemma addOffset_pp (r c : ℕ) :
    addOffset r c (1, 1) = some (r + 1, c + 1) := by
  unfold addOffset
  have h1 := int_ofNat_add_one r
  have h2 := int_ofNat_add_one c
  rw [h1, h2]
  simp [Int.toNat_natCast]
  omega

private lemma neighborTileInfo_fixed {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc dr dc : ℕ} (htr : tr < rows) (htc : tc < cols)
    (hdr : dr < 7) (hdc : dc < 7)
    (hb : isBoundaryCell dr dc = true) (hdir : boundaryDir? dr dc = none) :
    neighborTileInfo grid (8 * tr + dr) (8 * tc + dc) = some (true, false) := by
  unfold neighborTileInfo
  rw [coarsePosition_tile htr htc hdr hdc]
  simp [htr, htc, hb, hdir]

private lemma neighborTileInfo_port {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc dr dc : ℕ} {dir : Dir} (htr : tr < rows) (htc : tc < cols)
    (hdr : dr < 7) (hdc : dc < 7)
    (hb : isBoundaryCell dr dc = true) (hdir : boundaryDir? dr dc = some dir) :
    neighborTileInfo grid (8 * tr + dr) (8 * tc + dc) =
      some (!(grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active dir,
        (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active dir) := by
  unfold neighborTileInfo
  rw [coarsePosition_tile htr htc hdr hdc]
  simp [htr, htc, hb, hdir]

private lemma neighborTileInfo_gapCol {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc lr : ℕ} (htr : tr < rows) (htc : tc < cols) (hlr : lr < 7) :
    neighborTileInfo grid (8 * tr + lr) (8 * tc + 7) = none := by
  have hmod : (8 * tc + 7) % 8 = 7 := mod8_mul_add tc 7 (by omega)
  unfold neighborTileInfo
  simp [coarsePosition, hmod]

private lemma neighborTileInfo_gapRow {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc lc : ℕ} (htr : tr < rows) (htc : tc < cols) (hlc : lc < 7) :
    neighborTileInfo grid (8 * tr + 7) (8 * tc + lc) = none := by
  have hmod : (8 * tr + 7) % 8 = 7 := mod8_mul_add tr 7 (by omega)
  unfold neighborTileInfo
  simp [coarsePosition, hmod]

private lemma gapCounts_hcenter {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) (htd : tc + 1 < cols) :
    gapCounts grid (8 * tr + 3) (8 * tc + 7) =
      (4 + (if !(grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .right then 1 else 0) +
          (if !(grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩).active .left then 1 else 0),
        (if (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .right then 1 else 0) +
          (if (grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩).active .left then 1 else 0)) := by
  unfold gapCounts
  have hnn := addOffset_nn (8 * tr + 3) (8 * tc + 7) (by omega) (by omega)
  have hnz := addOffset_nz (8 * tr + 3) (8 * tc + 7) (by omega)
  have hnp := addOffset_np (8 * tr + 3) (8 * tc + 7) (by omega)
  have hzn := addOffset_zn (8 * tr + 3) (8 * tc + 7) (by omega)
  have hzp := addOffset_zp (8 * tr + 3) (8 * tc + 7)
  have hpn := addOffset_pn (8 * tr + 3) (8 * tc + 7) (by omega)
  have hpz := addOffset_pz (8 * tr + 3) (8 * tc + 7)
  have hpp := addOffset_pp (8 * tr + 3) (8 * tc + 7)
  have er0 : 8 * tr + 3 - 1 = 8 * tr + 2 := by omega
  have er1 : 8 * tr + 3 + 1 = 8 * tr + 4 := by omega
  have ec0 : 8 * tc + 7 - 1 = 8 * tc + 6 := by omega
  have ec1 : 8 * tc + 7 + 1 = 8 * tc + 8 := by omega
  have ecR : 8 * tc + 8 = 8 * (tc + 1) + 0 := by omega
  have n1 := neighborTileInfo_fixed grid (tr := tr) (tc := tc) (dr := 2) (dc := 6)
    htr htc (by decide) (by decide) (by decide) (by decide)
  have n2 := neighborTileInfo_gapCol grid (tr := tr) (tc := tc) (lr := 2)
    htr htc (by decide)
  have n3 := neighborTileInfo_fixed grid (tr := tr) (tc := tc + 1) (dr := 2) (dc := 0)
    htr htd (by decide) (by decide) (by decide) (by decide)
  have n4 := neighborTileInfo_port grid (tr := tr) (tc := tc) (dr := 3) (dc := 6)
    (dir := .right) htr htc (by decide) (by decide) (by decide) (by decide)
  have n5 := neighborTileInfo_port grid (tr := tr) (tc := tc + 1) (dr := 3) (dc := 0)
    (dir := .left) htr htd (by decide) (by decide) (by decide) (by decide)
  have n6 := neighborTileInfo_fixed grid (tr := tr) (tc := tc) (dr := 4) (dc := 6)
    htr htc (by decide) (by decide) (by decide) (by decide)
  have n7 := neighborTileInfo_gapCol grid (tr := tr) (tc := tc) (lr := 4)
    htr htc (by decide)
  have n8 := neighborTileInfo_fixed grid (tr := tr) (tc := tc + 1) (dr := 4) (dc := 0)
    htr htd (by decide) (by decide) (by decide) (by decide)
  simp only [neighborOffsets, List.foldl_cons, List.foldl_nil,
    hnn, hnz, hnp, hzn, hzp, hpn, hpz, hpp, er0, er1, ec0, ec1, ecR,
    n1, n2, n3, n4, n5, n6, n7, n8]
  cases hL : (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .right <;>
    cases hR : (grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩).active .left <;>
    simp_all

private lemma gapCounts_vcenter {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc : ℕ} (htr : tr < rows) (htb : tr + 1 < rows) (htc : tc < cols) :
    gapCounts grid (8 * tr + 7) (8 * tc + 3) =
      (4 + (if !(grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .bottom then 1 else 0) +
          (if !(grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩).active .top then 1 else 0),
        (if (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .bottom then 1 else 0) +
          (if (grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩).active .top then 1 else 0)) := by
  unfold gapCounts
  have hnn := addOffset_nn (8 * tr + 7) (8 * tc + 3) (by omega) (by omega)
  have hnz := addOffset_nz (8 * tr + 7) (8 * tc + 3) (by omega)
  have hnp := addOffset_np (8 * tr + 7) (8 * tc + 3) (by omega)
  have hzn := addOffset_zn (8 * tr + 7) (8 * tc + 3) (by omega)
  have hzp := addOffset_zp (8 * tr + 7) (8 * tc + 3)
  have hpn := addOffset_pn (8 * tr + 7) (8 * tc + 3) (by omega)
  have hpz := addOffset_pz (8 * tr + 7) (8 * tc + 3)
  have hpp := addOffset_pp (8 * tr + 7) (8 * tc + 3)
  have er0 : 8 * tr + 7 - 1 = 8 * tr + 6 := by omega
  have er1 : 8 * tr + 7 + 1 = 8 * (tr + 1) + 0 := by omega
  have ec0 : 8 * tc + 3 - 1 = 8 * tc + 2 := by omega
  have ec1 : 8 * tc + 3 + 1 = 8 * tc + 4 := by omega
  have n1 := neighborTileInfo_fixed grid (tr := tr) (tc := tc) (dr := 6) (dc := 2)
    htr htc (by decide) (by decide) (by decide) (by decide)
  have n2 := neighborTileInfo_port grid (tr := tr) (tc := tc) (dr := 6) (dc := 3)
    (dir := .bottom) htr htc (by decide) (by decide) (by decide) (by decide)
  have n3 := neighborTileInfo_fixed grid (tr := tr) (tc := tc) (dr := 6) (dc := 4)
    htr htc (by decide) (by decide) (by decide) (by decide)
  have n4 := neighborTileInfo_gapRow grid (tr := tr) (tc := tc) (lc := 2)
    htr htc (by decide)
  have n5 := neighborTileInfo_gapRow grid (tr := tr) (tc := tc) (lc := 3)
    htr htc (by decide)
  have n6 := neighborTileInfo_gapRow grid (tr := tr) (tc := tc) (lc := 4)
    htr htc (by decide)
  have n7 := neighborTileInfo_fixed grid (tr := tr + 1) (tc := tc) (dr := 0) (dc := 2)
    htb htc (by decide) (by decide) (by decide) (by decide)
  have n8 := neighborTileInfo_port grid (tr := tr + 1) (tc := tc) (dr := 0) (dc := 3)
    (dir := .top) htb htc (by decide) (by decide) (by decide) (by decide)
  have n9 := neighborTileInfo_fixed grid (tr := tr + 1) (tc := tc) (dr := 0) (dc := 4)
    htb htc (by decide) (by decide) (by decide) (by decide)
  simp only [neighborOffsets, List.foldl_cons, List.foldl_nil,
    hnn, hnz, hnp, hzn, hzp, hpn, hpz, hpp, er0, er1, ec0, ec1,
    n1, n2, n3, n4, n5, n6, n7, n8, n9]
  cases hT : (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .bottom <;>
    cases hB : (grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩).active .top <;>
    simp_all

private lemma gapClueNat_hcenter {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) (htd : tc + 1 < cols) :
    gapClueNat grid (8 * tr + 3) (8 * tc + 7) =
      match (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .right,
          (grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩).active .left with
      | false, false => 6
      | true, true => 5
      | _, _ => 7 := by
  unfold gapClueNat
  have hr : (8 * tr + 3) % 8 = 3 := mod8_mul_add tr 3 (by omega)
  have hc : (8 * tc + 7) % 8 = 7 := mod8_mul_add tc 7 (by omega)
  have hrd : (8 * tr + 3) / 8 = tr := div8_mul_add tr 3 (by omega)
  have hcd : (8 * tc + 7) / 8 = tc := div8_mul_add tc 7 (by omega)
  simp only [hr, hc, hrd, hcd, htr, htc, htd, and_self, if_false, ite_true]
  cases hL : (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .right <;>
    cases hR : (grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩).active .left <;>
    simp_all [gluePairValue]

private lemma gapClueNat_vcenter {rows cols : ℕ} (grid : Grid rows cols)
    {tr tc : ℕ} (htr : tr < rows) (htb : tr + 1 < rows) (htc : tc < cols) :
    gapClueNat grid (8 * tr + 7) (8 * tc + 3) =
      match (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .bottom,
          (grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩).active .top with
      | false, false => 6
      | true, true => 5
      | _, _ => 7 := by
  unfold gapClueNat
  have hr : (8 * tr + 7) % 8 = 7 := mod8_mul_add tr 7 (by omega)
  have hc : (8 * tc + 3) % 8 = 3 := mod8_mul_add tc 3 (by omega)
  have hrd : (8 * tr + 7) / 8 = tr := div8_mul_add tr 7 (by omega)
  have hcd : (8 * tc + 3) / 8 = tc := div8_mul_add tc 3 (by omega)
  simp only [hr, hc, hrd, hcd, htr, htb, htc, and_self, if_false, ite_true]
  cases hT : (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩).active .bottom <;>
    cases hB : (grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩).active .top <;>
    simp_all [gluePairValue]

private lemma boundaryFrameFixed_getD {mines : List Bool}
    (hf : boundaryFrameFixed mines) {idx : ℕ} (hidx : idx < 49)
    (hb : isBorderFin ⟨idx, hidx⟩ = true) (hmid : idx ∉ [3, 21, 27, 45]) :
    mines.getD idx false = true :=
  (bit_eq_one_iff mines idx).1 (hf ⟨idx, hidx⟩ hb hmid)

private lemma cellBitAt_port_right (mines : List Bool) :
    cellBitAt 7 mines 3 6 = (portBits mines).right.toNat := by
  unfold cellBitAt portBits
  cases mines.getD 27 false <;> rfl

private lemma cellBitAt_port_left (mines : List Bool) :
    cellBitAt 7 mines 3 0 = (portBits mines).left.toNat := by
  unfold cellBitAt portBits
  cases mines.getD 21 false <;> rfl

private lemma cellBitAt_port_bottom (mines : List Bool) :
    cellBitAt 7 mines 6 3 = (portBits mines).bottom.toNat := by
  unfold cellBitAt portBits
  cases mines.getD 45 false <;> rfl

private lemma cellBitAt_port_top (mines : List Bool) :
    cellBitAt 7 mines 0 3 = (portBits mines).top.toNat := by
  unfold cellBitAt portBits
  cases mines.getD 3 false <;> rfl

private lemma gap_cell_no_mine {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols)
    (hgap : coarsePosition r c = none) :
    mines.getD (r * (renderGrid grid).cols + c) false = false := by
  let W := (renderGrid grid).cols
  have hWpos : 0 < W := by omega
  have hlt : r * W + c < (renderGrid grid).cells.length := by
    rw [renderGrid_cells_length]
    change r * W + c < (renderGrid grid).rows * W
    calc
      r * W + c < r * W + W := Nat.add_lt_add_left hc _
      _ = (r + 1) * W := by ring
      _ ≤ (renderGrid grid).rows * W := Nat.mul_le_mul_right W (by omega)
  have hdiv : (r * W + c) / W = r := div_mul_add_of_lt W r c hWpos hc
  have hmod : (r * W + c) % W = c := mod_mul_add_of_lt W r c hc
  have hcell : (renderGrid grid).cells[r * W + c]'hlt = fineCell grid r c := by
    rw [renderGrid_cells_getElem]
    change fineCell grid ((r * W + c) / W) ((r * W + c) % W) = fineCell grid r c
    rw [hdiv, hmod]
  have hclue : (renderGrid grid).cells[r * W + c]'hlt =
      .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩ := by
    rw [hcell]
    unfold fineCell
    rw [hgap]
  have hmatch := hglobal.2 (r * W + c) hlt
  rw [hclue] at hmatch
  simp only at hmatch
  simpa [Board.hasMine] using hmatch.1

private lemma adjacentMines_hcenter {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) (htd : tc + 1 < cols)
    (hwfL : wellFormedTile (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩))
    (hwfR : wellFormedTile (grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩)) :
    (renderGrid grid).adjacentMines mines (8 * tr + 3) (8 * tc + 7) =
      4 + (portBits (tileMines (rows := rows) (cols := cols) mines tr tc)).right.toNat +
        (portBits (tileMines (rows := rows) (cols := cols) mines tr (tc + 1))).left.toNat := by
  rw [adjacentMines_eq_eight (renderGrid grid) mines
    (by omega)
    (by simp [renderGrid]; omega)
    (by omega)
    (by simp [renderGrid]; omega)]
  have hRm1 : 8 * tr + 3 - 1 = 8 * tr + 2 := by omega
  have hRp1 : 8 * tr + 3 + 1 = 8 * tr + 4 := by omega
  have hCm1 : 8 * tc + 7 - 1 = 8 * tc + 6 := by omega
  have hCp1 : 8 * tc + 7 + 1 = 8 * tc + 8 := by omega
  have hCpR : 8 * tc + 8 = 8 * (tc + 1) + 0 := by omega
  simp only [hRm1, hRp1, hCm1, hCp1, hCpR]
  let tl := grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩
  let tr' := grid.tile ⟨tr, htr⟩ ⟨tc + 1, htd⟩
  let ml := tileMines (rows := rows) (cols := cols) mines tr tc
  let mr := tileMines (rows := rows) (cols := cols) mines tr (tc + 1)
  have hmlLen : ml.length = 49 := tileMines_length mines tr tc
  have hmrLen : mr.length = 49 := tileMines_length mines tr (tc + 1)
  have hconsL := tileMines_assignmentConsistent grid mines hglobal htr htc hwfL
  have hconsR := tileMines_assignmentConsistent grid mines hglobal htr htd hwfR
  have hframeL := tileBoard_frameFixed_of_assignment tl ml hmlLen hconsL
  have hframeR := tileBoard_frameFixed_of_assignment tr' mr hmrLen hconsR
  have hgap1 : coarsePosition (8 * tr + 2) (8 * tc + 7) = none := by
    have hm := mod8_mul_add tc 7 (by omega)
    simp [coarsePosition, hm]
  have hgap2 : coarsePosition (8 * tr + 4) (8 * tc + 7) = none := by
    have hm := mod8_mul_add tc 7 (by omega)
    simp [coarsePosition, hm]
  have hgapm1 : mines.getD ((8 * tr + 2) * (renderGrid grid).cols + (8 * tc + 7)) false = false :=
    gap_cell_no_mine grid mines hglobal
      (by simp [renderGrid]; omega)
      (by simp [renderGrid]; omega) hgap1
  have hgapm2 : mines.getD ((8 * tr + 4) * (renderGrid grid).cols + (8 * tc + 7)) false = false :=
    gap_cell_no_mine grid mines hglobal
      (by simp [renderGrid]; omega)
      (by simp [renderGrid]; omega) hgap2
  have hgapz1 : cellBitAt (renderGrid grid).cols mines (8 * tr + 2) (8 * tc + 7) = 0 := by
    simpa [cellBitAt, List.getD_eq_getElem?_getD] using hgapm1
  have hgapz2 : cellBitAt (renderGrid grid).cols mines (8 * tr + 4) (8 * tc + 7) = 0 := by
    simpa [cellBitAt, List.getD_eq_getElem?_getD] using hgapm2
  rw [cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 2) (dc := 6) (by decide) (by decide),
    hgapz1,
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc + 1) (dr := 2) (dc := 0) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 3) (dc := 6) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc + 1) (dr := 3) (dc := 0) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 4) (dc := 6) (by decide) (by decide),
    hgapz2,
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc + 1) (dr := 4) (dc := 0) (by decide) (by decide)]
  have hL26 : cellBitAt 7 ml 2 6 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeL (idx := 20) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if ml.getD 20 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hL46 : cellBitAt 7 ml 4 6 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeL (idx := 34) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if ml.getD 34 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hR20 : cellBitAt 7 mr 2 0 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeR (idx := 14) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mr.getD 14 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hR40 : cellBitAt 7 mr 4 0 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeR (idx := 28) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mr.getD 28 false then 1 else 0) = 1
    rw [hgt]
    rfl
  rw [hL26, hL46, hR20, hR40, cellBitAt_port_right ml, cellBitAt_port_left mr]
  dsimp [ml, mr]
  omega

private lemma adjacentMines_vcenter {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {tr tc : ℕ} (htr : tr < rows) (htb : tr + 1 < rows) (htc : tc < cols)
    (hwfT : wellFormedTile (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩))
    (hwfB : wellFormedTile (grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩)) :
    (renderGrid grid).adjacentMines mines (8 * tr + 7) (8 * tc + 3) =
      4 + (portBits (tileMines (rows := rows) (cols := cols) mines tr tc)).bottom.toNat +
        (portBits (tileMines (rows := rows) (cols := cols) mines (tr + 1) tc)).top.toNat := by
  rw [adjacentMines_eq_eight (renderGrid grid) mines
    (by omega)
    (by simp [renderGrid]; omega)
    (by omega)
    (by simp [renderGrid]; omega)]
  have hRm1 : 8 * tr + 7 - 1 = 8 * tr + 6 := by omega
  have hRp1 : 8 * tr + 7 + 1 = 8 * (tr + 1) + 0 := by omega
  have hCm1 : 8 * tc + 3 - 1 = 8 * tc + 2 := by omega
  have hCp1 : 8 * tc + 3 + 1 = 8 * tc + 4 := by omega
  simp only [hRm1, hRp1, hCm1, hCp1]
  let tt := grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩
  let tb := grid.tile ⟨tr + 1, htb⟩ ⟨tc, htc⟩
  let mt := tileMines (rows := rows) (cols := cols) mines tr tc
  let mb := tileMines (rows := rows) (cols := cols) mines (tr + 1) tc
  have hmtLen : mt.length = 49 := tileMines_length mines tr tc
  have hmbLen : mb.length = 49 := tileMines_length mines (tr + 1) tc
  have hconsT := tileMines_assignmentConsistent grid mines hglobal htr htc hwfT
  have hconsB := tileMines_assignmentConsistent grid mines hglobal htb htc hwfB
  have hframeT := tileBoard_frameFixed_of_assignment tt mt hmtLen hconsT
  have hframeB := tileBoard_frameFixed_of_assignment tb mb hmbLen hconsB
  have hgap1 : coarsePosition (8 * tr + 7) (8 * tc + 2) = none := by
    have hm := mod8_mul_add tr 7 (by omega)
    simp [coarsePosition, hm]
  have hgap2 : coarsePosition (8 * tr + 7) (8 * tc + 4) = none := by
    have hm := mod8_mul_add tr 7 (by omega)
    simp [coarsePosition, hm]
  have hgapm1 : mines.getD ((8 * tr + 7) * (renderGrid grid).cols + (8 * tc + 2)) false = false :=
    gap_cell_no_mine grid mines hglobal
      (by simp [renderGrid]; omega)
      (by simp [renderGrid]; omega) hgap1
  have hgapm2 : mines.getD ((8 * tr + 7) * (renderGrid grid).cols + (8 * tc + 4)) false = false :=
    gap_cell_no_mine grid mines hglobal
      (by simp [renderGrid]; omega)
      (by simp [renderGrid]; omega) hgap2
  have hgapz1 : cellBitAt (renderGrid grid).cols mines (8 * tr + 7) (8 * tc + 2) = 0 := by
    simpa [cellBitAt, List.getD_eq_getElem?_getD] using hgapm1
  have hgapz2 : cellBitAt (renderGrid grid).cols mines (8 * tr + 7) (8 * tc + 4) = 0 := by
    simpa [cellBitAt, List.getD_eq_getElem?_getD] using hgapm2
  rw [cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 6) (dc := 2) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 6) (dc := 3) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr) (tc := tc) (dr := 6) (dc := 4) (by decide) (by decide),
    hgapz1,
    hgapz2,
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr + 1) (tc := tc) (dr := 0) (dc := 2) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr + 1) (tc := tc) (dr := 0) (dc := 3) (by decide) (by decide),
    cellBitAt_render_tile_width (rows := rows) (cols := cols) (grid := grid)
        (mines := mines) (tr := tr + 1) (tc := tc) (dr := 0) (dc := 4) (by decide) (by decide)]
  have hT62 : cellBitAt 7 mt 6 2 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeT (idx := 44) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mt.getD 44 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hT64 : cellBitAt 7 mt 6 4 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeT (idx := 46) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mt.getD 46 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hB02 : cellBitAt 7 mb 0 2 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeB (idx := 2) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mb.getD 2 false then 1 else 0) = 1
    rw [hgt]
    rfl
  have hB04 : cellBitAt 7 mb 0 4 = 1 := by
    have hgt := boundaryFrameFixed_getD hframeB (idx := 4) (by decide) (by decide) (by decide)
    unfold cellBitAt
    change (if mb.getD 4 false then 1 else 0) = 1
    rw [hgt]
    rfl
  rw [hT62, hT64, hB02, hB04, cellBitAt_port_bottom mt, cellBitAt_port_top mb]
  dsimp [mt, mb]
  omega

/-! ## Assembling a consistent global mine assignment from coarse models -/

section Assembly

variable {rows cols : ℕ}

noncomputable def localMinesFor (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) (tr tc : ℕ) : List Bool :=
  if htr : tr < rows then
    if htc : tc < cols then
      Classical.choose
        (tileBoard_complete_any (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)
          (tileBoard_fullRel_extendPorts (hsat.1 ⟨tr, htr⟩ ⟨tc, htc⟩)))
    else []
  else []

private lemma localMinesFor_spec (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    (localMinesFor grid bits hsat tr tc).length = 49 ∧
      (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)).AssignmentConsistent
        (localMinesFor grid bits hsat tr tc) ∧
      portBits (localMinesFor grid bits hsat tr tc) =
        fullPorts (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩) (bits ⟨tr, htr⟩ ⟨tc, htc⟩) := by
  unfold localMinesFor
  simp only [dif_pos htr, dif_pos htc]
  exact Classical.choose_spec
    (tileBoard_complete_any (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)
      (tileBoard_fullRel_extendPorts (hsat.1 ⟨tr, htr⟩ ⟨tc, htc⟩)))

lemma localMinesFor_length (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    (localMinesFor grid bits hsat tr tc).length = 49 :=
  (localMinesFor_spec grid bits hsat htr htc).1

lemma localMinesFor_consistent (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)).AssignmentConsistent
      (localMinesFor grid bits hsat tr tc) :=
  (localMinesFor_spec grid bits hsat htr htc).2.1

lemma localMinesFor_ports (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    portBits (localMinesFor grid bits hsat tr tc) =
      fullPorts (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩) (bits ⟨tr, htr⟩ ⟨tc, htc⟩) :=
  (localMinesFor_spec grid bits hsat htr htc).2.2

noncomputable def assembledGlobalMine (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) (r c : ℕ) : Bool :=
  match coarsePosition r c with
  | some ((tr, tc), (dr, dc)) =>
      if h : tr < rows ∧ tc < cols then
        (localMinesFor grid bits hsat tr tc).getD (dr * 7 + dc) false
      else false
  | none => false

noncomputable def assembledMines (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) : List Bool :=
  List.ofFn fun i : Fin (renderGrid grid).cells.length =>
    assembledGlobalMine grid bits hsat
      (i.val / (renderGrid grid).cols) (i.val % (renderGrid grid).cols)

@[simp] theorem assembledMines_length (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) :
    (assembledMines grid bits hsat).length = (renderGrid grid).cells.length := by
  simp [assembledMines]

theorem assembledMines_getD (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {idx : ℕ}
    (hidx : idx < (renderGrid grid).cells.length) :
    (assembledMines grid bits hsat).getD idx false =
      assembledGlobalMine grid bits hsat
        (idx / (renderGrid grid).cols) (idx % (renderGrid grid).cols) := by
  have h' : idx < (assembledMines grid bits hsat).length := by
    simpa [assembledMines] using hidx
  rw [List.getD_eq_getElem?_getD]
  simp only [assembledMines, List.getElem?_ofFn, dite_eq_left hidx]
  rfl

private lemma assembledMines_getD_coord (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols) :
    (assembledMines grid bits hsat).getD (r * (renderGrid grid).cols + c) false =
      assembledGlobalMine grid bits hsat r c := by
  let W := (renderGrid grid).cols
  have hW : 0 < W := by omega
  have hlt : r * W + c < (renderGrid grid).cells.length := by
    rw [renderGrid_cells_length]
    change r * W + c < (renderGrid grid).rows * W
    calc
      r * W + c < r * W + W := Nat.add_lt_add_left hc _
      _ = (r + 1) * W := by ring
      _ ≤ (renderGrid grid).rows * W := Nat.mul_le_mul_right W (by omega)
  have hdiv : (r * W + c) / W = r := div_mul_add_of_lt W r c hW hc
  have hmod : (r * W + c) % W = c := mod_mul_add_of_lt W r c hc
  rw [assembledMines_getD grid bits hsat hlt]
  dsimp [W] at hdiv hmod
  rw [hdiv, hmod]

lemma assembledGlobalMine_tile (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {tr tc dr dc : ℕ}
    (htr : tr < rows) (htc : tc < cols) (hdr : dr < 7) (hdc : dc < 7) :
    assembledGlobalMine grid bits hsat (8 * tr + dr) (8 * tc + dc) =
      (localMinesFor grid bits hsat tr tc).getD (dr * 7 + dc) false := by
  unfold assembledGlobalMine
  rw [coarsePosition_tile htr htc hdr hdc]
  simp [htr, htc]

lemma assembledGlobalMine_gap (grid : Grid rows cols) (bits : PortAssignment grid)
    (hsat : grid.Satisfies bits) {r c : ℕ} (hgap : coarsePosition r c = none) :
    assembledGlobalMine grid bits hsat r c = false := by
  unfold assembledGlobalMine
  rw [hgap]

private lemma offsetMine_assembled_tile (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {tr tc dr dc : ℕ} (htr : tr < rows) (htc : tc < cols)
    (hdr : dr < 7) (hdc : dc < 7) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat)
        (some (8 * tr + dr)) (some (8 * tc + dc)) =
      cellBitAt 7 (localMinesFor grid bits hsat tr tc) dr dc := by
  have hRlt : 8 * tr + dr < (renderGrid grid).rows := by
    dsimp [renderGrid]
    omega
  have hClt : 8 * tc + dc < (renderGrid grid).cols := by
    dsimp [renderGrid]
    omega
  unfold offsetMine cellBitAt
  simp only [hRlt, hClt, true_and, ite_true]
  rw [assembledMines_getD_coord grid bits hsat hRlt hClt,
    assembledGlobalMine_tile grid bits hsat htr htc hdr hdc]

private lemma offsetMine_assembled_gap (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols)
    (hgap : coarsePosition r c = none) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat) (some r) (some c) = 0 := by
  unfold offsetMine
  simp only [hr, hc, true_and, ite_true]
  rw [assembledMines_getD_coord grid bits hsat hr hc,
    assembledGlobalMine_gap grid bits hsat hgap]
  rfl

private lemma neighborCoord_zero_pos {x : ℕ} (hx : 0 < x) :
    neighborCoord x 0 = some (x - 1) := by
  simp [neighborCoord, Nat.ne_of_gt hx]

private lemma neighborCoord_one (x : ℕ) : neighborCoord x 1 = some x := rfl

private lemma neighborCoord_two (x : ℕ) : neighborCoord x 2 = some (x + 1) := by
  simp [neighborCoord]

end Assembly

/-! ## Soundness: extracting a coarse model from a consistent board -/

section Soundness

variable {rows cols : ℕ}

private lemma offsetMine_le_one (b : Board) (mines : List Bool)
    (nr nc : Option ℕ) : offsetMine b mines nr nc ≤ 1 := by
  cases nr with
  | none => simp [offsetMine]
  | some r =>
      cases nc with
      | none => simp [offsetMine]
      | some c =>
          dsimp [offsetMine]
          split_ifs <;> decide

private lemma coarsePosition_row_gap {r c : ℕ} (h : r % 8 = 7) :
    coarsePosition r c = none := by
  simp [coarsePosition, h]

private lemma coarsePosition_col_gap {r c : ℕ} (h : c % 8 = 7) :
    coarsePosition r c = none := by
  simp [coarsePosition, h]

private lemma mod8_pred_eq_seven {n : ℕ} (h : 0 < n) :
    (8 * n - 1) % 8 = 7 := by
  have h' : 8 * n - 1 = 8 * (n - 1) + 7 := by omega
  rw [h', mod8_mul_add (n - 1) 7 (by decide)]

private lemma neighborCoord_eight_mul_zero (n : ℕ) :
    neighborCoord (8 * n) 0 = if n = 0 then none else some (8 * n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
      simp [neighborCoord, Nat.succ_ne_zero]

private lemma fineCell_gap (grid : Grid rows cols) {r c : ℕ}
    (hgap : coarsePosition r c = none) :
    fineCell grid r c =
      .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩ := by
  unfold fineCell
  rw [hgap]

private lemma gap_cell_adjacent_eq {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols)
    (hgap : coarsePosition r c = none) :
    (renderGrid grid).adjacentMines mines r c = gapClueNat grid r c % 9 := by
  let W := (renderGrid grid).cols
  have hWpos : 0 < W := by omega
  have hlt : r * W + c < (renderGrid grid).cells.length := by
    rw [renderGrid_cells_length]
    change r * W + c < (renderGrid grid).rows * W
    calc
      r * W + c < r * W + W := Nat.add_lt_add_left hc _
      _ = (r + 1) * W := by ring
      _ ≤ (renderGrid grid).rows * W := Nat.mul_le_mul_right W (by omega)
  have hdiv : (r * W + c) / W = r := div_mul_add_of_lt W r c hWpos hc
  have hmod : (r * W + c) % W = c := mod_mul_add_of_lt W r c hc
  have hcell : (renderGrid grid).cells[r * W + c]'hlt = fineCell grid r c := by
    rw [renderGrid_cells_getElem]
    change fineCell grid ((r * W + c) / W) ((r * W + c) % W) = fineCell grid r c
    rw [hdiv, hmod]
  have hclue : (renderGrid grid).cells[r * W + c]'hlt =
      .clue ⟨gapClueNat grid r c % 9, Nat.mod_lt _ (by decide)⟩ := by
    rw [hcell]
    exact fineCell_gap grid hgap
  have hmatch := hglobal.2 (r * W + c) hlt
  rw [hclue] at hmatch
  simp only [Board.hasMine] at hmatch
  have hcount := hmatch.2
  rw [show (renderGrid grid).cols = W from rfl, hdiv, hmod] at hcount
  exact hcount

private lemma offsetMine_zero_of_gap {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols)
    (hgap : coarsePosition r c = none) :
    offsetMine (renderGrid grid) mines (some r) (some c) = 0 := by
  unfold offsetMine
  simp only [hr, hc, true_and]
  rw [gap_cell_no_mine grid mines hglobal hr hc hgap]
  rfl

/-- A diagonal turn has no consistent concrete tile, so global consistency
rules it out by examining the top-left `4` clue of `impossible7`. -/
private lemma wellFormedTile_of_global_assignment {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    wellFormedTile (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩) := by
  cases htile : grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩ with
  | empty => trivial
  | terminal d => trivial
  | straight axis => trivial
  | turn d₁ d₂ =>
      intro hd
      subst hd
      let W := (renderGrid grid).cols
      let R := 8 * tr
      let C := 8 * tc
      let G := R * W + C
      have hWpos : 0 < W := by dsimp [W, renderGrid]; omega
      have hRlt : R < (renderGrid grid).rows := by dsimp [R, renderGrid]; omega
      have hClt : C < W := by dsimp [C, W, renderGrid]; omega
      have hR0 : R < (renderGrid grid).rows := hRlt
      have hC0 : C < (renderGrid grid).cols := hClt
      have hGlt : G < (renderGrid grid).cells.length := by
        rw [renderGrid_cells_length]
        change R * W + C < (renderGrid grid).rows * W
        calc
          R * W + C < R * W + W := Nat.add_lt_add_left hClt _
          _ = (R + 1) * W := by ring
          _ ≤ (renderGrid grid).rows * W := Nat.mul_le_mul_right W (by omega)
      have hdiv : G / W = R := div_mul_add_of_lt W R C hWpos hClt
      have hmod : G % W = C := mod_mul_add_of_lt W R C hClt
      have hcell : (renderGrid grid).cells[G]'hGlt = .clue ⟨4, by decide⟩ := by
        rw [renderGrid_cells_getElem]
        change fineCell grid (G / W) (G % W) = .clue ⟨4, by decide⟩
        rw [hdiv, hmod]
        unfold fineCell
        have hcoarse : coarsePosition R C = some ((tr, tc), (0, 0)) := by
          dsimp [R, C]
          exact coarsePosition_tile (dr := 0) (dc := 0) htr htc (by decide) (by decide)
        rw [hcoarse]
        simp only [htr, htc, and_self, dite_eq_left]
        change get7 (tileBoard (grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩)) 0 0 =
          .clue ⟨4, by decide⟩
        rw [htile]
        simp [get7, tileBoard, impossible7]
      have hmatch := hglobal.2 G hGlt
      rw [hcell] at hmatch
      simp only [Board.hasMine] at hmatch
      have hfour := hmatch.2
      rw [adjacentMines_eq_offsets] at hfour
      rw [show (renderGrid grid).cols = W from rfl, hdiv, hmod] at hfour
      simp only [neighborCoord_one, neighborCoord_two] at hfour
      have hup : ∀ nc : Option ℕ, offsetMine (renderGrid grid) mines
          (neighborCoord R 0) nc = 0 := by
        intro nc
        cases nc with
        | none => simp [offsetMine]
        | some c =>
            dsimp [R]
            rw [neighborCoord_eight_mul_zero]
            by_cases htr0 : tr = 0
            · simp [htr0, offsetMine]
            · simp only [htr0, ↓reduceIte]
              by_cases hc' : c < (renderGrid grid).cols
              · exact offsetMine_zero_of_gap grid mines hglobal
                  (r := 8 * tr - 1) (c := c)
                  (by dsimp [renderGrid]; omega) hc'
                  (coarsePosition_row_gap (mod8_pred_eq_seven (by omega)))
              · unfold offsetMine
                simp [hc']
      have hleft : ∀ nr : Option ℕ, offsetMine (renderGrid grid) mines
          nr (neighborCoord C 0) = 0 := by
        intro nr
        cases nr with
        | none => simp [offsetMine]
        | some r =>
            dsimp [C]
            rw [neighborCoord_eight_mul_zero]
            by_cases htc0 : tc = 0
            · simp [htc0, offsetMine]
            · simp only [htc0, ↓reduceIte]
              by_cases hr' : r < (renderGrid grid).rows
              · exact offsetMine_zero_of_gap grid mines hglobal
                  (r := r) (c := 8 * tc - 1)
                  hr' (by dsimp [renderGrid]; omega)
                  (coarsePosition_col_gap (mod8_pred_eq_seven (by omega)))
              · unfold offsetMine
                simp [hr']
      rw [hup (neighborCoord C 0), hup (some C), hup (some (C + 1)),
        hleft (some R), hleft (some (R + 1))] at hfour
      have hb1 := offsetMine_le_one (renderGrid grid) mines
        (some R) (some (C + 1))
      have hb2 := offsetMine_le_one (renderGrid grid) mines
        (some (R + 1)) (some C)
      have hb3 := offsetMine_le_one (renderGrid grid) mines
        (some (R + 1)) (some (C + 1))
      omega
  | split => trivial
  | clause missing => trivial

private lemma bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- The coarse port assignment extracted from a consistent rendered board. -/
private def extractedBits {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) : PortAssignment grid :=
  fun r c =>
    portBits (tileMines (rows := rows) (cols := cols) mines r.val c.val)

private lemma horizontal_gap_ok_of_global {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    (hwf : ∀ r c, wellFormedTile (grid.tile r c))
    (r : Fin rows) (c d : Fin cols) :
    grid.HGapOK (extractedBits grid mines) r c d := by
  intro hcd
  have htd : c.val + 1 < cols := by
    have := d.isLt
    omega
  have hdval : d.val = c.val + 1 := by omega
  let bL := (extractedBits grid mines r c).right
  let bR := (extractedBits grid mines r d).left
  have hadj := adjacentMines_hcenter grid mines hglobal (tr := r.val) (tc := c.val)
    r.isLt c.isLt htd (hwf r c) (by
      have hd' : (⟨c.val + 1, htd⟩ : Fin cols) = d := Fin.ext hdval.symm
      simpa [hd'] using hwf r d)
  have hclue := gap_cell_adjacent_eq grid mines hglobal
    (r := 8 * r.val + 3) (c := 8 * c.val + 7)
    (by simp [renderGrid]; omega)
    (by simp [renderGrid]; omega)
    (by
      have hm : (8 * c.val + 7) % 8 = 7 := mod8_mul_add c.val 7 (by decide)
      simp [coarsePosition, hm])
  rw [gapClueNat_hcenter grid r.isLt c.isLt htd] at hclue
  have hd' : (⟨c.val + 1, htd⟩ : Fin cols) = d := Fin.ext hdval.symm
  have hrfin : (⟨r.val, r.isLt⟩ : Fin rows) = r := Fin.ext rfl
  have hcfin : (⟨c.val, c.isLt⟩ : Fin cols) = c := Fin.ext rfl
  rw [hd'] at hclue
  rw [hrfin, hcfin] at hclue
  have hclue' :
      4 + (portBits (tileMines (rows := rows) (cols := cols) mines r.val c.val)).right.toNat +
        (portBits (tileMines (rows := rows) (cols := cols) mines r.val (c.val + 1))).left.toNat =
        (match (grid.tile r c).active .right, (grid.tile r d).active .left with
         | false, false => 6
         | true, true => 5
         | _, _ => 7) % 9 := by
    rw [← hadj]
    exact hclue
  have hbitsR :
      (portBits (tileMines (rows := rows) (cols := cols) mines r.val (c.val + 1))).left = bR := by
    dsimp [bR, extractedBits]
    rw [hdval]
  have hbitsL :
      (portBits (tileMines (rows := rows) (cols := cols) mines r.val c.val)).right = bL := rfl
  rw [hbitsL, hbitsR] at hclue'
  cases hL : (grid.tile r c).active .right <;>
    cases hR : (grid.tile r d).active .left
  · rw [hL, hR] at hclue'
    norm_num at hclue'
    dsimp [bL, bR] at hclue'
    refine ⟨by simp [hL, hR], ?_⟩
    intro htrue
    simp [hL] at htrue
  · rw [hL, hR] at hclue'
    norm_num at hclue'
    dsimp [bL, bR] at hclue'
    have hbL : (extractedBits grid mines r c).right.toNat ≤ 1 :=
      bool_toNat_le_one _
    have hbR : (extractedBits grid mines r d).left.toNat ≤ 1 :=
      bool_toNat_le_one _
    omega
  · rw [hL, hR] at hclue'
    norm_num at hclue'
    dsimp [bL, bR] at hclue'
    have hbL : (extractedBits grid mines r c).right.toNat ≤ 1 :=
      bool_toNat_le_one _
    have hbR : (extractedBits grid mines r d).left.toNat ≤ 1 :=
      bool_toNat_le_one _
    omega
  · rw [hL, hR] at hclue'
    norm_num at hclue'
    dsimp [bL, bR] at hclue'
    refine ⟨by simp [hL, hR], ?_⟩
    intro _
    unfold ExactlyOne
    omega

private lemma vertical_gap_ok_of_global {rows cols : ℕ} (grid : Grid rows cols)
    (mines : List Bool) (hglobal : (renderGrid grid).AssignmentConsistent mines)
    (hwf : ∀ r c, wellFormedTile (grid.tile r c))
    (r s : Fin rows) (c : Fin cols) :
    grid.VGapOK (extractedBits grid mines) r s c := by
  intro hrs
  have htb : r.val + 1 < rows := by
    have := s.isLt
    omega
  have hsval : s.val = r.val + 1 := by omega
  let bT := (extractedBits grid mines r c).bottom
  let bB := (extractedBits grid mines s c).top
  have hadj := adjacentMines_vcenter grid mines hglobal (tr := r.val) (tc := c.val)
    r.isLt htb c.isLt (hwf r c) (by
      have hs : (⟨r.val + 1, htb⟩ : Fin rows) = s := Fin.ext hsval.symm
      simpa [hs] using hwf s c)
  have hclue := gap_cell_adjacent_eq grid mines hglobal
    (r := 8 * r.val + 7) (c := 8 * c.val + 3)
    (by simp [renderGrid]; omega)
    (by simp [renderGrid]; omega)
    (by
      have hm : (8 * r.val + 7) % 8 = 7 := mod8_mul_add r.val 7 (by decide)
      simp [coarsePosition, hm])
  rw [gapClueNat_vcenter grid r.isLt htb c.isLt] at hclue
  have hs : (⟨r.val + 1, htb⟩ : Fin rows) = s := Fin.ext hsval.symm
  have hrfin : (⟨r.val, r.isLt⟩ : Fin rows) = r := Fin.ext rfl
  have hcfin : (⟨c.val, c.isLt⟩ : Fin cols) = c := Fin.ext rfl
  rw [hs] at hclue
  rw [hrfin, hcfin] at hclue
  have hclue' :
      4 + (portBits (tileMines (rows := rows) (cols := cols) mines r.val c.val)).bottom.toNat +
        (portBits (tileMines (rows := rows) (cols := cols) mines (r.val + 1) c.val)).top.toNat =
        (match (grid.tile r c).active .bottom, (grid.tile s c).active .top with
         | false, false => 6
         | true, true => 5
         | _, _ => 7) % 9 := by
    rw [← hadj]
    exact hclue
  have hbitsB :
      (portBits (tileMines (rows := rows) (cols := cols) mines (r.val + 1) c.val)).top = bB := by
    dsimp [bB, extractedBits]
    rw [hsval]
  have hbitsT :
      (portBits (tileMines (rows := rows) (cols := cols) mines r.val c.val)).bottom = bT := rfl
  rw [hbitsT, hbitsB] at hclue'
  cases hT : (grid.tile r c).active .bottom <;>
    cases hB : (grid.tile s c).active .top
  · rw [hT, hB] at hclue'
    norm_num at hclue'
    dsimp [bT, bB] at hclue'
    refine ⟨by simp [hT, hB], ?_⟩
    intro htrue
    simp [hT] at htrue
  · rw [hT, hB] at hclue'
    norm_num at hclue'
    dsimp [bT, bB] at hclue'
    have hbT : (extractedBits grid mines r c).bottom.toNat ≤ 1 :=
      bool_toNat_le_one _
    have hbB : (extractedBits grid mines s c).top.toNat ≤ 1 :=
      bool_toNat_le_one _
    omega
  · rw [hT, hB] at hclue'
    norm_num at hclue'
    dsimp [bT, bB] at hclue'
    have hbT : (extractedBits grid mines r c).bottom.toNat ≤ 1 :=
      bool_toNat_le_one _
    have hbB : (extractedBits grid mines s c).top.toNat ≤ 1 :=
      bool_toNat_le_one _
    omega
  · rw [hT, hB] at hclue'
    norm_num at hclue'
    dsimp [bT, bB] at hclue'
    refine ⟨by simp [hT, hB], ?_⟩
    intro _
    unfold ExactlyOne
    omega

theorem satisfiable_of_consistent {rows cols : ℕ} (grid : Grid rows cols)
    (hglobal : (renderGrid grid).Consistent) : grid.Satisfiable := by
  obtain ⟨mines, hmines⟩ := hglobal.2
  let bits := extractedBits grid mines
  have hwf : ∀ r c, wellFormedTile (grid.tile r c) := by
    intro r c
    exact wellFormedTile_of_global_assignment grid mines hmines r.isLt c.isLt
  have hfull : ∀ r c, (grid.tile r c).fullRel (bits r c) := by
    intro r c
    apply tileBoard_fullRel_of_assignment_any
    · exact tileMines_length (rows := rows) (cols := cols) mines r.val c.val
    · exact tileMines_assignmentConsistent grid mines hmines r.isLt c.isLt (hwf r c)
  refine ⟨bits, ⟨?_, ?_⟩⟩
  · intro r c
    exact (hfull r c).1
  · refine ⟨?_, ?_⟩
    · intro r c d
      exact horizontal_gap_ok_of_global grid mines hmines hwf r c d
    · intro r s c
      exact vertical_gap_ok_of_global grid mines hmines hwf r s c

end Soundness

/-! ## Completeness: building a global mine list from a coarse model -/

section Completeness

variable {rows cols : ℕ}

private lemma tileMines_assembledMines_eq (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {tr tc : ℕ} (htr : tr < rows) (htc : tc < cols) :
    tileMines (rows := rows) (cols := cols) (assembledMines grid bits hsat) tr tc =
      localMinesFor grid bits hsat tr tc := by
  apply List.ext_getElem
  · rw [tileMines_length, localMinesFor_length grid bits hsat htr htc]
  · intro i hi hi'
    have hi49 : i < 49 := by
      have := hi
      rw [tileMines_length] at this
      exact this
    let dr := i / 7
    let dc := i % 7
    have hdr : dr < 7 := by
      have := Nat.div_lt_iff_lt_mul (k := 7) (x := i) (y := 7) (by decide)
      exact this.2 (by omega)
    have hdc : dc < 7 := Nat.mod_lt i (by decide)
    have hidxeq : i = dr * 7 + dc := by
      dsimp [dr, dc]
      have := Nat.div_add_mod i 7
      omega
    have hRlt : 8 * tr + dr < (renderGrid grid).rows := by
      dsimp [renderGrid]; omega
    have hClt : 8 * tc + dc < (renderGrid grid).cols := by
      dsimp [renderGrid]; omega
    have hW : (renderGrid grid).cols = 8 * cols - 1 := rfl
    rw [List.getElem_eq_getD false, List.getElem_eq_getD false]
    rw [hidxeq]
    have hleft :
        (tileMines (rows := rows) (cols := cols)
          (assembledMines grid bits hsat) tr tc).getD (dr * 7 + dc) false =
        (assembledMines grid bits hsat).getD
          ((8 * tr + dr) * (renderGrid grid).cols + (8 * tc + dc)) false := by
      rw [tileMines_getD (rows := rows) (cols := cols) (mines := assembledMines grid bits hsat)
        (tr := tr) (tc := tc) hdr hdc]
      rfl
    rw [hleft, assembledMines_getD_coord grid bits hsat hRlt hClt,
      assembledGlobalMine_tile grid bits hsat htr htc hdr hdc]

private lemma offsetMine_assembled_gap_row_any (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {r c : ℕ} (hrmod : r % 8 = 7) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat) (some r) (some c) = 0 := by
  by_cases hr : r < (renderGrid grid).rows
  · by_cases hc : c < (renderGrid grid).cols
    · exact offsetMine_assembled_gap grid bits hsat hr hc
        (coarsePosition_row_gap hrmod)
    · unfold offsetMine
      simp [hc]
  · unfold offsetMine
    simp [hr]

private lemma offsetMine_assembled_gap_col_any (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {r c : ℕ} (hcmod : c % 8 = 7) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat) (some r) (some c) = 0 := by
  by_cases hr : r < (renderGrid grid).rows
  · by_cases hc : c < (renderGrid grid).cols
    · exact offsetMine_assembled_gap grid bits hsat hr hc
        (coarsePosition_col_gap hcmod)
    · unfold offsetMine
      simp [hc]
  · unfold offsetMine
    simp [hr]

private lemma frameBitAt_one {mines : List Bool} (hf : boundaryFrameFixed mines)
    {dr dc : ℕ} (hidx : dr * 7 + dc < 49)
    (hb : isBorderFin ⟨dr * 7 + dc, hidx⟩ = true)
    (hmid : dr * 7 + dc ∉ [3, 21, 27, 45]) :
    cellBitAt 7 mines dr dc = 1 := by
  have hget := boundaryFrameFixed_getD hf hidx hb hmid
  unfold cellBitAt
  change (if mines.getD (dr * 7 + dc) false then 1 else 0) = 1
  rw [hget]
  rfl

private lemma offsetMine_assembled_prev_col_opt (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    (j : ℕ) (nr : Option ℕ) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat)
      nr (neighborCoord (8 * j) 0) = 0 := by
  cases j with
  | zero => simp [neighborCoord, offsetMine]
  | succ j =>
      have hcoord : neighborCoord (8 * (j + 1)) 0 = some (8 * j + 7) := by
        calc
          neighborCoord (8 * (j + 1)) 0 = some (8 * (j + 1) - 1) :=
            neighborCoord_zero_pos (by omega)
          _ = some (8 * j + 7) := by
            congr 1
      rw [hcoord]
      cases nr with
      | none => simp [offsetMine]
      | some r =>
          exact offsetMine_assembled_gap_col_any grid bits hsat
            (mod8_mul_add j 7 (by decide))

private lemma offsetMine_assembled_gap_row_opt (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {r : ℕ} (hrmod : r % 8 = 7) (nc : Option ℕ) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat) (some r) nc = 0 := by
  cases nc with
  | none => simp [offsetMine]
  | some c => exact offsetMine_assembled_gap_row_any grid bits hsat hrmod

private lemma offsetMine_assembled_gap_col_opt (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {c : ℕ} (hcmod : c % 8 = 7) (nr : Option ℕ) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat) nr (some c) = 0 := by
  cases nr with
  | none => simp [offsetMine]
  | some r => exact offsetMine_assembled_gap_col_any grid bits hsat hcmod

private lemma adjacentMines_assembled_hgap (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j lc : ℕ} (hi : i + 1 < rows) (hj : j < cols) (hlc : lc < 7)
    (hf1 : boundaryFrameFixed (localMinesFor grid bits hsat i j))
    (hf2 : boundaryFrameFixed (localMinesFor grid bits hsat (i + 1) j)) :
    (renderGrid grid).adjacentMines (assembledMines grid bits hsat)
        (8 * i + 7) (8 * j + lc) =
      match lc with
      | 0 => 4
      | 1 => 6
      | 5 => 6
      | 6 => 4
      | _ =>
          4 + cellBitAt 7 (localMinesFor grid bits hsat i j) 6 3 +
            cellBitAt 7 (localMinesFor grid bits hsat (i + 1) j) 0 3 := by
  have hgt : 0 < 8 * i + 7 := by omega
  have hi0 : i < rows := by omega
  have hr0 : neighborCoord (8 * i + 7) 0 = some (8 * i + 6) :=
    neighborCoord_zero_pos hgt
  have hr1 : neighborCoord (8 * i + 7) 1 = some (8 * i + 7) := neighborCoord_one _
  have hr2 : neighborCoord (8 * i + 7) 2 = some (8 * i + 8) := neighborCoord_two _
  have h9 : 8 * i + 8 = 8 * (i + 1) + 0 := by omega
  have hrmod : (8 * i + 7) % 8 = 7 := mod8_mul_add i 7 (by decide)
  interval_cases lc
  · rw [adjacentMines_eq_offsets]
    rw [show 8 * j + 0 = 8 * j by omega]
    have hc1 : neighborCoord (8 * j) 1 = some (8 * j + 0) := by
      simpa using neighborCoord_one (8 * j)
    have hc2 : neighborCoord (8 * j) 2 = some (8 * j + 1) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc1, hc2]
    rw [h9]
    rw [offsetMine_assembled_prev_col_opt grid bits hsat j (some (8 * i + 6)),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 1) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_prev_col_opt grid bits hsat j (some (8 * (i + 1) + 0)),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 1) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 1) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 1) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 1) 0 = some (8 * j + 0) := by
      calc
        neighborCoord (8 * j + 1) 0 = some (8 * j + 1 - 1) :=
          neighborCoord_zero_pos (by omega)
        _ = some (8 * j + 0) := by
          congr 1
    have hc1 : neighborCoord (8 * j + 1) 1 = some (8 * j + 1) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 1) 2 = some (8 * j + 2) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 1) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 2) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 1) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 2) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 1) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 2) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 1) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 2) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 2) 0 = some (8 * j + 1) :=
      neighborCoord_zero_pos (by omega)
    have hc1 : neighborCoord (8 * j + 2) 1 = some (8 * j + 2) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 2) 2 = some (8 * j + 3) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 1) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 2) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 3) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 1) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 2) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 3) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 1) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 2) (by decide) (by decide) (by decide),
      cellBitAt_port_bottom (localMinesFor grid bits hsat i j),
      frameBitAt_one hf2 (dr := 0) (dc := 1) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 2) (by decide) (by decide) (by decide),
      cellBitAt_port_top (localMinesFor grid bits hsat (i + 1) j)]
    omega
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 3) 0 = some (8 * j + 2) :=
      neighborCoord_zero_pos (by omega)
    have hc1 : neighborCoord (8 * j + 3) 1 = some (8 * j + 3) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 3) 2 = some (8 * j + 4) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 2) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 3) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 4) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 2) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 3) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 4) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 2) (by decide) (by decide) (by decide),
      cellBitAt_port_bottom (localMinesFor grid bits hsat i j),
      frameBitAt_one hf1 (dr := 6) (dc := 4) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 2) (by decide) (by decide) (by decide),
      cellBitAt_port_top (localMinesFor grid bits hsat (i + 1) j),
      frameBitAt_one hf2 (dr := 0) (dc := 4) (by decide) (by decide) (by decide)]
    omega
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 4) 0 = some (8 * j + 3) :=
      neighborCoord_zero_pos (by omega)
    have hc1 : neighborCoord (8 * j + 4) 1 = some (8 * j + 4) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 4) 2 = some (8 * j + 5) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 3) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 4) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 5) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 3) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 4) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 5) (by decide) (by decide)]
    rw [cellBitAt_port_bottom (localMinesFor grid bits hsat i j),
      frameBitAt_one hf1 (dr := 6) (dc := 4) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 5) (by decide) (by decide) (by decide),
      cellBitAt_port_top (localMinesFor grid bits hsat (i + 1) j),
      frameBitAt_one hf2 (dr := 0) (dc := 4) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 5) (by decide) (by decide) (by decide)]
    omega
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 5) 0 = some (8 * j + 4) :=
      neighborCoord_zero_pos (by omega)
    have hc1 : neighborCoord (8 * j + 5) 1 = some (8 * j + 5) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 5) 2 = some (8 * j + 6) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 4) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 5) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 4) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 5) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 6) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 4) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 5) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 4) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 5) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 6) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hc0 : neighborCoord (8 * j + 6) 0 = some (8 * j + 5) :=
      neighborCoord_zero_pos (by omega)
    have hc1 : neighborCoord (8 * j + 6) 1 = some (8 * j + 6) := neighborCoord_one _
    have hc2 : neighborCoord (8 * j + 6) 2 = some (8 * j + 7) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2, h9]
    have hcmod : (8 * j + 7) % 8 = 7 := mod8_mul_add j 7 (by decide)
    rw [offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 5) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hcmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 5) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hcmod]
    rw [frameBitAt_one hf1 (dr := 6) (dc := 5) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 5) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 6) (by decide) (by decide) (by decide)]

private lemma offsetMine_assembled_prev_row_opt (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    (i : ℕ) (nc : Option ℕ) :
    offsetMine (renderGrid grid) (assembledMines grid bits hsat)
      (neighborCoord (8 * i) 0) nc = 0 := by
  cases i with
  | zero => simp [neighborCoord, offsetMine]
  | succ i =>
      have hcoord : neighborCoord (8 * (i + 1)) 0 = some (8 * i + 7) := by
        calc
          neighborCoord (8 * (i + 1)) 0 = some (8 * (i + 1) - 1) :=
            neighborCoord_zero_pos (by omega)
          _ = some (8 * i + 7) := by
            congr 1
      rw [hcoord]
      cases nc with
      | none => simp [offsetMine]
      | some c =>
          exact offsetMine_assembled_gap_row_any grid bits hsat
            (mod8_mul_add i 7 (by decide))

private lemma adjacentMines_assembled_vgap (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j lr : ℕ} (hi : i < rows) (hj : j + 1 < cols) (hlr : lr < 7)
    (hf1 : boundaryFrameFixed (localMinesFor grid bits hsat i j))
    (hf2 : boundaryFrameFixed (localMinesFor grid bits hsat i (j + 1))) :
    (renderGrid grid).adjacentMines (assembledMines grid bits hsat)
        (8 * i + lr) (8 * j + 7) =
      match lr with
      | 0 => 4
      | 1 => 6
      | 5 => 6
      | 6 => 4
      | _ =>
          4 + cellBitAt 7 (localMinesFor grid bits hsat i j) 3 6 +
            cellBitAt 7 (localMinesFor grid bits hsat i (j + 1)) 3 0 := by
  have hj0 : j < cols := by omega
  have hrmod : (8 * j + 7) % 8 = 7 := mod8_mul_add j 7 (by decide)
  have hc0 : neighborCoord (8 * j + 7) 0 = some (8 * j + 6) :=
    neighborCoord_zero_pos (by omega)
  have hc1 : neighborCoord (8 * j + 7) 1 = some (8 * j + 7) := neighborCoord_one _
  have hc2 : neighborCoord (8 * j + 7) 2 = some (8 * (j + 1) + 0) := by
    calc
      neighborCoord (8 * j + 7) 2 = some (8 * j + 7 + 1) := neighborCoord_two _
      _ = some (8 * (j + 1) + 0) := by
        congr 1
  interval_cases lr
  · rw [adjacentMines_eq_offsets]
    have hrowzero : neighborCoord (8 * i + 0) 0 = neighborCoord (8 * i) 0 := rfl
    rw [hrowzero]
    have hr1 : neighborCoord (8 * i + 0) 1 = some (8 * i + 0) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 0) 2 = some (8 * i + 1) := neighborCoord_two _
    simp only [hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_prev_row_opt grid bits hsat i (some (8 * j + 6)),
      offsetMine_assembled_prev_row_opt grid bits hsat i (some (8 * j + 7)),
      offsetMine_assembled_prev_row_opt grid bits hsat i (some (8 * (j + 1) + 0)),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 0) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 1) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 1) (dc := 0) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 0) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 1) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 1) (dc := 0) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 1) 0 = some (8 * i + 0) := by
      calc
        neighborCoord (8 * i + 1) 0 = some (8 * i + 1 - 1) :=
          neighborCoord_zero_pos (by omega)
        _ = some (8 * i + 0) := by
          congr 1 <;> omega
    have hr1 : neighborCoord (8 * i + 1) 1 = some (8 * i + 1) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 1) 2 = some (8 * i + 2) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 0) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 1) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 1) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 2) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 2) (dc := 0) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 0) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 0) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 1) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 1) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 2) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 2) (dc := 0) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 2) 0 = some (8 * i + 1) :=
      neighborCoord_zero_pos (by omega)
    have hr1 : neighborCoord (8 * i + 2) 1 = some (8 * i + 2) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 2) 2 = some (8 * i + 3) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 1) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 1) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 2) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 2) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 3) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 3) (dc := 0) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 1) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 1) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 2) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 2) (dc := 0) (by decide) (by decide) (by decide),
      cellBitAt_port_right (localMinesFor grid bits hsat i j),
      cellBitAt_port_left (localMinesFor grid bits hsat i (j + 1))]
    omega
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 3) 0 = some (8 * i + 2) :=
      neighborCoord_zero_pos (by omega)
    have hr1 : neighborCoord (8 * i + 3) 1 = some (8 * i + 3) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 3) 2 = some (8 * i + 4) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 2) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 2) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 3) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 3) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 4) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 4) (dc := 0) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 2) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 2) (dc := 0) (by decide) (by decide) (by decide),
      cellBitAt_port_right (localMinesFor grid bits hsat i j),
      cellBitAt_port_left (localMinesFor grid bits hsat i (j + 1)),
      frameBitAt_one hf1 (dr := 4) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 4) (dc := 0) (by decide) (by decide) (by decide)]
    omega
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 4) 0 = some (8 * i + 3) :=
      neighborCoord_zero_pos (by omega)
    have hr1 : neighborCoord (8 * i + 4) 1 = some (8 * i + 4) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 4) 2 = some (8 * i + 5) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 3) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 3) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 4) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 4) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 5) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 5) (dc := 0) (by decide) (by decide)]
    rw [cellBitAt_port_right (localMinesFor grid bits hsat i j),
      cellBitAt_port_left (localMinesFor grid bits hsat i (j + 1)),
      frameBitAt_one hf1 (dr := 4) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 4) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 5) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 5) (dc := 0) (by decide) (by decide) (by decide)]
    omega
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 5) 0 = some (8 * i + 4) :=
      neighborCoord_zero_pos (by omega)
    have hr1 : neighborCoord (8 * i + 5) 1 = some (8 * i + 5) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 5) 2 = some (8 * i + 6) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 4) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 4) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 5) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 5) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 6) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 6) (dc := 0) (by decide) (by decide)]
    rw [frameBitAt_one hf1 (dr := 4) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 4) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 5) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 5) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 6) (dc := 0) (by decide) (by decide) (by decide)]
  · rw [adjacentMines_eq_offsets]
    have hr0 : neighborCoord (8 * i + 6) 0 = some (8 * i + 5) :=
      neighborCoord_zero_pos (by omega)
    have hr1 : neighborCoord (8 * i + 6) 1 = some (8 * i + 6) := neighborCoord_one _
    have hr2 : neighborCoord (8 * i + 6) 2 = some (8 * i + 7) := neighborCoord_two _
    simp only [hr0, hr1, hr2, hc0, hc1, hc2]
    have hrowmod : (8 * i + 7) % 8 = 7 := mod8_mul_add i 7 (by decide)
    rw [offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 5) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 5) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 6) (dc := 6) (by decide) (by decide),
      offsetMine_assembled_tile grid bits hsat hi hj (dr := 6) (dc := 0) (by decide) (by decide),
      offsetMine_assembled_gap_row_opt grid bits hsat hrowmod,
      offsetMine_assembled_gap_col_opt grid bits hsat hrmod,
      offsetMine_assembled_gap_row_opt grid bits hsat hrowmod]
    rw [frameBitAt_one hf1 (dr := 5) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 5) (dc := 0) (by decide) (by decide) (by decide),
      frameBitAt_one hf1 (dr := 6) (dc := 6) (by decide) (by decide) (by decide),
      frameBitAt_one hf2 (dr := 6) (dc := 0) (by decide) (by decide) (by decide)]

lemma gapClueNat_hgap (grid : Grid rows cols) {i j lc : ℕ}
    (hi : i + 1 < rows) (hj : j < cols) (hlc : lc < 7) :
    gapClueNat grid (8 * i + 7) (8 * j + lc) =
      match lc with
      | 0 => 4
      | 1 => 6
      | 5 => 6
      | 6 => 4
      | _ =>
          gluePairValue
            ((grid.tile ⟨i, by omega⟩ ⟨j, hj⟩).active .bottom)
            ((grid.tile ⟨i + 1, hi⟩ ⟨j, hj⟩).active .top) := by
  have hi0 : i < rows := by omega
  unfold gapClueNat
  have hr : (8 * i + 7) % 8 = 7 := mod8_mul_add i 7 (by decide)
  have hri : (8 * i + 7) / 8 = i := div8_mul_add i 7 (by decide)
  interval_cases lc <;>
    simp [hr, hri, mod8_mul_add, div8_mul_add, hi, hi0, hj]

lemma gapClueNat_vgap (grid : Grid rows cols) {i j lr : ℕ}
    (hi : i < rows) (hj : j + 1 < cols) (hlr : lr < 7) :
    gapClueNat grid (8 * i + lr) (8 * j + 7) =
      match lr with
      | 0 => 4
      | 1 => 6
      | 5 => 6
      | 6 => 4
      | _ =>
          gluePairValue
            ((grid.tile ⟨i, hi⟩ ⟨j, by omega⟩).active .right)
            ((grid.tile ⟨i, hi⟩ ⟨j + 1, hj⟩).active .left) := by
  have hj0 : j < cols := by omega
  unfold gapClueNat
  have hc : (8 * j + 7) % 8 = 7 := mod8_mul_add j 7 (by decide)
  have hcj : (8 * j + 7) / 8 = j := div8_mul_add j 7 (by decide)
  interval_cases lr <;>
    simp [hc, hcj, mod8_mul_add, div8_mul_add, hi, hj0, hj]

private lemma hgap_center_ports (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j : ℕ} (hi : i + 1 < rows) (hj : j < cols) :
    4 + cellBitAt 7 (localMinesFor grid bits hsat i j) 6 3 +
        cellBitAt 7 (localMinesFor grid bits hsat (i + 1) j) 0 3 =
      gluePairValue
        ((grid.tile ⟨i, by omega⟩ ⟨j, hj⟩).active .bottom)
        ((grid.tile ⟨i + 1, hi⟩ ⟨j, hj⟩).active .top) % 9 := by
  have hi0 : i < rows := by omega
  let r0 : Fin rows := ⟨i, hi0⟩
  let r1 : Fin rows := ⟨i + 1, hi⟩
  let c0 : Fin cols := ⟨j, hj⟩
  let t0 := grid.tile r0 c0
  let t1 := grid.tile r1 c0
  have hgap := hsat.2.2 r0 r1 c0 rfl
  have hact := hgap.1
  have hone := hgap.2
  rw [cellBitAt_port_bottom, cellBitAt_port_top]
  have hp0 : (portBits (localMinesFor grid bits hsat i j)).bottom =
      (fullPorts t0 (bits r0 c0)).bottom := by
    simpa [t0, r0, c0] using congrArg Ports.bottom
      (localMinesFor_ports grid bits hsat hi0 hj)
  have hp1 : (portBits (localMinesFor grid bits hsat (i + 1) j)).top =
      (fullPorts t1 (bits r1 c0)).top := by
    simpa [t1, r1, c0] using congrArg Ports.top
      (localMinesFor_ports grid bits hsat hi hj)
  rw [hp0, hp1]
  cases hB : t0.active .bottom <;> cases hT : t1.active .top
  · simp [fullPorts, hB, hT, gluePairValue]
  · dsimp [t0, t1] at hB hT
    rw [hB, hT] at hact
    contradiction
  · dsimp [t0, t1] at hB hT
    rw [hB, hT] at hact
    contradiction
  · have hsum := hone hB
    simp only [ExactlyOne] at hsum
    simp [fullPorts, hB, hT, gluePairValue]
    omega

private lemma vgap_center_ports (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j : ℕ} (hi : i < rows) (hj : j + 1 < cols) :
    4 + cellBitAt 7 (localMinesFor grid bits hsat i j) 3 6 +
        cellBitAt 7 (localMinesFor grid bits hsat i (j + 1)) 3 0 =
      gluePairValue
        ((grid.tile ⟨i, hi⟩ ⟨j, by omega⟩).active .right)
        ((grid.tile ⟨i, hi⟩ ⟨j + 1, hj⟩).active .left) % 9 := by
  have hj0 : j < cols := by omega
  let r0 : Fin rows := ⟨i, hi⟩
  let c0 : Fin cols := ⟨j, hj0⟩
  let c1 : Fin cols := ⟨j + 1, hj⟩
  let t0 := grid.tile r0 c0
  let t1 := grid.tile r0 c1
  have hgap := hsat.2.1 r0 c0 c1 rfl
  have hact := hgap.1
  have hone := hgap.2
  rw [cellBitAt_port_right, cellBitAt_port_left]
  have hp0 : (portBits (localMinesFor grid bits hsat i j)).right =
      (fullPorts t0 (bits r0 c0)).right := by
    simpa [t0, r0, c0] using congrArg Ports.right
      (localMinesFor_ports grid bits hsat hi hj0)
  have hp1 : (portBits (localMinesFor grid bits hsat i (j + 1))).left =
      (fullPorts t1 (bits r0 c1)).left := by
    simpa [t1, r0, c1] using congrArg Ports.left
      (localMinesFor_ports grid bits hsat hi hj)
  rw [hp0, hp1]
  cases hR : t0.active .right <;> cases hL : t1.active .left
  · simp [fullPorts, hR, hL, gluePairValue]
  · dsimp [t0, t1] at hR hL
    rw [hR, hL] at hact
    contradiction
  · dsimp [t0, t1] at hR hL
    rw [hR, hL] at hact
    contradiction
  · have hsum := hone hR
    simp only [ExactlyOne] at hsum
    simp [fullPorts, hR, hL, gluePairValue]
    omega

private lemma adjacentMines_assembled_intersection (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j : ℕ} (hi : i + 1 < rows) (hj : j + 1 < cols)
    (hf00 : boundaryFrameFixed (localMinesFor grid bits hsat i j))
    (hf01 : boundaryFrameFixed (localMinesFor grid bits hsat i (j + 1)))
    (hf10 : boundaryFrameFixed (localMinesFor grid bits hsat (i + 1) j))
    (hf11 : boundaryFrameFixed (localMinesFor grid bits hsat (i + 1) (j + 1))) :
    (renderGrid grid).adjacentMines (assembledMines grid bits hsat)
        (8 * i + 7) (8 * j + 7) = 4 := by
  have hi0 : i < rows := by omega
  have hj0 : j < cols := by omega
  rw [adjacentMines_eq_offsets]
  have hr0 : neighborCoord (8 * i + 7) 0 = some (8 * i + 6) :=
    neighborCoord_zero_pos (by omega)
  have hr1 : neighborCoord (8 * i + 7) 1 = some (8 * i + 7) := neighborCoord_one _
  have hr2 : neighborCoord (8 * i + 7) 2 = some (8 * (i + 1) + 0) := by
    calc
      neighborCoord (8 * i + 7) 2 = some (8 * i + 7 + 1) := neighborCoord_two _
      _ = some (8 * (i + 1) + 0) := by
        congr 1 <;> omega
  have hc0 : neighborCoord (8 * j + 7) 0 = some (8 * j + 6) :=
    neighborCoord_zero_pos (by omega)
  have hc1 : neighborCoord (8 * j + 7) 1 = some (8 * j + 7) := neighborCoord_one _
  have hc2 : neighborCoord (8 * j + 7) 2 = some (8 * (j + 1) + 0) := by
    calc
      neighborCoord (8 * j + 7) 2 = some (8 * j + 7 + 1) := neighborCoord_two _
      _ = some (8 * (j + 1) + 0) := by
        congr 1 <;> omega
  simp only [hr0, hr1, hr2, hc0, hc1, hc2]
  have hrmod : (8 * i + 7) % 8 = 7 := mod8_mul_add i 7 (by decide)
  have hcmod : (8 * j + 7) % 8 = 7 := mod8_mul_add j 7 (by decide)
  rw [offsetMine_assembled_tile grid bits hsat hi0 hj0 (dr := 6) (dc := 6) (by decide) (by decide),
    offsetMine_assembled_gap_col_opt grid bits hsat hcmod,
    offsetMine_assembled_tile grid bits hsat hi0 hj (dr := 6) (dc := 0) (by decide) (by decide),
    offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
    offsetMine_assembled_gap_row_opt grid bits hsat hrmod,
    offsetMine_assembled_tile grid bits hsat hi hj0 (dr := 0) (dc := 6) (by decide) (by decide),
    offsetMine_assembled_gap_col_opt grid bits hsat hcmod,
    offsetMine_assembled_tile grid bits hsat hi hj (dr := 0) (dc := 0) (by decide) (by decide)]
  rw [frameBitAt_one hf00 (dr := 6) (dc := 6) (by decide) (by decide) (by decide),
    frameBitAt_one hf01 (dr := 6) (dc := 0) (by decide) (by decide) (by decide),
    frameBitAt_one hf10 (dr := 0) (dc := 6) (by decide) (by decide) (by decide),
    frameBitAt_one hf11 (dr := 0) (dc := 0) (by decide) (by decide) (by decide)]

private lemma adjacentMines_assembled_gap_eq (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    (hframe : ∀ i j, i < rows → j < cols →
      boundaryFrameFixed (localMinesFor grid bits hsat i j))
    {r c : ℕ} (hr : r < (renderGrid grid).rows) (hc : c < (renderGrid grid).cols)
    (hgap : coarsePosition r c = none) :
    (renderGrid grid).adjacentMines (assembledMines grid bits hsat) r c =
      gapClueNat grid r c % 9 := by
  have hres : r % 8 = 7 ∨ c % 8 = 7 := by
    by_contra h
    push_neg at h
    have hr8 : r % 8 < 8 := Nat.mod_lt r (by decide)
    have hc8 : c % 8 < 8 := Nat.mod_lt c (by decide)
    have hboth : r % 8 < 7 ∧ c % 8 < 7 := ⟨by omega, by omega⟩
    simp [coarsePosition, hboth] at hgap
  have hRdecomp : r = 8 * (r / 8) + r % 8 := by
    have h := Nat.div_add_mod r 8
    omega
  have hCdecomp : c = 8 * (c / 8) + c % 8 := by
    have h := Nat.div_add_mod c 8
    omega
  rcases hres with hr7 | hc7
  · by_cases hc7' : c % 8 = 7
    · let i := r / 8
      let j := c / 8
      have hR : r = 8 * i + 7 := by
        rw [hRdecomp, hr7]
      have hC : c = 8 * j + 7 := by
        rw [hCdecomp, hc7']
      have hi : i + 1 < rows := by
        dsimp [i, renderGrid] at hr ⊢
        omega
      have hj : j + 1 < cols := by
        dsimp [j, renderGrid] at hc ⊢
        omega
      have hi0 : i < rows := by omega
      have hj0 : j < cols := by omega
      have hR' : r = 8 * i + 7 := hR
      have hC' : c = 8 * j + 7 := hC
      rw [hR', hC']
      have hadj := adjacentMines_assembled_intersection grid bits hsat hi hj
        (hframe i j hi0 hj0) (hframe i (j + 1) hi0 hj)
        (hframe (i + 1) j hi hj0) (hframe (i + 1) (j + 1) hi hj)
      have hclue : gapClueNat grid (8 * i + 7) (8 * j + 7) = 4 := by
        unfold gapClueNat
        simp [mod8_mul_add]
      rw [hadj, hclue]
    · let i := r / 8
      let j := c / 8
      let lc := c % 8
      have hlc : lc < 7 := by
        have := Nat.mod_lt c (y := 8) (by decide)
        dsimp [lc]
        omega
      have hR : r = 8 * i + 7 := by
        rw [hRdecomp, hr7]
      have hC : c = 8 * j + lc := by
        dsimp [lc]
        exact hCdecomp
      have hi : i + 1 < rows := by
        dsimp [i, renderGrid] at hr ⊢
        omega
      have hj : j < cols := by
        dsimp [j, renderGrid] at hc ⊢
        omega
      have hi0 : i < rows := by omega
      rw [hR, hC]
      have hadj := adjacentMines_assembled_hgap grid bits hsat hi hj hlc
        (hframe i j hi0 hj) (hframe (i + 1) j hi hj)
      have hclue := gapClueNat_hgap grid (i := i) (j := j) (lc := lc) hi hj hlc
      rw [hadj, hclue]
      interval_cases lc
      · norm_num
      · norm_num
      · exact hgap_center_ports grid bits hsat hi hj
      · exact hgap_center_ports grid bits hsat hi hj
      · exact hgap_center_ports grid bits hsat hi hj
      · norm_num
      · norm_num
  · by_cases hr7' : r % 8 = 7
    · -- handled by the first branch
      let i := r / 8
      let j := c / 8
      have hR : r = 8 * i + 7 := by
        rw [hRdecomp, hr7']
      have hC : c = 8 * j + 7 := by
        rw [hCdecomp, hc7]
      have hi : i + 1 < rows := by
        dsimp [i, renderGrid] at hr ⊢
        omega
      have hj : j + 1 < cols := by
        dsimp [j, renderGrid] at hc ⊢
        omega
      have hi0 : i < rows := by omega
      have hj0 : j < cols := by omega
      rw [hR, hC]
      have hadj := adjacentMines_assembled_intersection grid bits hsat hi hj
        (hframe i j hi0 hj0) (hframe i (j + 1) hi0 hj)
        (hframe (i + 1) j hi hj0) (hframe (i + 1) (j + 1) hi hj)
      have hclue : gapClueNat grid (8 * i + 7) (8 * j + 7) = 4 := by
        unfold gapClueNat
        simp [mod8_mul_add]
      rw [hadj, hclue]
    · let i := r / 8
      let j := c / 8
      let lr := r % 8
      have hlr : lr < 7 := by
        have := Nat.mod_lt r (y := 8) (by decide)
        dsimp [lr]
        omega
      have hR : r = 8 * i + lr := by
        dsimp [lr]
        exact hRdecomp
      have hC : c = 8 * j + 7 := by
        rw [hCdecomp, hc7]
      have hi : i < rows := by
        dsimp [i, renderGrid] at hr ⊢
        omega
      have hj : j + 1 < cols := by
        dsimp [j, renderGrid] at hc ⊢
        omega
      have hj0 : j < cols := by omega
      rw [hR, hC]
      have hadj := adjacentMines_assembled_vgap grid bits hsat hi hj hlr
        (hframe i j hi hj0) (hframe i (j + 1) hi hj)
      have hclue := gapClueNat_vgap grid (i := i) (j := j) (lr := lr) hi hj hlr
      rw [hadj, hclue]
      interval_cases lr
      · norm_num
      · norm_num
      · exact vgap_center_ports grid bits hsat hi hj
      · exact vgap_center_ports grid bits hsat hi hj
      · exact vgap_center_ports grid bits hsat hi hj
      · norm_num
      · norm_num

private lemma coarsePosition_some_elim {rows cols : ℕ}
    {r c tr tc dr dc : ℕ}
    (h : coarsePosition r c = some ((tr, tc), (dr, dc)))
    (hr : r < 8 * rows - 1) (hc : c < 8 * cols - 1) :
    r = 8 * tr + dr ∧ c = 8 * tc + dc ∧ dr < 7 ∧ dc < 7 ∧
      tr < rows ∧ tc < cols := by
  unfold coarsePosition at h
  split_ifs at h with hcond
  · simp only [Option.some.injEq] at h
    injection h with h1 h2
    injection h1 with hrq hcq
    injection h2 with hdr hdc
    have hdivr := Nat.div_add_mod r 8
    have hdivc := Nat.div_add_mod c 8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma localMinesFor_frameFixed (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    {i j : ℕ} (hi : i < rows) (hj : j < cols) :
    boundaryFrameFixed (localMinesFor grid bits hsat i j) :=
  tileBoard_frameFixed_of_assignment (grid.tile ⟨i, hi⟩ ⟨j, hj⟩)
    (localMinesFor grid bits hsat i j)
    (localMinesFor_length grid bits hsat hi hj)
    (localMinesFor_consistent grid bits hsat hi hj)

theorem assembledMines_assignmentConsistent (grid : Grid rows cols)
    (bits : PortAssignment grid) (hsat : grid.Satisfies bits)
    (hrows : 0 < rows) (hcols : 0 < cols) :
    (renderGrid grid).AssignmentConsistent (assembledMines grid bits hsat) := by
  have hframe : ∀ i j, i < rows → j < cols →
      boundaryFrameFixed (localMinesFor grid bits hsat i j) :=
    fun i j hi hj => localMinesFor_frameFixed grid bits hsat hi hj
  refine ⟨assembledMines_length grid bits hsat, ?_⟩
  intro idx hidx
  let W := (renderGrid grid).cols
  let r := idx / W
  let c := idx % W
  have hWpos : 0 < W := by dsimp [W, renderGrid]; omega
  have hWrows : idx < (renderGrid grid).rows * W := by
    have hcells : idx < (renderGrid grid).rows * (renderGrid grid).cols := by
      rw [← renderGrid_cells_length]
      exact hidx
    simpa [W] using hcells
  have hr : r < (renderGrid grid).rows := by
    dsimp [r]
    exact (Nat.div_lt_iff_lt_mul (x := idx) (y := (renderGrid grid).rows)
      (k := W) hWpos).2 hWrows
  have hc : c < (renderGrid grid).cols := by
    dsimp [c, W]
    exact Nat.mod_lt idx hWpos
  have hidxcoord : idx = r * W + c := by
    have hmod := Nat.div_add_mod idx W
    dsimp [r, c]
    rw [Nat.mul_comm]
    exact hmod.symm
  have hcellFine : (renderGrid grid).cells[idx]'hidx = fineCell grid r c := by
    rw [renderGrid_cells_getElem]
    change fineCell grid (idx / W) (idx % W) = fineCell grid r c
    rfl
  cases hpos : coarsePosition r c with
  | none =>
      rw [hcellFine, fineCell_gap grid hpos]
      simp only
      constructor
      · simp only [Board.hasMine]
        rw [hidxcoord, assembledMines_getD_coord grid bits hsat hr hc]
        unfold assembledGlobalMine
        rw [hpos]
      · exact adjacentMines_assembled_gap_eq grid bits hsat hframe hr hc hpos
  | some p =>
      rcases p with ⟨⟨tr, tc⟩, dr, dc⟩
      obtain ⟨hR, hC, hdr, hdc, htr, htc⟩ :=
        coarsePosition_some_elim hpos hr hc
      let jidx := dr * 7 + dc
      have hjidx : jidx < 49 := by dsimp [jidx]; omega
      let t := grid.tile ⟨tr, htr⟩ ⟨tc, htc⟩
      let tb := tileBoard t
      have hjcell : jidx < tb.cells.length := by
        rw [show tb.cells.length = 49 from tileBoard_cells_length t]
        exact hjidx
      have hRlt : 8 * tr + dr < (renderGrid grid).rows := by
        dsimp [renderGrid]; omega
      have hClt : 8 * tc + dc < (renderGrid grid).cols := by
        dsimp [renderGrid]; omega
      have hcellTile : (renderGrid grid).cells[idx]'hidx = get7 tb dr dc := by
        rw [hcellFine]
        unfold fineCell
        rw [hpos]
        simp only [htr, htc, and_self, dite_eq_left]
        rfl
      have hget : get7 tb dr dc = tb.cells[jidx]'hjcell := by
        dsimp [get7, jidx]
        rw [List.getElem_eq_getD Cell.covered]
      rw [hcellTile, hget]
      cases hlocalCell : tb.cells[jidx]'hjcell with
      | covered => simp
      | clue k =>
          simp only
          let lm := localMinesFor grid bits hsat tr tc
          have hlocCons := localMinesFor_consistent grid bits hsat htr htc
          have hlocMatch := hlocCons.2 jidx hjcell
          rw [hlocalCell] at hlocMatch
          simp only at hlocMatch
          have htbcols : tb.cols = 7 := (tileBoard_rows_cols t).2
          have hdivj : jidx / 7 = dr := div7_mul_add dr dc hdc
          have hmodj : jidx % 7 = dc := mod7_mul_add dr dc hdc
          rw [htbcols, hdivj, hmodj] at hlocMatch
          constructor
          · simp only [Board.hasMine]
            rw [hidxcoord, hR, hC,
              assembledMines_getD_coord grid bits hsat hRlt hClt,
              assembledGlobalMine_tile grid bits hsat htr htc hdr hdc]
            simpa [lm, jidx, Board.hasMine] using hlocMatch.1
          · have hwfT : wellFormedTile t :=
              wellFormedTile_of_fullRel
                (tileBoard_fullRel_extendPorts (hsat.1 ⟨tr, htr⟩ ⟨tc, htc⟩))
            have hclueD : tb.cells.getD jidx .covered = .clue k := by
              rw [← List.getElem_eq_getD (h := hjcell) Cell.covered]
              exact hlocalCell
            have hcoords := clue_interior_of_cluesInterior
              (tileBoard_cluesInterior t hwfT) hjidx hclueD
            rw [hdivj, hmodj] at hcoords
            obtain ⟨hdr0, hdr6, hdc0, hdc6⟩ := hcoords
            change (renderGrid grid).adjacentMines (assembledMines grid bits hsat) r c = k.val
            rw [hR, hC]
            rw [adjacentMines_embedded_tile grid (assembledMines grid bits hsat)
              htr htc hdr0 hdr6 hdc0 hdc6]
            rw [tileMines_assembledMines_eq grid bits hsat htr htc]
            simpa [lm, t] using hlocMatch.2

theorem renderGrid_consistent_iff {rows cols : ℕ} (grid : Grid rows cols)
    (hrows : 0 < rows) (hcols : 0 < cols) :
    (renderGrid grid).Consistent ↔ grid.Satisfiable := by
  constructor
  · intro hcons
    exact satisfiable_of_consistent grid hcons
  · rintro ⟨bits, hsat⟩
    refine ⟨renderGrid_cells_length grid, assembledMines grid bits hsat, ?_⟩
    exact assembledMines_assignmentConsistent grid bits hsat hrows hcols

end Completeness

end LeanNPHardness.MinesweeperRender
