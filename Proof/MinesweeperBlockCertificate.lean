import Proof.MinesweeperSparseGrid

/-!
# Reusable scan-block certificate engine

A certified `84 × 84` scan block is a sparse row table together with a
spanning-forest node table and a list of clause entries.  Earlier code proved
the four-boundary relation separately for each of the five block kinds; the
only differences between those proofs were the row, root, node, and clause
tables and the four boundary node/root-code choices.

This module isolates that common skeleton.  `BlockCertificate` bundles the
certificate data with:

* the decidable structural checks (`rowsSortedB`, `nodesCheck`,
  `clausesCheck`, `rowsCheck` on the mask indices);
* the root-level boundary theorem (`rootBoundary`);
* the facts needed to transport the four packed root codes to the four
  boundary cell ports (`topFacts`, `rightFacts`, `bottomFacts`, `leftFacts`);
* the concrete witness for the reverse implication (`witnessRel`).

`BlockCertificate.boundary_iff` and `BlockCertificate.outer_ports_only` then
supply the two obligations of a `ScanBlock` uniformly, so each concrete block
becomes a declarative table plus a handful of `decide` facts.
-/

namespace MinesweeperGrid

/-- Decidable facts about one boundary node of a block certificate: the node is
in range, carries the expected packed root/parity code, and sits at a known
cell coordinate and direction. -/
def BoundaryNodeFacts (table : PortTable) (node code r c : Nat) (d : Dir) :
    Prop :=
  node < table.size ∧
    clauseNodeCode (nodeAt table node) = code ∧
    (nodeAt table node).row = r ∧
    (nodeAt table node).col = c ∧
    (nodeAt table node).dir = d

instance (table : PortTable) (node code r c : Nat) (d : Dir) :
    Decidable (BoundaryNodeFacts table node code r c d) := by
  unfold BoundaryNodeFacts
  infer_instance

/-- All certificate data and obligations for one fixed `84 × 84` scan block. -/
structure BlockCertificate where
  /-- The local scan relation this block realizes. -/
  kind : ScanKind
  /-- Sparse row table of the block. -/
  rows : List ScanRow
  /-- Root port references of the spanning forest. -/
  roots : List PortRef
  /-- Spanning-forest node table. -/
  table : PortTable
  /-- Certified clause entries. -/
  entries : List ClauseEntry
  /-- Packed root-mask vector indexed by boundary mask index. -/
  rootMask : Nat → Nat
  /-- Boundary mask indices used for the reverse direction witness. -/
  idxSet : List Nat
  /-- Node indices of the top, right, bottom, and left boundary ports. -/
  nodeTop : Nat
  nodeRight : Nat
  nodeBottom : Nat
  nodeLeft : Nat
  /-- Packed root/parity codes at the four boundary ports. -/
  codeTop : Nat
  codeRight : Nat
  codeBottom : Nat
  codeLeft : Nat
  /-- The row table is sorted. -/
  rowsSorted : rowsSortedB rows = true
  /-- All spanning-forest nodes are valid. -/
  nodesOk : nodesCheck rows roots table = true
  /-- All clause entries are valid. -/
  clausesOk : clausesCheck rows table entries = true
  /-- Every mask index in `idxSet` passes `rowsCheck`. -/
  masksOk : idxSet.all (fun idx => rowsCheck rows rootMask idx) = true
  /-- Every boundary tuple satisfying the local relation lands in `idxSet`. -/
  idxAllowed : ∀ x s xp sp, kind.Rel x s xp sp →
    boundaryMaskIndex x s xp sp ∈ idxSet
  /-- Root-level boundary theorem: the clause entries force the four packed
  boundary codes to satisfy the local relation. -/
  rootBoundary : ∀ f : Fin roots.length → Bool,
    clausesHoldB (extendFin roots.length f) entries = true →
      kind.Rel (evalCode (extendFin roots.length f) codeTop)
        (evalCode (extendFin roots.length f) codeLeft)
        (evalCode (extendFin roots.length f) codeBottom)
        (evalCode (extendFin roots.length f) codeRight)
  /-- Boundary node facts for the four designated ports. -/
  topFacts : BoundaryNodeFacts table nodeTop codeTop 0 scanBlockMid .top
  rightFacts : BoundaryNodeFacts table nodeRight codeRight scanBlockMid scanBlockLast .right
  bottomFacts : BoundaryNodeFacts table nodeBottom codeBottom scanBlockLast scanBlockMid .bottom
  leftFacts : BoundaryNodeFacts table nodeLeft codeLeft scanBlockMid 0 .left
  /-- Exactly the four designated outer port sides are active. -/
  outerPorts : BlockOuterPortsOnly (rowsGrid rows)
  /-- Concrete witness for the reverse implication, supplied by `rowsCheck`. -/
  witnessRel : ∀ x s xp sp, kind.Rel x s xp sp →
    BlockBoundaryBits (rowsGrid rows)
      (rowsBits rows rootMask (boundaryMaskIndex x s xp sp)) x s xp sp

/-- Transport one packed root code to the concrete boundary cell bit. -/
theorem evalCode_eq_of_facts {rows : List ScanRow} {roots : List PortRef}
    {table : PortTable} {bits : PortAssignment (rowsGrid rows)}
    (hsort : rowsSortedB rows = true) (hgrid : (rowsGrid rows).Satisfies bits)
    (hnodes : nodesCheck rows roots table = true)
    {node code r c : Nat} {d : Dir} (hf : BoundaryNodeFacts table node code r c d)
    (hrb : r < scanBlockStride) (hcb : c < scanBlockStride) :
    evalCode (rootValue rows bits roots) code =
      (bits ⟨r, hrb⟩ ⟨c, hcb⟩).get d := by
  obtain ⟨hlt, hcode, hr, hc, hd⟩ := hf
  rw [← hcode, ← nodeBit_eq_evalCode (bits := bits) hsort hgrid hnodes hlt]
  exact nodeBit_eq_bitsAt (bits := bits) (nodeBase_of_check hnodes hlt) hr hc hd hrb hcb

theorem BlockCertificate.boundary_iff (cert : BlockCertificate) (x s xp sp : Bool) :
    BlockBoundarySatisfiable (rowsGrid cert.rows) x s xp sp ↔
      cert.kind.Rel x s xp sp := by
  constructor
  · rintro ⟨bits, hs, hx, hsp, hxp, hsL⟩
    have hch : clausesHoldB (rootValue cert.rows bits cert.roots) cert.entries = true :=
      clausesHoldB_true cert.rowsSorted hs cert.nodesOk cert.clausesOk
    let f : Fin cert.roots.length → Bool :=
      fun i => rootValue cert.rows bits cert.roots i.val
    have hchFin : clausesHoldB (extendFin cert.roots.length f) cert.entries = true := by
      dsimp only [f]
      rw [extendFin_rootValue cert.rows bits cert.roots]
      exact hch
    have hfin := cert.rootBoundary f hchFin
    rw [extendFin_rootValue cert.rows bits cert.roots] at hfin
    have heval_top : evalCode (rootValue cert.rows bits cert.roots) cert.codeTop = x := by
      have htmp := evalCode_eq_of_facts (bits := bits) cert.rowsSorted hs cert.nodesOk
        cert.topFacts (by decide : 0 < scanBlockStride)
        (by decide : scanBlockMid < scanBlockStride)
      have hbEq : (bits ⟨0, by decide⟩ ⟨scanBlockMid, by decide⟩).get .top =
          (bits blockTopRow blockMidCol).top := by congr 1
      rw [htmp, hbEq]
      exact hx
    have heval_right : evalCode (rootValue cert.rows bits cert.roots) cert.codeRight = sp := by
      have htmp := evalCode_eq_of_facts (bits := bits) cert.rowsSorted hs cert.nodesOk
        cert.rightFacts (by decide : scanBlockMid < scanBlockStride)
        (by decide : scanBlockLast < scanBlockStride)
      have hbEq : (bits ⟨scanBlockMid, by decide⟩ ⟨scanBlockLast, by decide⟩).get .right =
          (bits blockMidRow blockRightCol).right := by congr 1
      rw [htmp, hbEq]
      exact hsp
    have heval_bottom : evalCode (rootValue cert.rows bits cert.roots) cert.codeBottom = xp := by
      have htmp := evalCode_eq_of_facts (bits := bits) cert.rowsSorted hs cert.nodesOk
        cert.bottomFacts (by decide : scanBlockLast < scanBlockStride)
        (by decide : scanBlockMid < scanBlockStride)
      have hbEq : (bits ⟨scanBlockLast, by decide⟩ ⟨scanBlockMid, by decide⟩).get .bottom =
          (bits blockBottomRow blockMidCol).bottom := by congr 1
      rw [htmp, hbEq]
      exact hxp
    have heval_left : evalCode (rootValue cert.rows bits cert.roots) cert.codeLeft = s := by
      have htmp := evalCode_eq_of_facts (bits := bits) cert.rowsSorted hs cert.nodesOk
        cert.leftFacts (by decide : scanBlockMid < scanBlockStride)
        (by decide : 0 < scanBlockStride)
      have hbEq : (bits ⟨scanBlockMid, by decide⟩ ⟨0, by decide⟩).get .left =
          (bits blockMidRow blockLeftCol).left := by congr 1
      rw [htmp, hbEq]
      exact hsL
    rw [heval_top, heval_left, heval_bottom, heval_right] at hfin
    exact hfin
  · intro hrel
    have hidx := cert.idxAllowed x s xp sp hrel
    have hw := cert.witnessRel x s xp sp hrel
    refine ⟨rowsBits cert.rows cert.rootMask (boundaryMaskIndex x s xp sp),
      rowsGrid_satisfies cert.rows cert.rootMask _ (List.all_eq_true.mp cert.masksOk _ hidx),
      hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

theorem BlockCertificate.outer_ports_only (cert : BlockCertificate) :
    BlockOuterPortsOnly (rowsGrid cert.rows) :=
  cert.outerPorts

/-- A boundary relation is invariant under equal boundary bit tuples. -/
theorem ScanKind.Rel_congr {kind : ScanKind} {x s xp sp x' s' xp' sp' : Bool}
    (hx : x = x') (hs : s = s') (hxp : xp = xp') (hsp : sp = sp')
    (h : kind.Rel x s xp sp) : kind.Rel x' s' xp' sp' := by
  subst hx; subst hs; subst hxp; subst hsp; exact h

end MinesweeperGrid
