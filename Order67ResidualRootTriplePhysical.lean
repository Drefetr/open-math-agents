import Order67ResidualDensityTwelveFourRootProjection

/-! Physical interpretation of a rooted crossing bit and the independent-triple column rule. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_root_labeled_cross_bit {n s d : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) (i : Fin d) (j : Fin s) :
    (rootMaskCode (residualRootLabeledSelection G eS eN i.val)).testBit j.val = true ↔ G.Adj (eN i) (eS j) := by
  simp [rootMaskCode_testBit, residualRootLabeledSelection, i.isLt]

theorem residual_root_labeled_side_separation {n s d : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v : Fin n} {eS : Fin s ↪ Fin n} {eN : Fin d ↪ Fin n}
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (i : Fin d) (j : Fin s) : eS j ≠ eN i := by
  have hi : G.Adj v (eN i) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [← hN]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hj : Gᶜ.Adj v (eS j) := by
    apply (Gᶜ.mem_neighborFinset _ _).mp
    rw [← hS]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  exact fun he => ((G.compl_adj _ _).mp hj).2 (he.symm ▸ hi)

open Classical in
/-- An independent neighbor triple hits every column of a labeled root cut. -/
theorem residual_root_labeled_independent_triple_cover {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hGc : Gᶜ.CliqueFree 4) {v : Fin n} (neighbors : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (i j k : Fin d) (z : Fin s) (hij : i < j) (hjk : j < k)
    (hIJ : residualRootAdj neighbors i.val j.val = false)
    (hIK : residualRootAdj neighbors i.val k.val = false)
    (hJK : residualRootAdj neighbors j.val k.val = false) :
    let m := fun a => rootMaskCode (residualRootLabeledSelection G eS eN a)
    ((m i.val).testBit z.val || (m j.val).testBit z.val || (m k.val).testBit z.val) = true := by
  let m := fun a => rootMaskCode (residualRootLabeledSelection G eS eN a)
  have hComp {a b : Fin d} (hne : a ≠ b) (h : residualRootAdj neighbors a.val b.val = false) :
      Gᶜ.Adj (eN a) (eN b) := by
    apply (G.compl_adj _ _).mpr
    refine ⟨eN.injective.ne hne, fun ha => ?_⟩
    have hc := (residualRootAdj_iff neighbors a b).mpr ((hIn a b).mp ha)
    rw [h] at hc
    contradiction
  have hTri : Gᶜ.IsNClique 3 ({eN i, eN j, eN k} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨eN i, eN j, eN k, hComp hij.ne hIJ, hComp (hij.trans hjk).ne hIK, hComp hjk.ne hJK, rfl⟩
  change ((m i.val).testBit z.val || (m j.val).testBit z.val || (m k.val).testBit z.val) = true
  rw [Bool.or_eq_true, Bool.or_eq_true]
  by_contra! hNone
  obtain ⟨⟨hi, hj⟩, hk⟩ := hNone
  apply hGc _ (hTri.insert (a := eS z) ?_)
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  have hMiss (x : Fin d) (hx : ¬ (m x.val).testBit z.val = true) : Gᶜ.Adj (eS z) (eN x) :=
    (G.compl_adj _ _).mpr ⟨residual_root_labeled_side_separation hS hN x z,
      fun he => hx ((residual_root_labeled_cross_bit eS eN x z).mpr he.symm)⟩
  rcases ha with he | he | he
  · exact he.symm ▸ hMiss i hi
  · exact he.symm ▸ hMiss j hj
  · exact he.symm ▸ hMiss k hk

end Erdos151.Order67
