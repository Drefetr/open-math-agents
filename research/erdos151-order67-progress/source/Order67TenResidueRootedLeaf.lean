import Order67TenResidueRootedLeafData
import Order67ResidualDensityTwelveFourRootProjection
import Order67TenResidueBareShapes

/-! Boolean terminal checks for a rooted residue: either at most five bare
endpoints, or an explicit independent four-set. -/

namespace Erdos151.Order67.TenResidueRooted

open Finset SimpleGraph

private def physicalLabel {n s d : Nat} (v : Fin n) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) :
    Label s d → Fin n
  | none => v
  | some (.inl i) => eN i
  | some (.inr i) => eS i

section Physical

variable {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
  (v : Fin 12) (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
  (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)

include hN in
private theorem neighbor_adj (i : Fin d) : G.Adj v (eN i) := by
  apply (G.mem_neighborFinset _ _).mp
  rw [← hN]
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

include hS in
private theorem nonneighbor_ne (j : Fin s) : v ≠ eS j ∧ ¬ G.Adj v (eS j) := by
  apply (G.compl_adj _ _).mp
  apply (Gᶜ.mem_neighborFinset _ _).mp
  rw [← hS]
  exact mem_map.mpr ⟨j, mem_univ _, rfl⟩

include hS hN in
private theorem physicalLabel_bijective : Function.Bijective (physicalLabel v eS eN) := by
  have hn (i : Fin d) := neighbor_adj v eN hN i
  have hs (i : Fin s) := nonneighbor_ne v eS hS i
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · rfl
    · rename_i j
      cases j with
      | inl j => exact False.elim ((hn j).ne hij)
      | inr j => exact False.elim ((hs j).1 hij)
    · rename_i i
      cases i with
      | inl i => exact False.elim ((hn i).ne hij.symm)
      | inr i => exact False.elim ((hs i).1 hij.symm)
    · rename_i i j
      cases i <;> cases j
      · exact congrArg (some ∘ Sum.inl) (eN.injective hij)
      · rename_i i j
        change eN i = eS j at hij
        exact False.elim ((hs j).2 (hij ▸ hn i))
      · rename_i i j
        change eS i = eN j at hij
        exact False.elim ((hs i).2 (hij.symm ▸ hn j))
      · exact congrArg (some ∘ Sum.inr) (eS.injective hij)
  · intro x
    by_cases hNe : v = x
    · exact ⟨none, hNe⟩
    by_cases hx : G.Adj v x
    · have hm := (G.mem_neighborFinset _ _).mpr hx
      rw [← hN] at hm
      obtain ⟨i, _, hi⟩ := mem_map.mp hm
      exact ⟨some (.inl i), hi⟩
    · have hm := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨hNe, hx⟩)
      rw [← hS] at hm
      obtain ⟨i, _, hi⟩ := mem_map.mp hm
      exact ⟨some (.inr i), hi⟩

include hS hN in
private theorem physical_adj (outside neighbors : Array Nat)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (i j : Label s d) :
    adj outside neighbors (fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)) i j = true ↔
      G.Adj (physicalLabel v eS eN i) (physicalLabel v eS eN j) := by
  have hn (i : Fin d) := neighbor_adj v eN hN i
  have hs (i : Fin s) := nonneighbor_ne v eS hS i
  have hcross (i : Fin d) (j : Fin s) :
      (rootMaskCode (residualRootLabeledSelection G eS eN i.val)).testBit j.val = true ↔
        G.Adj (eN i) (eS j) := by
    simp [rootMaskCode_testBit, residualRootLabeledSelection, i.isLt]
  cases i <;> cases j
  · simp [adj, physicalLabel]
  · rename_i j
    cases j with
    | inl j => simp [adj, physicalLabel, hn j]
    | inr j => simp [adj, physicalLabel, (hs j).2]
  · rename_i i
    cases i with
    | inl i => simp [adj, physicalLabel, G.adj_symm (hn i)]
    | inr i =>
      have hi : ¬ G.Adj (eS i) v := fun he => (hs i).2 (G.adj_symm he)
      simp [adj, physicalLabel, hi]
  · rename_i i j
    cases i <;> cases j
    · exact (residualRootAdj_iff ..).trans (hIn ..).symm
    · exact hcross ..
    · exact (hcross ..).trans (G.adj_comm _ _)
    · exact (residualRootOutsideAdj_iff ..).trans (hOut ..).symm

end Physical

private theorem endpoint_count_eq {G : SimpleGraph (Fin 12)} {l : Nat}
    (f : Fin l ≃ Fin 12) (edge : Fin l → Fin l → Bool)
    (hEdge : ∀ i j, edge i j = true ↔ G.Adj (f i) (f j)) :
    endpoints edge = (bareIncidentVertices G).card := by
  classical
  rw [endpoints_eq_slow]
  let good := fun i => (List.finRange l).any fun j =>
    edge i j && !((List.finRange l).any fun k => edge k i && edge k j)
  change ((List.finRange l).filter good).length = _
  have hCommon (i j : Fin l) :
      ((List.finRange l).any fun k => edge k i && edge k j) = true ↔
        ∃ k, G.Adj (f k) (f i) ∧ G.Adj (f k) (f j) := by
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, hEdge]
  have hGood (i : Fin l) : good i = true ↔ ∃ y, Bare G (f i) y := by
    simp only [good, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff, hEdge]
    constructor
    · rintro ⟨j, haj, hNo⟩
      exact ⟨f j, haj, fun ⟨y, hy⟩ => hNo ((hCommon i j).mpr ⟨f.symm y, by simpa using hy⟩)⟩
    · rintro ⟨y, hy, hNo⟩
      refine ⟨f.symm y, by simpa using hy, ?_⟩
      intro he
      obtain ⟨k, hk⟩ := (hCommon i (f.symm y)).mp he
      exact hNo ⟨f k, by simpa using hk⟩
  let L := (List.finRange l).filter good
  have hNodup : L.Nodup := List.Nodup.filter good (List.nodup_finRange l)
  rw [← List.toFinset_card_of_nodup hNodup]
  let inv := f.toEmbedding
  have hEq : L.toFinset.map inv = bareIncidentVertices G := by
    ext x
    simp only [L, bareIncidentVertices, mem_map, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, mem_filter, mem_univ, hGood]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨f.symm x, by simpa using hx, f.apply_symm_apply x⟩
  rw [← hEq, card_map]

private theorem no_independentQuartet {G : SimpleGraph (Fin 12)} {s d : Nat}
    (hGc : Gᶜ.CliqueFree 4) (outside neighbors : Array Nat) (masks : Nat → Nat)
    (f : Label s d ≃ Fin 12) (hAdj : ∀ i j, adj outside neighbors masks i j = true ↔ G.Adj (f i) (f j)) :
    hasIndependentQuartet (s := s) (d := d) neighbors masks = false := by
  by_contra! hNo
  have hQ : hasIndependentQuartet (s := s) (d := d) neighbors masks = true := by
    cases he : hasIndependentQuartet (s := s) (d := d) neighbors masks
    · exact False.elim (hNo he)
    · rfl
  simp only [hasIndependentQuartet, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true_eq_eq_false] at hQ
  obtain ⟨⟨⟨hd, hs⟩, ⟨h01, h02⟩, h12⟩, ⟨h03, h13⟩, h23⟩ := hQ
  let a : Label s d := some (.inl ⟨0, by omega⟩)
  let b : Label s d := some (.inl ⟨1, by omega⟩)
  let c : Label s d := some (.inl ⟨2, by omega⟩)
  let z : Label s d := some (.inr ⟨0, by omega⟩)
  have hab : ¬ G.Adj (f a) (f b) := fun he => Bool.noConfusion (h01.symm.trans ((hAdj a b).mpr he))
  have hac : ¬ G.Adj (f a) (f c) := fun he => Bool.noConfusion (h02.symm.trans ((hAdj a c).mpr he))
  have hbc : ¬ G.Adj (f b) (f c) := fun he => Bool.noConfusion (h12.symm.trans ((hAdj b c).mpr he))
  have haz : ¬ G.Adj (f a) (f z) := fun he => Bool.noConfusion (h03.symm.trans ((hAdj a z).mpr he))
  have hbz : ¬ G.Adj (f b) (f z) := fun he => Bool.noConfusion (h13.symm.trans ((hAdj b z).mpr he))
  have hcz : ¬ G.Adj (f c) (f z) := fun he => Bool.noConfusion (h23.symm.trans ((hAdj c z).mpr he))
  let T : Finset (Fin 12) := {f a, f b, f c, f z}
  have hInd : G.IsIndepSet (T : Set (Fin 12)) := by
    intro i hi j hj _ hadj
    simp only [T, mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.loopless.irrefl _ hadj
      | exact hab hadj
      | exact hac hadj
      | exact hbc hadj
      | exact haz hadj
      | exact hbz hadj
      | exact hcz hadj
      | exact hab (G.adj_symm hadj)
      | exact hac (G.adj_symm hadj)
      | exact hbc (G.adj_symm hadj)
      | exact haz (G.adj_symm hadj)
      | exact hbz (G.adj_symm hadj)
      | exact hcz (G.adj_symm hadj)
  have hCard : T.card = 4 := by simp [T, a, b, c, z, Fin.ext_iff]
  exact hGc T ⟨fun x hx y hy hxy => (G.compl_adj _ _).mpr ⟨hxy, hInd hx hy hxy⟩, hCard⟩

/-- An accepted leaf bounds actual bare endpoints of a clique-free rooted residue. -/
theorem leaf_sound {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
    (hGc : Gᶜ.CliqueFree 4) (v : Fin 12) (outside neighbors : Array Nat)
    (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (checked : leaf s d outside neighbors (fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)) = true) :
    (bareIncidentVertices G).card ≤ 5 := by
  let f := Equiv.ofBijective (physicalLabel v eS eN) (physicalLabel_bijective v eS eN hS hN)
  let m := fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)
  have hAdj : ∀ i j, adj outside neighbors m i j = true ↔ G.Adj (f i) (f j) :=
    physical_adj v eS eN hS hN outside neighbors hOut hIn
  have hNo := no_independentQuartet hGc outside neighbors m f hAdj
  change (hasIndependentQuartet (s := s) (d := d) neighbors m ||
    decide (endpoints (labeledAdj s d outside neighbors m) ≤ 5)) = true at checked
  rw [hNo, Bool.false_or, decide_eq_true_eq] at checked
  rw [← endpoint_count_eq ((rootMaskLabelEquiv d s).trans f) _ (fun i j => hAdj _ _)]
  exact checked

end Erdos151.Order67.TenResidueRooted
