import Order67HighCutProjection
import Order67NineHighCutModel
import Order67TriangleFreeAtlasNineCore

/-! Transfer ordinary independence witnesses to the nine-high atlas profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
open Classical in
theorem nine_high_profile_of_physical_avoidance
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hH : H.card = 9)
    (hAtlas : ∀ B : SimpleGraph (Fin 9), AtlasTriangleFree B →
      ∃ i : Fin 1897, Nonempty (B ≃g atlasGraphAtNine i))
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v ∧ bareDegree G v ≤ 7)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hOne : ∀ u ∈ H, ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I)
    (hPair : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      (bareContacts G (univ \ H) u = 6 ∨ bareContacts G (univ \ H) v = 6 ∨
        (¬ Bare G u v ∧ (3 ≤ bareContacts G (univ \ H) u ∨ 3 ≤ bareContacts G (univ \ H) v))) →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I)
    (hTriple : ∀ A : Finset (Fin 67), A ⊆ H → A.card = 3 →
      (∃ u ∈ A, bareContacts G (univ \ H) u = 6) →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ Disjoint I A)
    (hRetain : ∀ u ∈ H, bareDegree G u = 7 →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
        ((univ.filter (Bare G u)) \ I).card ≤ 2 ∧ (I \ (univ.filter (Bare G u))).card ≤ 4) :
    ∃ (i : Fin 1897) (c : Fin 9 → Nat),
      NineHighProjectedProfile (atlasGraphOfRows (atlasLevel9Rows[i.val]?.getD #[])) c := by
  obtain ⟨i, e, hImage, hAdj⟩ := HighCut.label_bare_cut (G := G) hH atlasGraphAtNine hAtlas
  let B := atlasGraphOfRows (n := 9) (atlasLevel9Rows[i.val]?.getD #[])
  change ∀ x y, B.Adj x y ↔ Bare G (e x) (e y) at hAdj
  obtain ⟨c, select, hc, hDegree, hSelected, hCandidate, hKeep⟩ :=
    HighCut.project (B := B) e hImage hAdj hLow (fun v hv => (hHigh v hv).2) hFloor
  have hMem (x : Fin 9) : e x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
  refine ⟨i, c, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨(hc x).trans_le (hSpokes (e x) (hMem x)),
      (hDegree x) ▸ (hHigh (e x) (hMem x)).1,
      (hDegree x) ▸ (hHigh (e x) (hMem x)).2⟩
  · intro x
    obtain ⟨I, hI, hI9, hxI⟩ := hOne (e x) (hMem x)
    exact ⟨select I, hCandidate I hI hI9, fun hx => hxI ((hSelected I x).mp hx)⟩
  · intro x y hxy hRequired
    change NineHighPairAvoidanceRequired B c x y at hRequired
    unfold NineHighPairAvoidanceRequired at hRequired
    rw [hc x, hc y, hAdj] at hRequired
    obtain ⟨I, hI, hI9, hxI, hyI⟩ := hPair (e x) (hMem x) (e y) (hMem y)
      (fun he => hxy (e.injective he)) hRequired
    exact ⟨select I, hCandidate I hI hI9, fun hx => hxI ((hSelected I x).mp hx),
      fun hy => hyI ((hSelected I y).mp hy)⟩
  · intro A hA hRequired
    change NineHighTripleAvoidanceRequired B c A at hRequired
    have hAH : A.map e ⊆ H := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_map.mp hv
      exact hMem x
    have hTrigger : ∃ u ∈ A.map e, bareContacts G (univ \ H) u = 6 := by
      obtain ⟨u, hu, hSix⟩ := hRequired
      exact ⟨e u, mem_map.mpr ⟨u, hu, rfl⟩, (hc u).symm.trans hSix⟩
    obtain ⟨I, hI, hI9, hDis⟩ := hTriple (A.map e) hAH (by simpa using hA) hTrigger
    refine ⟨select I, hCandidate I hI hI9, disjoint_left.mpr ?_⟩
    intro x hxI hxA
    exact disjoint_left.mp hDis ((hSelected I x).mp hxI) (mem_map.mpr ⟨x, hxA, rfl⟩)
  · intro x hx7
    obtain ⟨I, hI, hI9, hxI, hLost, hNew⟩ := hRetain (e x) (hMem x) ((hDegree x).trans hx7)
    exact ⟨select I, hCandidate I hI hI9, fun hx => hxI ((hSelected I x).mp hx),
      hKeep I x hI hI9 hxI hx7 hLost hNew⟩

#print axioms nine_high_profile_of_physical_avoidance

end Erdos151.Order67
