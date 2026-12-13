import Order67ThirteenHighTenJointDegreeRefinement

/-! Eight disjoint outside witnesses cannot each complete a triangle on the same three high vertices. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card)
open scoped Classical

theorem three_high_triangle_witnesses_le_seven {G : SimpleGraph (Fin 67)} {Q T : Finset (Fin 67)}
    (hQ : Q.card = 3) (hDis : Disjoint Q T)
    (hGrade : ∀ q ∈ Q, 6 ≤ bareDegree G q) (hDegree : ∀ q ∈ Q, G.degree q ≤ 13)
    (hRow : ∀ y ∈ T, ∃ u ∈ Q, ∃ v ∈ Q, G.Adj u v ∧ G.Adj y u ∧ G.Adj y v) :
    T.card ≤ 7 := by
  let A (q y : Fin 67) := G.Adj q y ∧ ¬ Bare G q y
  have hEdge {u v y : Fin 67} (huv : G.Adj u v) (hyu : G.Adj y u) (hyv : G.Adj y v) :
      A u y ∧ A v y := by
    exact ⟨⟨hyu.symm,fun hb => hb.2 ⟨v,huv.symm,hyv.symm⟩⟩,
      ⟨hyv.symm,fun hb => hb.2 ⟨u,huv,hyu.symm⟩⟩⟩
  have hCap {q : Fin 67} (hq : q ∈ Q) (W : Finset (Fin 67)) (hw : ∀ w ∈ W,A q w) : W.card ≤ 7 := by
    have hs : W ⊆ nonbareOrdinary G q := fun w hm => mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (hw w hm).1,(hw w hm).2⟩
    have he := nonbare_ord_card (G := G) q
    have hg := hGrade q hq
    have hd := hDegree q hq
    have := card_le_card hs
    omega
  by_cases hAll : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → G.Adj q r
  · have hLocal (q : Fin 67) (hq : q ∈ Q) : (T.filter (A q)).card ≤ 5 := by
      have hQ' : ∀ r ∈ Q.erase q, A q r := by
        intro r hr
        obtain ⟨hrq,hrQ⟩ := mem_erase.mp hr
        have hThird : 0 < ((Q.erase q).erase r).card := by
          rw [card_erase_of_mem hr,card_erase_of_mem hq,hQ]
          decide
        obtain ⟨v,hv⟩ := card_pos.mp hThird
        obtain ⟨hvr,hv'⟩ := mem_erase.mp hv
        obtain ⟨hvq,hvQ⟩ := mem_erase.mp hv'
        exact ⟨hAll q hq r hrQ hrq.symm,fun hb => hb.2 ⟨v,hAll v hvQ q hq hvq,hAll v hvQ r hrQ hvr⟩⟩
      have hs := hCap hq (Q.erase q ∪ T.filter (A q)) (by
        intro w hw
        exact (mem_union.mp hw).elim (hQ' w) (fun h => (mem_filter.mp h).2))
      rw [card_union_of_disjoint (hDis.mono (erase_subset _ _) (filter_subset _ _)),card_erase_of_mem hq,hQ] at hs
      omega
    have hTwo (y : Fin 67) (hy : y ∈ T) : 2 ≤ (Q.filter (fun q => A q y)).card := by
      obtain ⟨u,hu,v,hv,he,hyu,hyv⟩ := hRow y hy
      obtain ⟨huy,hvy⟩ := hEdge he hyu hyv
      have hp : ({u,v} : Finset (Fin 67)) ⊆ Q.filter (fun q => A q y) :=
        insert_subset (mem_filter.mpr ⟨hu,huy⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,hvy⟩))
      simpa [he.ne] using card_le_card hp
    have hSum := sum_le_sum hTwo
    have hUpper := sum_le_sum hLocal
    have hSwap : (∑ y ∈ T, (Q.filter (fun q => A q y)).card) = ∑ q ∈ Q,(T.filter (A q)).card := by
      simp only [card_filter]
      rw [sum_comm]
    rw [hSwap,sum_const,smul_eq_mul] at hSum
    rw [sum_const,smul_eq_mul,hQ] at hUpper
    omega
  · push Not at hAll
    obtain ⟨u,hu,v,hv,huv,hMiss⟩ := hAll
    have hv' : v ∈ Q.erase u := mem_erase.mpr ⟨huv.symm,hv⟩
    have hThird : 0 < ((Q.erase u).erase v).card := by
      rw [card_erase_of_mem hv',card_erase_of_mem hu,hQ]
      decide
    obtain ⟨r,hr⟩ := card_pos.mp hThird
    obtain ⟨hrv,hr'⟩ := mem_erase.mp hr
    obtain ⟨hru,hrQ⟩ := mem_erase.mp hr'
    have hSet : ({u,v,r} : Finset (Fin 67)) = Q :=
      eq_of_subset_of_card_le (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hrQ)))
        (by simp [hQ,huv,hru.symm,hrv.symm])
    apply hCap hrQ T
    intro y hy
    obtain ⟨a,ha,b,hb,he,hya,hyb⟩ := hRow y hy
    obtain ⟨hay,hby⟩ := hEdge he hya hyb
    by_cases hra : r = a
    · exact hra ▸ hay
    by_cases hrb : r = b
    · exact hrb ▸ hby
    rw [← hSet] at ha hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|hra' <;> rcases hb with rfl|rfl|hrb' <;>
      first | exact False.elim (he.ne rfl) | exact False.elim (hMiss he) | exact False.elim (hMiss he.symm) |
        exact False.elim (hra hra'.symm) | exact False.elim (hrb hrb'.symm)

#print axioms three_high_triangle_witnesses_le_seven
end Erdos151.Order67.RankTenJoint
