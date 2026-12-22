import Order67ThirteenHighTwelveElevenThreeFrame

/-! A grade-nine leaf of the (11,3) root cannot realise its own bare-nine successor. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x z p : Fin 67}

theorem ElevenThreeFrame.no_nine_leaf (f : ElevenThreeFrame G H x z)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter (fun y => spokes G H y = 8)).card = 3)
    (hp : p ∈ H) (hxp : Bare G x p) : bareDegree G p ≤ 8 := by
  by_contra! hBig
  obtain ⟨hb,hc,hpz⟩ := (f.leaf_bound ctx h hp hxp).2.2 hBig
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent p (G := G))
  obtain ⟨hs,hw,hl,hr⟩ := e.bare_row_bounds
  have ht := e.independent.card_le_indepNum.trans_eq hAlpha
  have hO := TwelveHighUpper.omitted_of_positive_low_contacts e.independent
    (show 0 < e.retainedLow p by omega)
  have hRaw := e.raw_root_floor ctx hp hO
  have hFloor := e.floor_cases (by omega) hAlpha
  let A := bareRow G p
  let S := e.J ∩ H
  have hxA : x ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    ⟨hxp.1.symm,fun ⟨v,hpv,hvx⟩ => hxp.2 ⟨v,hvx,hpv⟩⟩⟩,f.root_mem⟩
  have hzA : z ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpz⟩,f.spare_mem⟩
  have hFree : A ∩ e.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
    obtain ⟨hvA,hvM⟩ := mem_inter.mp hv
    obtain ⟨hvH,hv8⟩ := mem_filter.mp hvM
    exact (h.1 v hvH hv8).1 p hp (mem_filter.mp hvA).2.1.symm)
  have hk := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  change e.markCount + ((A ∩ e.marks) \ e.J).card ≤ (A ∩ e.marks).card + 2 * e.steps at hk
  simp only [hFree,empty_sdiff,card_empty,Nat.add_zero,Nat.zero_add] at hk
  have hk3 : e.markCount ≤ 3 := (card_le_card inter_subset_right).trans hm.le
  by_cases hxJ : x ∈ e.J
  · have hSub : S ⊆ insert x (insert z (e.J ∩ e.marks)) := by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      rcases f.cover y hyH with h8 | rfl | rfl | hxy
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hyJ,mem_filter.mpr ⟨hyH,h8⟩⟩))
      · simp
      · simp
      · exact False.elim (e.independent hxJ hyJ hxy.1.ne hxy.1)
    have hh := card_le_card hSub
    have h1 := card_insert_le x (insert z (e.J ∩ e.marks))
    have h2 := card_insert_le z (e.J ∩ e.marks)
    have hWidth : e.width ≤ e.markCount + 2 := by
      change S.card ≤ (e.J ∩ e.marks).card + 2
      omega
    have hG := endpoint_raw_two_exceptions e ctx 3 3 3 x z (by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      have h11 := (h.2 y hyH).1
      rcases f.cover y hyH with h8 | rfl | rfl | hxy
      · have := marked_grade h y hyH h8
        split <;> split <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · exact False.elim (e.independent hxJ hyJ hxy.1.ne hxy.1))
    rcases hFloor with hh | hh | hh | hh <;> omega
  · have hXlost : x ∈ (A ∩ H) \ e.J := mem_sdiff.mpr ⟨hxA,hxJ⟩
    by_cases hzJ : z ∈ e.J
    · have hLoss : 1 ≤ ((A ∩ H) \ e.J).card := card_pos.mpr ⟨x,hXlost⟩
      have hG := endpoint_raw_two_exceptions e ctx 3 3 0 z z (by
        intro y hy
        obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
        have h11 := (h.2 y hyH).1
        by_cases hyz : y = z
        · simp [hyz] at h11 ⊢
          omega
        have h8 : bareDegree G y ≤ 8 := by
          rcases f.cover y hyH with hy8 | rfl | rfl | hxy
          · exact (marked_grade h y hyH hy8).le
          · exact (hxJ hyJ).elim
          · exact (hyz rfl).elim
          · exact (f.leaf_bound ctx h hyH hxy).2.1 (fun hyzB =>
              e.independent hyJ hzJ hyz hyzB.1)
        simpa [hyz] using h8)
      change e.width + ((A ∩ H) \ e.J).card + _ ≤ _ at hw
      rcases hFloor with hh | hh | hh | hh <;> omega
    · have hPair : ({x,z} : Finset (Fin 67)) ⊆ (A ∩ H) \ e.J :=
        insert_subset hXlost (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzA,hzJ⟩))
      have hLoss := card_le_card hPair
      rw [show ({x,z} : Finset (Fin 67)).card = 2 by simp [f.distinct]] at hLoss
      have hG := endpoint_raw_two_exceptions e ctx 4 0 0 x z (by
        intro y hy
        obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
        have hy9 : bareDegree G y ≤ 9 := by
          rcases f.cover y hyH with h8 | rfl | rfl | hxy
          · have := marked_grade h y hyH h8
            omega
          · exact (hxJ hyJ).elim
          · exact (hzJ hyJ).elim
          · exact (f.leaf_bound ctx h hyH hxy).1
        simpa using hy9)
      change e.width + ((A ∩ H) \ e.J).card + _ ≤ _ at hw
      rcases hFloor with hh | hh | hh | hh <;> omega

#print axioms ElevenThreeFrame.no_nine_leaf
end Erdos151.Order67.AfterIsolation
