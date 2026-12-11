import Order67ThirteenHighElevenZeroSixSpokeNineSixLowSlot

/-! If an old high anchor is below grade nine, every low private slot has at most two holders. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two)

open Classical in
theorem rank_eleven_six_spoke_nine_six_low_slot_two_of_old_grade_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (haH : a ∉ H)
    (hOld : (((bareRow G u ∩ H).filter (fun x => bareDegree G x = 9))).card ≤ 2) :
    (fiber G (bareRow G u) (univ \ bareRow G u) a).card ≤ 2 := by
  let A := bareRow G u
  let Q := fiber G A (univ \ A) a
  by_contra! hn
  obtain ⟨_,hGeom⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry c hH hAlpha hSp hGrade hu hu9 hu6
  have hPriv (x : Fin 67) (hx : x ∈ Q) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hNonadj (x y : Fin 67) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (hMiss : ¬ G.Adj x y) :
      x ∈ H ∧ y ∈ H ∧ bareDegree G x = 9 ∧ bareDegree G y = 9 := by
    have hPair := (hGeom a ha x y (hPriv x hx) (hPriv y hy) hne hMiss).2
    have h := rank_eleven_six_spoke_nine_six_low_pair_requires_grade_nines
      c hH hAlpha hSp hGrade hu hu9 hu6 ha (hPriv x hx) (hPriv y hy) hne hMiss
    have hBound := h.trans (card_union_le _ _)
    have hb : bareDegree G x = 9 ∧ bareDegree G y = 9 := by
      by_contra hBad
      rcases not_and_or.mp hBad with hx9 | hy9
      · have hSub : ({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9) ⊆ {y} := by
          intro z hz
          obtain ⟨hzP,hz9⟩ := mem_filter.mp hz
          rcases mem_insert.mp hzP with rfl | h
          · exact (hx9 hz9).elim
          · exact h
        have hC := card_le_card hSub
        rw [card_singleton] at hC
        omega
      · have hSub : ({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9) ⊆ {x} := by
          intro z hz
          obtain ⟨hzP,hz9⟩ := mem_filter.mp hz
          rcases mem_insert.mp hzP with rfl | h
          · exact mem_singleton_self _
          · obtain rfl := mem_singleton.mp h
            exact (hy9 hz9).elim
        have hC := card_le_card hSub
        rw [card_singleton] at hC
        omega
    exact ⟨hPair.1,hPair.2,hb.1,hb.2⟩
  have hPureMiss (x y : Fin 67) (hx : x ∈ Q) (hy : y ∈ Q) (hp : PureAt G x) : ¬ G.Adj x y :=
    fun h => (hp a (hPriv x hx).2.1).2 ⟨y,h.symm,(hPriv y hy).2.1⟩
  have hPureHolder : ∃ x ∈ Q, PureAt G x := by
    have hNot : ¬ G.IsClique (Q : Set (Fin 67)) := by
      intro h
      have hb := fiber_card_le_two c.fourFree h
      exact not_lt_of_ge hb hn
    have hPair : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! h
      exact hNot (fun x hx y hy hne => h x hx y hy hne)
    obtain ⟨x,hx,y,hy,hne,hMiss⟩ := hPair
    obtain ⟨hxH,hyH,hx9,hy9⟩ := hNonadj x y hx hy hne hMiss
    by_cases hp : PureAt G x
    · exact ⟨x,hx,hp⟩
    · refine ⟨y,hy,?_⟩
      by_contra hq
      exact rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines
        c hH hAlpha hSp hGrade hu hu9 hu6 ha haH hxH hyH (hPriv x hx) (hPriv y hy) hne hx9 hy9 hp hq
  obtain ⟨x,hx,hpx⟩ := hPureHolder
  have hQ2 : 2 ≤ (Q.erase x).card := by
    change 2 < Q.card at hn
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨T,hT,hT2⟩ := exists_subset_card_eq hQ2
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp hT2
  have hy := hT (mem_insert_self _ _)
  have hz := hT (mem_insert_of_mem (mem_singleton_self _))
  have hyQ := mem_of_mem_erase hy
  have hzQ := mem_of_mem_erase hz
  have hxy := (ne_of_mem_erase hy).symm
  have hxz := (ne_of_mem_erase hz).symm
  obtain ⟨_,hyH,_,hy9⟩ := hNonadj x y hx hyQ hxy (hPureMiss x y hx hyQ hpx)
  obtain ⟨_,hzH,_,hz9⟩ := hNonadj x z hx hzQ hxz (hPureMiss x z hx hzQ hpx)
  have hyzMiss : ¬ G.Adj y z := by
    by_cases hp : PureAt G y
    · exact hPureMiss y z hyQ hzQ hp
    have hq : PureAt G z := by
      by_contra h
      exact rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines
        c hH hAlpha hSp hGrade hu hu9 hu6 ha haH hyH hzH (hPriv y hyQ) (hPriv z hzQ) hyz hy9 hz9 hp h
    exact fun h => hPureMiss z y hzQ hyQ hq h.symm
  have hTriple : G.IsIndepSet ({x,y,z} : Finset (Fin 67)) := indep_insert_of_misses
    (indep_insert_of_misses (by simp : G.IsIndepSet ({z} : Finset (Fin 67)))
      (fun w hw => by rw [mem_singleton.mp hw]; exact hyzMiss))
    (fun w hw => hPureMiss x w hx (insert_subset hyQ (singleton_subset_iff.mpr hzQ) hw) hpx)
  have hSet3 : ({x,y,z} : Finset (Fin 67)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
  have hSetQ : ({x,y,z} : Finset (Fin 67)) ⊆ Q :=
    insert_subset hx (insert_subset hyQ (singleton_subset_iff.mpr hzQ))
  exact rank_eleven_six_spoke_nine_six_no_independent_private_triple
    c hH hAlpha hSp hGrade hu hu9 hu6 ha hSet3 (fun w hw => hPriv w (hSetQ hw)) hTriple

#print axioms rank_eleven_six_spoke_nine_six_low_slot_two_of_old_grade_eight
end Erdos151.Order67
