import Order67ThirteenHighTwelveElevenFourPairExclusiveD

/-! Two (11,4) hubs force four retained D spokes but only two can be selected. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_no_two_eleven_four_hubs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) : False := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  obtain ⟨ q, hq, hq10, hq6 ⟩ := rank_twelve_eleven_four_pair_has_common_d c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4
  obtain ⟨ d, a, hda, hdOut, haOut, hqd, hqa, hd10, hd6, ha9, ha7 ⟩ :=
    rank_twelve_eleven_four_pair_common_d_forces_outside_d_a c hH hAlpha hSpokes
      huH hu11 hu4 hvH hvu hv11 hv4 hq hq10 hq6
  have hClasses := rank_twelve_eleven_four_pair_row_exclusive_d c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hq hq10 hq6
  have hqGeo := rank_twelve_eleven_four_pair_common_d_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hq hq10 hq6
  have hdH := (mem_sdiff.mp hdOut).1
  have hdNoUnion := (mem_sdiff.mp hdOut).2
  have hdu : d ≠ u := by intro he; subst d; omega
  have hdv : d ≠ v := by intro he; subst d; omega
  have hduBare : ¬ Bare G u d := by
    intro hud
    exact hdNoUnion (mem_union_left _ (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hud ⟩, hdH ⟩))
  have hdvBare : ¬ Bare G v d := by
    intro hvd
    exact hdNoUnion (mem_union_right _ (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hvd ⟩, hdH ⟩))
  have hdW : d ∈ (H \ bareRow G u).erase u := by
    refine mem_erase.mpr ⟨ hdu, mem_sdiff.mpr ⟨ hdH, ?_ ⟩ ⟩
    intro hdB
    exact hduBare (mem_filter.mp hdB).2
  obtain ⟨ I, hI, hLocal, hI11, hI6, huI, hKeep, hRet, hTotal, hTypes ⟩ :=
    rank_twelve_eleven_four_pair_outside_d_successor c hH hAlpha hSpokes
      huH hu11 hu4 hvH hvu hv11 hv4 hdW hd10 hd6 hdvBare
  have hTwo := rank_twelve_eleven_four_external_d_successor_two_d c hH hAlpha hSpokes
    hdH hI hLocal hI11 hI6 hRet hTotal hTypes
  let E := bareRow G d ∩ H
  have hE4 : E.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change E.card + spokes G H d = bareDegree G d at hc
    omega
  have hDall : ∀ x ∈ E, bareDegree G x = 10 ∧ spokes G H x = 6 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hdx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxUnion : x ∈ U ∪ V := by
      by_contra hn
      have hxOut : x ∈ H \ (U ∪ V) := mem_sdiff.mpr ⟨ hxH, hn ⟩
      have hxQ : x ∈ H.filter (Bare G q) := hqGeo.symm ▸ hxOut
      have hdQ : d ∈ bareRow G q := mem_filter.mpr ⟨ mem_univ _, hqd ⟩
      have hxQrow : x ∈ bareRow G q := mem_filter.mpr ⟨ mem_univ _, (mem_filter.mp hxQ).2 ⟩
      exact (bare_row_independent q) hdQ hxQrow hdx.1.ne hdx.1
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · have hxC : x ∈ U ∩ V := mem_inter.mpr ⟨ hxU, hxV ⟩
        by_cases hxq : x = q
        · subst x
          exact ⟨ hq10, hq6 ⟩
        · have hxA := hClasses.2.2 x (mem_erase.mpr ⟨ hxq, hxC ⟩)
          have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
          have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2
          have hxu : Bare G x u := ⟨ hux.1.symm, fun ⟨ z, hxz, huz ⟩ => hux.2 ⟨ z, huz, hxz ⟩ ⟩
          have hxv : Bare G x v := ⟨ hvx.1.symm, fun ⟨ z, hxz, hvz ⟩ => hvx.2 ⟨ z, hvz, hxz ⟩ ⟩
          have hxd : Bare G x d := ⟨ hdx.1.symm, fun ⟨ z, hxz, hdz ⟩ => hdx.2 ⟨ z, hdz, hxz ⟩ ⟩
          have hSub : ({u,v,d} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨ huH, hxu ⟩
            · exact mem_filter.mpr ⟨ hvH, hxv ⟩
            · exact mem_filter.mpr ⟨ hdH, hxd ⟩
          have hp : ({u,v,d} : Finset (Fin 67)).card = 3 := by simp [hvu.symm, hdu.symm, hdv.symm]
          have hh := card_le_card hSub
          rw [hp] at hh
          change 3 ≤ bareContacts G H x at hh
          have hc := (bare_row_cut (G := G) (H := H) x).1
          have he := (bare_row_cut (G := G) (H := H) x).2
          omega
      · exact hClasses.1 x (mem_sdiff.mpr ⟨ hxU, hxV ⟩)
    · have hxV : x ∈ V := (mem_union.mp hxUnion).resolve_left hxU
      exact hClasses.2.1 x (mem_sdiff.mpr ⟨ hxV, hxU ⟩)
  have hSubD : E ⊆ (I ∩ H).filter (fun x => spokes G H x = 6) := by
    intro x hx
    exact mem_filter.mpr ⟨ mem_inter.mpr ⟨ hKeep hx, (mem_inter.mp hx).2 ⟩, (hDall x hx).2 ⟩
  have hh := card_le_card hSubD
  rw [hE4, hTwo] at hh
  omega

#print axioms rank_twelve_no_two_eleven_four_hubs
end Erdos151.Order67
