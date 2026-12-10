import Order67PEmptyFourMixedLeafTwelve
import Order67PEmptyFourNoTwelve

/-! A bare mixed edge excludes grade eleven in the four-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_no_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (huv : Bare G u v) {a : Fin 67} (ha : a ∈ H) : bareDegree G a ≠ 11 := by
  intro ha11
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let N := H.filter (Bare G a)
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hInact (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : ¬ Bare G a x :=
    fun h => noP_four_no_active_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx8 ha (hSym h) ha11
  have ha3 := noP_four_inactive_grade_eleven_spokes_le_three hG hNo14 hH hLow hSpokes hAlpha hP hCount
    ha ha11 hInact
  have haX : a ∈ X := mem_sdiff.mpr ⟨ha,fun h => by have := (mem_filter.mp h).2; omega⟩
  have hNSub : N ⊆ X.erase a := by
    intro x hx
    obtain ⟨hxH,hax⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hax.1.ne.symm,mem_sdiff.mpr ⟨hxH,fun hxU => hInact x hxH (mem_filter.mp hxU).2 hax⟩⟩
  have hX9 : X.card = 9 := by
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hCount]
  obtain ⟨hRow,hRow'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
  rw [hRow'] at hRow
  change N.card + spokes G H a = bareDegree G a at hRow
  have hN : N = X.erase a := eq_of_subset_of_card_le hNSub (by rw [card_erase_of_mem haX,hX9]; omega)
  have hNX : G.IsIndepSet (X.erase a) := by
    rw [← hN]
    intro x hx y hy hxy hAdj
    exact (mem_filter.mp hx).2.2 ⟨y,(mem_filter.mp hy).2.1.symm,hAdj.symm⟩
  obtain ⟨J,hJ,_,hvJ,_,_,_,_,hJU,_⟩ :=
    noP_four_mixed_leaf_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  change J ∩ U = U.erase u at hJU
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 : I.card = 13 := hI.card_eq.trans hAlpha
  obtain ⟨hUI,hd,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI.isIndepSet hI13
  change U ⊆ I at hUI
  have huI := hUI (mem_filter.mpr ⟨hu,hu8⟩)
  have hvI : v ∉ I := fun h => hI.isIndepSet huI h huv.1.ne huv.1
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hvI (hUI h)⟩
  have hav : v ≠ a := fun he => hInact u hu hu8 (he ▸ hSym huv)
  have haI : a ∉ I := by
    intro haI
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨haI,ha⟩)
    omega
  have hVRow : (I ∩ H).filter (Bare G v) ⊆ {u} := by
    intro x hx
    obtain ⟨⟨hxI,hxH⟩,hvx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    by_cases hxU : x ∈ U
    · by_cases he : x = u
      · exact mem_singleton.mpr he
      · have hxJU : x ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨he,hxU⟩
        exact (hJ hvJ (mem_inter.mp hxJU).1 hvx.1.ne hvx.1).elim
    · exact (hNX (mem_erase.mpr ⟨hav,hvX⟩)
        (mem_erase.mpr ⟨fun he => haI (he ▸ hxI),mem_sdiff.mpr ⟨hxH,hxU⟩⟩)
        hvx.1.ne hvx.1).elim
  have hb := card_le_card hVRow
  rw [card_singleton] at hb
  change bareContacts G (I ∩ H) v ≤ 1 at hb
  have hc := (noP_four_hubs_maximum_crossings hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hI.isIndepSet hI13).2 v hv hvI
  omega

#print axioms noP_four_mixed_no_eleven
end Erdos151.Order67.ThirteenHighThirteen
