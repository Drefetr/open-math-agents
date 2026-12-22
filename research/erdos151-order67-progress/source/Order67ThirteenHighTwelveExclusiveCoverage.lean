import Order67PrivateGroups
import Order67ThirteenHighTwelveEightTenExclusive

/-! A maximum twelve pays for exclusive lows through residual vertices, private slots and low edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem exclusive_lows_coverage_of_independent_twelve
    {n : ℕ} {G : SimpleGraph (Fin n)} {I H U F : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hUH : U ⊆ H) (hFH : Disjoint F H)
    (hLow : ∀ a ∈ I \ H, bareDegree G a ≤ 5)
    (hExclusive : ∀ x ∈ F, ∃ u ∈ U, Bare G u x ∧ ∀ y ∈ H, y ≠ u → ¬ Bare G y x) :
    F.card ≤ 5 * (I \ H).card + 3 + 2 * (I ∩ U).card := by
  let L := I \ H
  let E := F ∩ I
  let O := F \ I
  let C := O.filter (fun x => ∃ a ∈ L, Bare G a x)
  let R := (O \ C).filter (fun x => ∀ a ∈ I, ¬ Bare G a x)
  let P := (O \ C) \ R
  have hCO : C ⊆ O := filter_subset _ _
  have hRMiss : R ⊆ O \ C := filter_subset _ _
  have hDisj : Disjoint I O := disjoint_left.mpr (fun _ hi ho => (mem_sdiff.mp ho).2 hi)
  have hFH' : Disjoint C H := hFH.mono_left (hCO.trans sdiff_subset)
  have hEL : E ⊆ L := fun x hx => by
    obtain ⟨hxF,hxI⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxI, fun hxH => disjoint_left.mp hFH hxF hxH⟩
  have hReserve (a : Fin n) (ha : a ∈ E) : ∃ v ∈ H, Bare G a v := by
    obtain ⟨v,hv,hva,_⟩ := hExclusive a (mem_inter.mp ha).1
    exact ⟨v,hUH hv,hva.1.symm,fun ⟨w,hw1,hw2⟩ => hva.2 ⟨w,hw2,hw1⟩⟩
  have hCountC : C.card + E.card ≤ 5 * L.card :=
    card_bare_touched_add_reserved_le hEL hFH' hLow hReserve (fun _ hx => (mem_filter.mp hx).2)
  have hCountR : R.card ≤ 3 :=
    bare_residual_card_le_three_of_independent_twelve hG hNo14 hI hI12
      (hDisj.mono_right (hRMiss.trans sdiff_subset)) (fun a ha x hx => (mem_filter.mp hx).2 a ha)
  have hPO : P ⊆ O := (sdiff_subset : P ⊆ O \ C).trans sdiff_subset
  have hContacts (x : Fin n) (hx : x ∈ P) : ∃ u ∈ I ∩ U, Bare G u x ∧ ∀ a ∈ I.erase u, ¬ Bare G a x := by
    obtain ⟨hxC,hxR⟩ := mem_sdiff.mp hx
    obtain ⟨hxO,hxC⟩ := mem_sdiff.mp hxC
    obtain ⟨u,hu,hux,hUnique⟩ := hExclusive x (mem_sdiff.mp hxO).1
    have hNoOther (a : Fin n) (ha : a ∈ I) (hne : a ≠ u) : ¬ Bare G a x := by
      by_cases haH : a ∈ H
      · exact hUnique a haH hne
      · intro hax
        exact hxC (mem_filter.mpr ⟨hxO,a,mem_sdiff.mpr ⟨ha,haH⟩,hax⟩)
    have huI : u ∈ I := by
      by_contra hn
      exact hxR (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxO,hxC⟩, fun a ha => hNoOther a ha (fun h => hn (h ▸ ha))⟩)
    exact ⟨u,mem_inter.mpr ⟨huI,hu⟩,hux,fun a ha => hNoOther a (mem_of_mem_erase ha) (mem_erase.mp ha).1⟩
  have hCountP : P.card ≤ 2 * (I ∩ U).card := by
    simpa [hI12] using bare_private_card_le_anchor_subset hNo14 hI
      (inter_subset_left : I ∩ U ⊆ I) (hDisj.mono_right hPO) hContacts
  have hCountF : O.card + E.card = F.card := card_sdiff_add_card_inter F I
  have hCountO := card_sdiff_add_card_eq_card hCO
  have hCountMiss := card_sdiff_add_card_eq_card hRMiss
  change P.card + R.card = (O \ C).card at hCountMiss
  change F.card ≤ 5 * L.card + 3 + 2 * (I ∩ U).card
  omega

#print axioms exclusive_lows_coverage_of_independent_twelve
end Erdos151.Order67
