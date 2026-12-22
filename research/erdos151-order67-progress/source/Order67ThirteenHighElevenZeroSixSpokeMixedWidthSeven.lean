import Order67ThirteenHighElevenZeroSixSpokeMixedPhysicalHelpers

/-! The six omitted highs of a width-seven support fit a short cover certificate. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_mixed_width_seven_impossible
    (cert : ∀ (i : Fin 38) (d : Fin 6 → Fin 3) (j : Fin 3), checkMixedCoverSeven i d j)
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (h7 : (I ∩ H).card = 7) : False := by
  let S := I ∩ H
  let W := H \ I
  let P := S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
  obtain ⟨hP5,hCases⟩ := rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI hI11
  change 5 ≤ P.card at hP5
  have hSix : ∀ x ∈ S, spokes G H x = 6 := by
    rcases hCases with ⟨h6,_,_⟩ | ⟨_,_,h⟩
    · omega
    · exact h
  obtain ⟨hDom,hBounds⟩ := rank_eleven_six_spoke_mixed_maximum_crossing_bounds c hH hAlpha hSp hGrade hNo hI hI11
  obtain ⟨_,hUp,hL,hU,hUP⟩ := hBounds.resolve_left (fun h => by have := h.1; omega)
  have hW6 : W.card = 6 := by
    have hp := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hp
    change W.card + (I ∩ H).card = H.card at hp
    omega
  obtain ⟨i,e,he,hAdj⟩ := mixed_bare_label (G := G) hW6 atlasLevel6Rows (m := 38) (fun B hB => by
    obtain ⟨Q,hQ,hIso⟩ := atlasEightCover6 B hB
    exact ⟨Q,by simpa [atlasEightReps6] using hQ,hIso⟩)
  let B := atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])
  let cap (a : Fin 6) := bareContacts G S (e a)
  have heW (a : Fin 6) : e a ∈ W := he ▸ mem_map.mpr ⟨a,mem_univ _,rfl⟩
  let d (a : Fin 6) : Fin 3 := ⟨cap a - 2,by
    have := hUp (e a) (heW a)
    change cap a ≤ 4 at this
    omega⟩
  have hP7 : P.card ≤ 7 := (card_le_card (filter_subset _ _)).trans h7.le
  let j : Fin 3 := ⟨P.card - 5,by omega⟩
  have hd (a : Fin 6) : 2 + (d a).val = cap a := by
    have h := hDom (e a) (heW a)
    change 2 ≤ cap a at h
    change 2 + (cap a - 2) = cap a
    omega
  have hj : 5 + j.val = P.card := by change 5 + (P.card - 5) = P.card; omega
  have hSum : (∑ a : Fin 6, cap a) = ∑ w ∈ W, bareContacts G S w := by
    simp only [←he,sum_map,cap]
  have hc := cert i d j
  change (∑ a : Fin 6, (2 + (d a).val)) ≤ 14 → 2 * (5 + j.val) ≤ (∑ a : Fin 6, (2 + (d a).val)) →
    (∑ a : Fin 6, (2 + (d a).val)) ≤ 7 + (5 + j.val) →
    mixedSmallCover (mixedSupportPairSeven B (fun a => 2 + (d a).val))
      (fun a => 2 + (d a).val) (5 + j.val) at hc
  simp only [hd,hj] at hc
  obtain ⟨C,hCost,hCover⟩ := hc (hSum.trans_le hU) (hL.trans_eq hSum.symm) (hSum.trans_le hUP)
  have hHit (v : Fin 67) (hv : v ∈ P) : ∃ a ∈ C, Bare G v (e a) := by
    obtain ⟨hvS,hv8,hv6⟩ := mem_filter.mp hv
    obtain ⟨a,ha,b,hb,T,hab,hva,hvb,hDef,haT,hbT,hTH,hTI,hT3,hNine,hCap⟩ :=
      mixed_physical_pair c hH hAlpha hSp hGrade hNo hI (mem_inter.mp hvS).1
        (mem_inter.mp hvS).2 hv8 hv6
    have hTW : T ⊆ W := by
      intro x hx
      have hxH := hTH hx
      refine mem_sdiff.mpr ⟨hxH,?_⟩
      intro hxI
      have hs := hSix x (mem_inter.mpr ⟨hxI,hxH⟩)
      have hp := hNo x hxH (hNine x hx)
      omega
    let R : Finset (Fin 6) := univ.filter (fun x => e x ∈ T)
    have hR := mixed_bare_cut_preimage he hTW
    change R.map e = T at hR
    have hR3 : R.card = 3 := by rw [←card_map e,hR,hT3]
    have hMapT (x : Fin 67) (hx : x ∈ T) : ∃ a ∈ R, e a = x :=
      mem_map.mp (hR.symm ▸ hx)
    obtain ⟨a',ha',rfl⟩ := hMapT a haT
    obtain ⟨b',hb',rfl⟩ := hMapT b hbT
    have hDegree (z : Fin 6) : cap z + B.degree z + spokes G H (e z) = bareDegree G (e z) := by
      rw [mixed_bare_cut_degree he hAdj]
      exact mixed_bare_cut_total_degree (H := H) (I := I) (e z)
    have hER (z : Fin 6) (hz : z ∈ R) : e z ∈ T := hR ▸ mem_map.mpr ⟨z,hz,rfl⟩
    have hRel : mixedSupportPairSeven B cap a' b' := by
      refine ⟨fun h => hab (congrArg e h),?_,R,mem_powersetCard.mpr ⟨subset_univ _,hR3⟩,ha',hb',?_,?_⟩
      · have hda := hDegree a'
        have hdb := hDegree b'
        have hna := hNine _ haT
        have hnb := hNine _ hbT
        rcases hDef with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact mixed_bare_cut_compatible hAdj (fun z => (mem_sdiff.mp (heW z)).1) hR hR3 hTI hCap
      · intro z hz
        have h9 := hNine _ (hER z hz)
        have hs := hNo _ (hTH (hER z hz)) h9
        have hsplit := hDegree z
        omega
    exact (hCover a' b' hRel).elim (fun h => ⟨a',h,hva⟩) (fun h => ⟨b',h,hvb⟩)
  have hK := mixed_bare_cover_capacity C (filter_subset _ _ : P ⊆ S) hHit
  change P.card ≤ ∑ a ∈ C, cap a at hK
  change (∑ a ∈ C, cap a) < P.card at hCost
  omega

#print axioms rank_eleven_mixed_width_seven_impossible
end Erdos151.Order67
