import Order67ThirteenHighElevenOneFourSpokeRemainder
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! A (9,7) high with two isolates has a tight six-high eleven-set successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_four_spoke_independent_remainder
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (huH : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4)
    (hIndW : G.IsIndepSet (((H \ insert p (isolates G H)) \ H.filter (Bare G p)) : Finset (Fin 67)))
    (hGradeW : ∀ x ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p), bareDegree G x ≤ 9)
    (huW : u ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p)) : False := by
  let S := H.filter (Bare G p)
  let W := (H \ insert p (isolates G H)) \ S
  let U := isolates G H
  let A := bareRow G u
  let L := A \ H
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hA2 : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hL7 : L.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hn,hLost,_⟩ := enlargement_chain_bounds hChain
  change J.card = A.card + m at hn
  change (A \ J).card ≤ m at hLost
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hLow : 7 ≤ bareContacts G (J \ H) u + m := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ m at hLostL
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hh := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) u at hh
    omega
  have hAll : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hh
    omega
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let δ := sevenDeficit G H J
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  have hCap := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  change B + k ≤ 5 * J.card + 4 * (J ∩ H).card + δ at hCap
  obtain ⟨_,_,_,hW,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  rw [hp4] at hW
  have hCover (x : Fin 67) (hx : x ∈ H) (hxp : x ≠ p) (hxU : x ∉ U) :
      x ∈ S ∨ x ∈ W := by
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · exact Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,fun h => (mem_insert.mp h).elim hxp hxU⟩,hs⟩)
  have hAHS : A ∩ H ⊆ S := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hux := (mem_filter.mp hxA).2
    have hxp : x ≠ p := fun he => (mem_sdiff.mp huW).2 ((hAdj u huH).mp (he ▸ hux.1).symm)
    have hxU : x ∉ U := fun h => hIso x h u huH hux.1.symm
    rcases hCover x hxH hxp hxU with h | h
    · exact h
    · exact False.elim (hIndW huW h hux.1.ne hux.1)
  let F := J ∩ H
  have hPoint (x : Fin 67) (hx : x ∈ F) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 + (if x = p then 2 else 0) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxp : x = p
    · subst x
      have hn : p ∉ U := fun hi => by have := (mem_filter.mp hi).2; omega
      simp [hn,hp11]
    · by_cases hxU : x ∈ U
      · simp [hxU,hxp,rank_eleven_isolated_high_grade_eight hIso hxU]
      · have h := (hCover x hxH hxp hxU).elim
          (rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11) (hGradeW x)
        simpa [hxU,hxp] using h
  have hSel : F.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [F,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hHraw := sum_le_sum hPoint
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,hSel,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at hHraw
  change (∑ x ∈ F, bareDegree G x) + k ≤ F.card * 9 + _ at hHraw
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ F, bareDegree G x) = B at hPart
  have hCard := card_sdiff_add_card_inter J H
  change (J \ H).card + F.card = J.card at hCard
  have hP1 : (F.filter (fun x => x = p)).card ≤ 1 := by
    simpa using card_le_card (show F.filter (fun x => x = p) ⊆ {p} from fun x hx =>
      mem_singleton.mpr (mem_filter.mp hx).2)
  have hRaw' : B + k ≤ 5 * J.card + 4 * F.card + 2 := by omega
  have hRawNoP (hpJ : p ∉ J) : B + k ≤ 5 * J.card + 4 * F.card := by
    have he : F.filter (fun x => x = p) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hpJ ((mem_filter.mp hx).2 ▸ (mem_inter.mp (mem_filter.mp hx).1).1)
    rw [he,card_empty] at hHraw
    omega
  have hFull (hg : F.card = 2 + 2 * m) : p ∉ J := by
    have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain (by rw [hA2]; exact hg)).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ H).card by omega)
    have hpx := (mem_filter.mp (hAHS hx)).2.1
    exact fun hpJ => hJ hpJ (hKeep hx) hpx.ne hpx
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  change F.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    have ht4 : F.card = 4 := by omega
    have hNo := hRawNoP (hFull (by omega))
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have hF6 : F.card = 6 := by omega
    have hpJ := hFull (by omega)
    have hNo := hRawNoP hpJ
    have hk0 : k = 0 := by omega
    have hComp : (F \ S) ⊆ W.erase u := by
      intro x hx
      obtain ⟨hxF,hxS⟩ := mem_sdiff.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxF
      have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
      have hxU : x ∉ U := by
        intro h
        have hm : x ∈ J ∩ U := mem_inter.mpr ⟨hxJ,h⟩
        have he : J ∩ U = ∅ := card_eq_zero.mp hk0
        rw [he] at hm
        exact notMem_empty _ hm
      exact mem_erase.mpr ⟨fun he => huJ (he ▸ hxJ),(hCover x hxH hxp hxU).resolve_left hxS⟩
    have hFew := card_le_card hComp
    rw [card_erase_of_mem huW,hW] at hFew
    have hSplit := card_sdiff_add_card_inter F S
    have hRet : F ∩ S ⊆ J.filter (Bare G p) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩
    have hMore := card_le_card hRet
    change (F ∩ S).card ≤ bareContacts G J p at hMore
    have hup : u ≠ p := fun h => (mem_sdiff.mp (mem_sdiff.mp huW).1).2 (mem_insert.mpr (Or.inl h))
    have hPair : ({u,p} : Finset (Fin 67)) ⊆ univ \ J :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ p,hpJ⟩))
    have hExtra := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hup),sum_singleton] at hExtra
    omega

#print axioms rank_eleven_one_eight_four_spoke_independent_remainder
end Erdos151.Order67
