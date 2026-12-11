import Order67ThirteenHighElevenZeroUniqueFourHasTriple
import Order67ThirteenHighElevenZeroUniqueThreeOldTen
import Order67ThirteenHighElevenZeroUniqueThreeNoAColumns

/-! With an old ten-five but no old nine-seven, all exterior highs have grade at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

private theorem reverseBareNoA {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

open Classical in
theorem rank_eleven_zero_unique_three_no_A_old_ten_exterior_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    ∀ x ∈ H \ insert p (H.filter (Bare G p)), bareDegree G x ≤ 8 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let d := fun u => 7 - spokes G H u
  obtain ⟨hs5,hFull,hIndW⟩ := rank_eleven_zero_unique_three_old_ten_full_exterior
    c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10
  obtain ⟨hDef,_,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  change (∑ u ∈ S, d u) = 4 at hDef
  have hCols := rank_eleven_zero_unique_three_no_old_A_columns
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  have hExt (x : Fin 67) (hx : x ∈ W) : H.filter (Bare G x) = S.filter (Bare G x) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvH,hxv⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨?_,hxv⟩
      by_contra hvS
      have hvp : v ≠ p := fun he => (mem_sdiff.mp hx).2
        (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,reverseBareNoA (he ▸ hxv)⟩))
      have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hvS⟩
      exact hIndW hx hvW hxv.1.ne hxv.1
    · intro h
      obtain ⟨hvS,hxv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hvS).1,hxv⟩
  have hSp (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 7 := by
    have hc := c.spokesCap x hx
    by_contra! hn
    have he : spokes G H x = 8 := by omega
    have hPos : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    omega
  have hExtEq (x : Fin 67) (hx : x ∈ W) : 2 + spokes G H x = bareDegree G x := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) x
    rw [hr] at h
    change (H.filter (Bare G x)).card + spokes G H x = _ at h
    rw [hExt x hx] at h
    have h2 : (S.filter (Bare G x)).card = 2 := hCols x hx
    omega
  have hTwoTen : (S.filter (fun u => bareDegree G u = 10)).card ≤ 2 := by
    let T := S.filter (fun u => bareDegree G u = 10)
    have hl := sum_le_sum (s := T) (f := fun _ => 2) (g := d) (fun u hu => by
      obtain ⟨huS,hu10⟩ := mem_filter.mp hu
      rcases hTypes u huS with h | h | h
      · omega
      · omega
      · simp [d,h.2])
    rw [sum_const,smul_eq_mul] at hl
    have hh := sum_le_sum_of_subset_of_nonneg (f := d) (show T ⊆ S from filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)
    change T.card ≤ 2
    omega
  intro x hx
  have hxH := (mem_sdiff.mp hx).1
  have hxBound := hSp x hxH
  have hxEq := hExtEq x hx
  by_contra! hn
  have hx9 : bareDegree G x = 9 := by omega
  have hx7 : spokes G H x = 7 := by omega
  let A := bareRow G x
  let R := A ∩ H
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card x).trans hx9
  have hRF : R = S.filter (Bare G x) := by
    rw [←hExt x hx]
    ext v
    simp [R,A,bareRow,and_comm]
  have hR2 : R.card = 2 := hRF.symm ▸ hCols x hx
  have hRsub : R ⊆ S := hRF.symm ▸ filter_subset _ _
  have hsR : s ∈ R := by
    rw [hRF]
    exact mem_filter.mpr ⟨hs,reverseBareNoA (mem_filter.mp (hFull hx)).2⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (R.erase s).card by rw [card_erase_of_mem hsR,hR2]; decide)
  obtain ⟨hts,htR⟩ := mem_erase.mp ht
  have htS := hRsub htR
  have htH := (mem_filter.mp htS).1
  have htp : Bare G t p := reverseBareNoA (mem_filter.mp htS).2
  have htx : Bare G t x := reverseBareNoA (mem_filter.mp (mem_inter.mp htR).1).2
  have hpx : p ≠ x := fun he => (mem_sdiff.mp hx).2 (he ▸ mem_insert_self _ _)
  have hTpair : ({p,x} : Finset (Fin 67)) ⊆ H.filter (Bare G t) :=
    insert_subset (mem_filter.mpr ⟨hpH,htp⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hxH,htx⟩))
  have hTC := card_le_card hTpair
  rw [card_pair hpx] at hTC
  obtain ⟨htCut,htRow⟩ := bare_row_cut (G := G) (H := H) t
  rw [htRow] at htCut
  change (H.filter (Bare G t)).card + spokes G H t = _ at htCut
  have htDef : 1 ≤ d t := by
    dsimp [d]
    rcases hTypes t htS with h | h | h <;> omega
  have hPairR : ({t,s} : Finset (Fin 67)) ⊆ R :=
    insert_subset htR (singleton_subset_iff.mpr hsR)
  have hD := sum_le_sum_of_subset_of_nonneg (f := d) hPairR (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hts),sum_singleton] at hD
  have hsDef : d s = 2 := by simp [d,hs5]
  have hOldDef : 3 ≤ ∑ v ∈ R, (7 - spokes G H v) := by
    change 3 ≤ ∑ v ∈ R, d v
    omega
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 hx9 hx7 hUnique
  have hLoc : OrdinaryLocal G J := by
    by_contra h
    obtain ⟨K,hK,hNext⟩ := exists_ordinary_enlargement_step hJ h
    have hChain : EnlargementChain A K 2 := .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl K))
    exact rank_eleven_zero_nine_seven_no_two_steps_of_old_deficit c hH hAlpha hZero hxH hx9 hx7
      hOldDef hK hChain
  have hJ10 : J.card = 10 := hStep.size.trans (by rw [hA9])
  have hEff := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  change 63 ≤ effective G J at hEff
  have hSubR : A ∩ J ⊆ J.filter (Bare G x) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hParts := card_sdiff_add_card_inter A J
  have hCon := card_le_card hSubR
  change _ ≤ bareContacts G J x at hCon
  have h8 : 8 ≤ bareContacts G J x := by omega
  have hxJ : x ∉ J := by
    intro hh
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (J.filter (Bare G x)).card by
      change 0 < bareContacts G J x
      omega)
    have hvb := (mem_filter.mp hv).2
    exact hJ hh (mem_filter.mp hv).1 hvb.1.ne hvb.1
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ v ∈ univ \ J, (bareContacts G J v - 2) at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,hxJ⟩)
  let T := J ∩ H
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change T.card + (R \ J).card ≤ R.card + 2 * 1 at hWidth
  have hLo := sum_le_sum (s := J \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : T ⊆ J)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ v ∈ J \ H, bareDegree G v) + (∑ v ∈ T, bareDegree G v) = _ at hSplit
  have hTP := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = _ at hTP
  have hTen : (∑ v ∈ T, bareDegree G v) ≤ 10 * T.card + 1 := by
    have hPt : ∀ v ∈ T, bareDegree G v ≤ 10 + if v = p then 1 else 0 := by
      intro v hv
      by_cases h : v = p
      · simp [h,hp11]
      · simpa [h] using hUnique v (mem_inter.mp hv).2 h
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    simp only [sum_ite_eq'] at h
    split at h <;> omega
  have hT4 : T.card = 4 := by omega
  have hKeep : R ⊆ J := by apply sdiff_eq_empty_iff_subset.mp; apply card_eq_zero.mp; omega
  have hpJ : p ∉ J := fun h => hJ (hKeep htR) h htp.1.ne htp.1
  have hJGrade : (∑ v ∈ T, bareDegree G v) ≤ 9 * T.card + 2 := by
    have hPt : ∀ v ∈ T, bareDegree G v ≤ 9 + if bareDegree G v = 10 then 1 else 0 := by
      intro v hv
      obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
      have hvp : v ≠ p := fun he => hpJ (he ▸ hvJ)
      have hb := hUnique v hvH hvp
      split <;> omega
    have hFilt : T.filter (fun u => bareDegree G u = 10) ⊆ S.filter (fun u => bareDegree G u = 10) := by
      intro v hv
      obtain ⟨hvT,hv10⟩ := mem_filter.mp hv
      obtain ⟨hvJ,hvH⟩ := mem_inter.mp hvT
      have hvp : v ≠ p := fun he => hpJ (he ▸ hvJ)
      refine mem_filter.mpr ⟨?_,hv10⟩
      by_contra hn'
      have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hn'⟩
      have := hExtEq v hvW
      have := hSp v hvH
      omega
    have hh := (card_le_card hFilt).trans hTwoTen
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul,mul_one] at h
    omega
  omega

#print axioms rank_eleven_zero_unique_three_no_A_old_ten_exterior_grade_le_eight
end Erdos151.Order67
