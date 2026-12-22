import Order67ThirteenHighElevenZeroUniqueFourTripleTenFive

/-! A large exterior column forces a grade-ten old spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_large_column_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hw : w ∈ H \ insert p (H.filter (Bare G p)))
    (hCol : bareContacts G (H.filter (Bare G p)) w = 3) :
    ∃! s, s ∈ H.filter (Bare G p) ∧ bareDegree G s = 10 := by
  let S := H.filter (Bare G p)
  let B := bareRow G p
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hBHigh : B ∩ H = S := by ext x; simp [S,B,bareRow,and_comm]
  have hS7 : S.card = 7 := by
    have h := (bare_row_cut (G := G) (H := H) p).1
    rw [hBHigh] at h
    omega
  have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hwB : w ∉ B := fun h => (mem_sdiff.mp hw).2
    (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,(mem_filter.mp h).2⟩))
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self _ _)
  have hPC : bareContacts G B p = 11 := by
    have hf : B.filter (Bare G p) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (B.filter (Bare G p)).card = 11
    rw [hf,hB11]
  have hWC : 3 ≤ bareContacts G B w := by
    have hs : S ⊆ B := hBHigh ▸ inter_subset_left
    have hl := card_le_card (filter_subset_filter (Bare G w) hs)
    change bareContacts G S w ≤ bareContacts G B w at hl
    exact hCol ▸ hl
  have hpOut : p ∈ (univ : Finset (Fin 67)) \ B := mem_sdiff.mpr ⟨mem_univ _,hpB⟩
  have hwOut : w ∈ (univ : Finset (Fin 67)) \ B := mem_sdiff.mpr ⟨mem_univ _,hwB⟩
  have hPair : ({p,w} : Finset (Fin 67)) ⊆ univ \ B :=
    insert_subset hpOut (singleton_subset_iff.mpr hwOut)
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G B x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hwp.symm),sum_singleton] at hEx
  have hInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hLocal := ordinary_local_of_maximum_independent hInd (hB11.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hInd hLocal hB11
  change 74 ≤ effective G B at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ univ \ B, (bareContacts G B x - 2) at hRaw
  have hPart := card_sdiff_add_card_inter B H
  rw [hBHigh] at hPart
  have hLow4 : (B \ H).card = 4 := by omega
  have hLow := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow4] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left,hBHigh] at hSplit
  have hFloorS : 64 ≤ ∑ x ∈ S, bareDegree G x := by omega
  have hFound : ∃ s ∈ S, bareDegree G s = 10 := by
    by_contra! hn
    have ht := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => 9) (fun x hx => by
      obtain ⟨hxH,hBare⟩ := mem_filter.mp hx
      have hc := hUnique x hxH hBare.1.ne.symm
      have hNot := hn x hx
      omega)
    rw [sum_const,smul_eq_mul,hS7] at ht
    omega
  obtain ⟨s,hs,hs10⟩ := hFound
  have hCenter := rank_eleven_zero_unique_four_center_profile
    c hH hAlpha hZero hpH hp11 hp4 rfl hS7 hBHigh
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 := by
    have h := hCenter.1
    unfold sevenDeficit at h
    rwa [hBHigh] at h
  have hOne := rank_eleven_zero_unique_four_at_most_one_ten
    c hH hAlpha (filter_subset _ _ : S ⊆ H) hDelta
    (fun x hx hb => rank_eleven_zero_unique_four_no_D_spoke
      c hH hAlpha hZero hpH hp11 hp4 hUnique hx hb)
  refine ⟨s,⟨hs,hs10⟩,?_⟩
  intro x hx
  have hxT : x ∈ S.filter (fun u => bareDegree G u = 10) := mem_filter.mpr hx
  have hsT : s ∈ S.filter (fun u => bareDegree G u = 10) := mem_filter.mpr ⟨hs,hs10⟩
  exact Finset.card_le_one.mp hOne x hxT s hsT

#print axioms rank_eleven_zero_unique_four_large_column_old_ten

open Classical in
theorem rank_eleven_zero_unique_four_has_old_and_exterior_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    (∃! s, s ∈ S ∧ bareDegree G s = 10) ∧
      ∃ U ⊆ W, G.IsIndepSet U ∧ U.card = 3 ∧
        ∃ w ∈ U, bareDegree G w = 10 ∧ spokes G H w = 5 ∧ bareContacts G S w = 3 := by
  intro S W
  obtain ⟨U,hSub,hInd,hU3,w,hw,hw10,hw5,hCol⟩ :=
    rank_eleven_zero_unique_four_triple_has_ten_five
      c hH hAlpha hZero hpH hp11 hp4 hUnique
  exact ⟨rank_eleven_zero_unique_four_large_column_old_ten
    c hH hAlpha hZero hpH hp11 hp4 hUnique (hSub hw) hCol,
    U,hSub,hInd,hU3,w,hw,hw10,hw5,hCol⟩

#print axioms rank_eleven_zero_unique_four_has_old_and_exterior_ten
end Erdos151.Order67
