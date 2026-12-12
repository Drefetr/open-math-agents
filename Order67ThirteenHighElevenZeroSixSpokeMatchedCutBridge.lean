import Order67ThirteenHighElevenZeroSixSpokeAllOldLocalDegree
import Order67ThirteenHighElevenZeroSixSpokeNineFivePure
import Order67ThirteenHighElevenZeroSixSpokeNinePure
import Order67ThirteenHighElevenZeroSixSpokeNineSixGeometry
import Order67ThirteenHighElevenZeroSixSpokeNineSixPureOld

/-!
In the matched cut, the private swap gives a second omitted vertex at
least three bare contacts. The raw bound forces both inserted highs to
have grade nine, contrary to the spoke deficit budget.
-/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open AtMostFiveHigh (fiber fiber_private four_clique_absurd)

open Classical in
theorem local_ten_two_columns_force_grade_nine
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J)
    (hJ10 : J.card = 10) (hWidth : (J ∩ H).card = 5)
    (huJ : u ∉ J) (hdJ : d ∉ J) (hud : u ≠ d)
    (hu8 : 8 ≤ bareContacts G J u) (hd3 : 3 ≤ bareContacts G J d) :
    ∀ x ∈ J ∩ H, bareDegree G x = 9 := by
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hSub : ({u,d} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hdJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hud),sum_singleton] at hEx
  have hLow := sum_le_sum (s := J \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hPart := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have h45 : 45 ≤ ∑ x ∈ J ∩ H, bareDegree G x := by omega
  intro x hx
  have hMax := hGrade x (mem_inter.mp hx).2
  have hSplit := sum_erase_add (J ∩ H) (bareDegree G) hx
  have hRest := sum_le_sum (s := (J ∩ H).erase x) (f := bareDegree G) (g := fun _ => 9)
    (fun y hy => hGrade y (mem_inter.mp (mem_of_mem_erase hy)).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hWidth] at hRest
  omega

open Classical in
theorem rank_eleven_private_pair_no_third_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d a x y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hdu : d ≠ u) (hdS : bareContacts G (bareRow G u ∩ H) d = 2)
    (ha : a ∈ bareRow G u)
    (hxH : x ∈ H) (hyH : y ∈ H) (hzH : z ∉ H) (hxy : x ≠ y)
    (hx : OrdinaryPrivateAt G (bareRow G u) a x)
    (hy : OrdinaryPrivateAt G (bareRow G u) a y)
    (hz : OrdinaryPrivateAt G (bareRow G u) a z) :
    ¬ Bare G d x := by
  intro hdx
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  obtain ⟨_,hp⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry
    c hH hAlpha hSp hGrade hu hu9 hu6
  have hzx : G.Adj z x := by
    by_contra hn
    have hne : z ≠ x := by intro e; subst z; exact hzH hxH
    exact hzH (hp a ha z x hz hx hne hn).2.1
  have hzy : G.Adj z y := by
    by_contra hn
    have hne : z ≠ y := by intro e; subst z; exact hzH hyH
    exact hzH (hp a ha z y hz hy hne hn).2.1
  have hMiss : ¬ G.Adj x y := fun h =>
    four_clique_absurd c.fourFree hx.2.1.symm hy.2.1.symm h hz.2.1 hzx hzy
  let J := insert x (insert y (A.erase a))
  have hSwap : G.IsIndepSet J ∧ OrdinaryEnlargementStep G A J :=
    ordinary_private_pair_enlargement hA ha hx hy hxy hMiss
  obtain ⟨hJ,hStep⟩ := hSwap
  obtain ⟨hLoc,hWidth,hKeep,hLow,_,hDef⟩ :=
    rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  have hxJ : x ∈ J := mem_insert_self _ _
  have hyJ : y ∈ J := mem_insert_of_mem (mem_insert_self _ _)
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hdJ : d ∉ J := fun hd => hJ hd hxJ hdx.1.ne hdx.1
  have hu8 : 8 ≤ bareContacts G J u := by
    have hsub : A.erase a ⊆ J.filter (Bare G u) := fun w hw =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hw),
        (mem_filter.mp (mem_of_mem_erase hw)).2⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ha,hA9] at h
    exact h
  have hd3 : 3 ≤ bareContacts G J d := by
    let C := (A ∩ H).filter (Bare G d)
    have hxC : x ∉ C := fun hw => hx.1 (mem_inter.mp (mem_filter.mp hw).1).1
    have hC : C.card = 2 := hdS
    have hsub : insert x C ⊆ J.filter (Bare G d) := by
      refine insert_subset (mem_filter.mpr ⟨hxJ,hdx⟩) ?_
      intro w hw
      exact mem_filter.mpr ⟨hKeep (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
    have h := card_le_card hsub
    rw [card_insert_of_notMem hxC,hC] at h
    exact h
  have hJ10 : J.card = 10 := by rw [hStep.size,hA9]
  have hNine := local_ten_two_columns_force_grade_nine
    c hGrade hJ hLoc hJ10 hWidth huJ hdJ hdu.symm hu8 hd3
  have hCost (w : Fin 67) (hw : w ∈ J ∩ H) (hwa : G.Adj w a) (hzw : G.Adj z w) :
      2 ≤ 6 - spokes G H w := by
    have hwH := (mem_inter.mp hw).2
    have hnp : ¬ PureAt G w := fun hpure => (hpure a hwa).2 ⟨z,hzw,hz.2.1⟩
    have hc := hSp w hwH
    have hn5 : spokes G H w ≠ 5 := fun hw5 =>
      hnp (rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hwH (hNine w hw) hw5)
    have hn6 : spokes G H w ≠ 6 := fun hw6 =>
      hnp (rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp
        (fun v hv => (hGrade v hv).trans (Nat.le_add_right _ _)) hwH (hNine w hw) hw6)
    omega
  have hxT : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
  have hyT : y ∈ J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have hPair : ({x,y} : Finset (Fin 67)) ⊆ J ∩ H :=
    insert_subset hxT (singleton_subset_iff.mpr hyT)
  have hBoth := sum_le_sum_of_subset_of_nonneg (f := fun w => 6 - spokes G H w)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hxy),sum_singleton] at hBoth
  have hX := hCost x hxT hx.2.1 hzx
  have hY := hCost y hyT hy.2.1 hzy
  omega

open Classical in
theorem rank_eleven_all_old_nine_six_matched_cut_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) : False := by
  let A := bareRow G u
  let L := A \ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have h9 := rank_eleven_all_old_at_least_two_grade_nine_cut_vertices
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change 2 ≤ (D.filter (fun x => bareDegree G x = 9)).card at h9
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (D.filter (fun x => bareDegree G x = 9)).card by omega)
  obtain ⟨hdD,hd9⟩ := mem_filter.mp hd
  have hdu : d ≠ u := (mem_erase.mp (mem_sdiff.mp hdD).1).1
  have hdS : bareContacts G (A ∩ H) d = 2 :=
    (rank_eleven_all_old_nine_six_matched_coholder_cut
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix).2.2.1 d hdD
  have hPos := rank_eleven_all_old_grade_nine_cut_vertex_contacts_holder
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hdD hd9
  change 0 < (R.filter (Bare G d)).card at hPos
  obtain ⟨x,hx⟩ := card_pos.mp hPos
  obtain ⟨hxR,hdx⟩ := mem_filter.mp hx
  obtain ⟨a,ha,hxa⟩ := (mem_filter.mp hxR).2
  have haA := (mem_sdiff.mp ha).1
  have hxF : x ∈ fiber G A R a := by
    refine mem_filter.mpr ⟨hxR,?_⟩
    ext w
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hw,hxw⟩
      by_contra hne
      exact hxa.2.2 w hw hne hxw
    · intro he
      subst w
      exact ⟨haA,hxa.2.1⟩
  have hComp := rank_eleven_all_old_exact_six_holder_fiber_composition
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix a ha
  have hSizes : (fiber G A (univ \ A) a).card = 3 ∧ (fiber G A R a).card = 2 := by
    rcases hComp with h | h
    · have hp : 0 < (fiber G A R a).card := card_pos.mpr ⟨x,hxF⟩
      have hzero : (fiber G A R a).card = 0 := h.2
      omega
    · exact h
  have hErase : 0 < ((fiber G A R a).erase x).card := by
    have he := card_erase_of_mem hxF
    have ht := hSizes.2
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hErase
  obtain ⟨hyx,hyF⟩ := mem_erase.mp hy
  have hHi (v : Fin 67) (hv : v ∈ R) : v ∈ H \ A :=
    (mem_erase.mp (mem_filter.mp hv).1).2
  obtain ⟨hxH,_⟩ := mem_sdiff.mp (hHi x hxR)
  obtain ⟨hyH,hyA⟩ := mem_sdiff.mp (hHi y (mem_filter.mp hyF).1)
  have hya := fiber_private hyF hyA
  have hNotSub : ¬ fiber G A (univ \ A) a ⊆ fiber G A R a := by
    intro h
    have hLe := card_le_card h
    rw [hSizes.1,hSizes.2] at hLe
    omega
  obtain ⟨z,hzF,hzOut⟩ := Finset.not_subset.mp hNotSub
  have hza := fiber_private hzF (mem_sdiff.mp (mem_filter.mp hzF).1).2
  have hzu : z ≠ u := by
    intro h
    have hFilter : A.filter (G.Adj u) = A :=
      filter_eq_self.mpr fun w hw => (mem_filter.mp hw).2.1
    have hc : A.filter (G.Adj z) = {a} := (mem_filter.mp hzF).2
    rw [h,hFilter] at hc
    have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
    rw [hc,card_singleton] at hA9
    omega
  have hzH : z ∉ H := by
    intro hz
    have hzR : z ∈ R := mem_filter.mpr
      ⟨mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hz,hza.1⟩⟩,⟨a,ha,hza⟩⟩
    exact hzOut (mem_filter.mpr ⟨hzR,(mem_filter.mp hzF).2⟩)
  exact rank_eleven_private_pair_no_third_contact
    c hH hAlpha hSp hGrade hu hu9 hu6 hdu hdS haA hxH hyH hzH hyx.symm hxa hya hza hdx

open Classical in
/-- Every (9,6) row has at least one high neighbour outside (9,5) and (9,6).
The conclusion keeps the degree and spoke caps explicit. -/
theorem rank_eleven_six_spoke_nine_six_has_exceptional_high_neighbour
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    ∃ x ∈ bareRow G u ∩ H, bareDegree G x ≤ 8 ∨ spokes G H x ≤ 4 := by
  by_contra hNone
  have hN (x : Fin 67) (hx : x ∈ bareRow G u ∩ H) :
      bareDegree G x = 9 ∧ (spokes G H x = 5 ∨ spokes G H x = 6) := by
    have hxH := (mem_inter.mp hx).2
    have hg := hGrade x hxH
    have hs := hSp x hxH
    have hn : ¬ (bareDegree G x ≤ 8 ∨ spokes G H x ≤ 4) := fun h => hNone ⟨x,hx,h⟩
    omega
  have hPure (x : Fin 67) (hx : x ∈ bareRow G u ∩ H) :
      PureAt G x ∧ bareDegree G x = 9 := by
    obtain ⟨hx9,hs⟩ := hN x hx
    refine ⟨?_,hx9⟩
    rcases hs with h5 | h6
    · exact rank_eleven_six_spoke_nine_five_pure
        c hH hAlpha hSp hGrade (mem_inter.mp hx).2 hx9 h5
    · exact rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp
        (fun v hv => (hGrade v hv).trans (Nat.le_add_right _ _)) (mem_inter.mp hx).2 hx9 h6
  apply rank_eleven_all_old_nine_six_matched_cut_impossible
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure
  intro x hx
  rcases (hN x hx).2 with h5 | h6
  · exact (rank_eleven_six_spoke_nine_six_not_pure_old_with_nine_five
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hx h5).elim
  · exact h6

open Classical in
theorem rank_eleven_original_nine_six_has_exceptional_high_neighbour
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 6) → (∀ v ∈ H, bareDegree G v ≤ 9) →
    ∀ u ∈ H, bareDegree G u = 9 → spokes G H u = 6 →
      ∃ v ∈ bareRow G u ∩ H, bareDegree G v ≤ 8 ∨ spokes G H v ≤ 4 := by
  intro H hSp hGrade u hu hu9 hu6
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hNo14,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  exact rank_eleven_six_spoke_nine_six_has_exceptional_high_neighbour ctx hH hAlpha hSp hGrade hu hu9 hu6

#print axioms local_ten_two_columns_force_grade_nine
#print axioms rank_eleven_private_pair_no_third_contact
#print axioms rank_eleven_all_old_nine_six_matched_cut_impossible
#print axioms rank_eleven_six_spoke_nine_six_has_exceptional_high_neighbour
#print axioms rank_eleven_original_nine_six_has_exceptional_high_neighbour
end Erdos151.Order67
