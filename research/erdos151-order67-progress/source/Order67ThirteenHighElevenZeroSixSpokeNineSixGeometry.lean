import Order67ThirteenHighElevenZeroSixSpokeNineSixSuccessor
import Order67AtMostFiveHighCommon

/-! Private pair geometry in a grade-nine six-spoke bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem ordinary_private_pair_enlargement
    {G : SimpleGraph (Fin 67)} {A : Finset (Fin 67)} {a x y : Fin 67}
    (hA : G.IsIndepSet A) (ha : a ∈ A)
    (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
    (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    let J := insert x (insert y (A.erase a))
    G.IsIndepSet J ∧ OrdinaryEnlargementStep G A J := by
  let J := insert x (insert y (A.erase a))
  obtain ⟨hJ,hJsize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hxy hn
  have hLost : A \ J ⊆ {a} := by
    intro z hz
    obtain ⟨hzA,hzJ⟩ := mem_sdiff.mp hz
    by_contra hne
    exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hne (mem_singleton.mpr h),hzA⟩)))
  have hj : OrdinaryEnlargementStep G A J := by
    refine ⟨hJsize,by simpa using card_le_card hLost,?_⟩
    intro z hz w hw
    obtain rfl := mem_singleton.mp (hLost hz)
    have hwJ := (mem_sdiff.mp hw).1
    have hwA := (mem_sdiff.mp hw).2
    simp only [J,mem_insert] at hwJ
    rcases hwJ with rfl | rfl | h
    · exact hx.2.1
    · exact hy.2.1
    · exact (hwA (mem_of_mem_erase h)).elim
  exact ⟨hJ,hj⟩

open Classical in
theorem rank_eleven_six_spoke_nine_six_fiber_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    let A := bareRow G u
    (∀ x ∉ A, ∃ a ∈ A, G.Adj x a) ∧
      (∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
        x ≠ y → ¬ G.Adj x y → a ∉ H ∧ x ∈ H ∧ y ∈ H) := by
  intro A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hAHi : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  constructor
  · intro x hx
    by_contra! hn
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hn
    have hSA : A ⊆ J := subset_insert _ _
    have hLoss : A \ J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact (mem_sdiff.mp hy).2 (hSA (mem_sdiff.mp hy).1)
    have hj : OrdinaryEnlargementStep G A J := by
      refine ⟨card_insert_of_notMem hx,by rw [hLoss,card_empty]; decide,?_⟩
      intro y hy
      rw [hLoss] at hy
      exact (notMem_empty _ hy).elim
    have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA,hyH⟩)
    have hJHi := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
    have hJ5 := (rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade hu hu9 hu6 hJ hj).2.1
    change (J ∩ H).card = 5 at hJ5
    omega
  · intro a ha x y hx hy hxy hn
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ,hj⟩ := ordinary_private_pair_enlargement hA ha hx hy hxy hn
    obtain ⟨_,hJ5,hKeep,_,_,_⟩ :=
      rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade hu hu9 hu6 hJ hj
    have haJ : a ∉ J := by
      simp only [J,mem_insert,mem_erase,ne_self_iff_false,false_and,or_false,not_or]
      exact ⟨fun h => hx.1 (h ▸ ha),fun h => hy.1 (h ▸ ha)⟩
    have haH : a ∉ H := fun h => haJ (hKeep (mem_inter.mpr ⟨ha,h⟩))
    refine ⟨haH,?_,?_⟩
    · by_contra h
      have hSub : J ∩ H ⊆ insert y (A ∩ H) := by
        intro z hz
        obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
        simp only [J,mem_insert] at hzJ
        rcases hzJ with rfl | rfl | hzA
        · exact (h hzH).elim
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hzA,hzH⟩)
      have h := (card_le_card hSub).trans (card_insert_le y (A ∩ H))
      change (J ∩ H).card = 5 at hJ5
      omega
    · by_contra h
      have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
        intro z hz
        obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
        simp only [J,mem_insert] at hzJ
        rcases hzJ with rfl | rfl | hzA
        · exact mem_insert_self _ _
        · exact (h hzH).elim
        · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hzA,hzH⟩)
      have h := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
      change (J ∩ H).card = 5 at hJ5
      omega

#print axioms rank_eleven_six_spoke_nine_six_fiber_geometry

open Classical in
theorem rank_eleven_six_spoke_nine_six_no_independent_private_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67} {T : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (hT3 : T.card = 3)
    (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G (bareRow G u) a x) (hT : G.IsIndepSet T) : False := by
  let A := bareRow G u
  let J := A.erase a ∪ T
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hDis : Disjoint (A.erase a) T := disjoint_left.mpr fun x hx hy =>
    (hPriv x hy).1 (mem_of_mem_erase hx)
  have hJ : G.IsIndepSet J := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
    · exact fun h => (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) h.symm
    · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    · exact hT hx hy hne
  have hJ11 : J.card = 11 := by
    change (A.erase a ∪ T).card = 11
    rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hA9,hT3]
  have hAS : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hAL : (A \ H).card = 6 := by
    have := card_sdiff_add_card_inter A H
    omega
  let L := (A \ H).erase a
  have hL : 5 ≤ L.card := by
    change 5 ≤ ((A \ H).erase a).card
    by_cases h : a ∈ A \ H
    · rw [card_erase_of_mem h,hAL]
    · rw [erase_eq_of_notMem h,hAL]; decide
  have hSub : L ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxa,hxL⟩ := mem_erase.mp hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hxa,hxA⟩),hxH⟩,
      (mem_filter.mp hxA).2⟩
  have hLow := hL.trans (card_le_card hSub)
  change 5 ≤ bareContacts G (J \ H) u at hLow
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hCap := rank_eleven_six_spoke_maximum_eleven_retention_cost c hH hAlpha hSp
    (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) (mem_sdiff.mpr ⟨hu,huJ⟩) hJ hJ11
  omega

#print axioms rank_eleven_six_spoke_nine_six_no_independent_private_triple
end Erdos151.Order67
