import Order67PEmptySixThreeDoublesAllocation
import Order67ThirteenHighTwelveNoPSixZeroDoubleCenters
import Order67ThirteenHighTwelveNoPSixZeroDoubleDiscarded
import Order67PEmptyEightFourStarIncidence

/-! Distinct double centers choose different inactive companion pairs under the grade-nine cap. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_double_terminals_different_companions
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let D := X.filter fun x => bareContacts G U x = 0
    let L (x : Fin 67) := U.filter (Bare G x)
    ∀ (p q u : Fin 67) (J K : Finset (Fin 67)) (_hp : p ∈ A) (_hq : q ∈ A)
      (_hpq : p ≠ q) (_hu : u ∈ L p)
      (_hJ : G.IsIndepSet J) (_hpJ : p ∈ J ∩ X) (_huJ : u ∉ J)
      (_hLJ : U \ J = L p) (_hRJ : (J ∩ D).card = 2) (_hJX : J ∩ X = insert p (J ∩ D))
      (_hRet : bareContacts G (J \ H) u = 5) (_hRemJ : bareRemainingExcess G H J u = 0)
      (_hJGrade : ∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7)
      (_hJQuota : ∀ x ∈ X, x ∉ J → 2 ≤ bareContacts G (J ∩ H) x)
      (_qroot : Fin 67) (_hqroot : _qroot ∈ L q)
      (_hK : G.IsIndepSet K) (_hqK : q ∈ K ∩ X) (_hqrootK : _qroot ∉ K)
      (_hLK : U \ K = L q) (_hRemK : bareRemainingExcess G H K _qroot = 0),
      J ∩ D ≠ K ∩ D := by
  intro U X A D L
  have hU6 : U.card = 6 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hAX : A ⊆ X := filter_subset _ _
  have hAH : A ⊆ H := hAX.trans sdiff_subset
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hDouble (p : Fin 67) (hp : p ∈ A) :
      bareDegree G p = 9 ∧ spokes G H p = 7 ∧ H.filter (Bare G p) = L p := by
    have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp (hAX hp)).2 (mem_filter.mpr ⟨hAH hp,h⟩)
    exact rank_twelve_no_p_six_zero_double_leaf_center ctx hH hAlpha hP hCount hNoException (hAH hp) hp8 (mem_filter.mp hp).2
  have hDPure (p : Fin 67) (hp : p ∈ A) : ∀ x, G.Adj p x → Bare G p x :=
    rank_twelve_no_p_six_mixed_nine_seven_pure ctx hAlpha hGrade
      (hAH hp) (hDouble p hp).2.1 (hDouble p hp).1
  have hLeaf (p q : Fin 67) (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) (x : Fin 67)
      (hx : x ∈ L p) : x ∉ L q := by
    intro hy
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    exact hpq.symm (rank_twelve_no_p_mark_bare_mate_ordinary ctx hH hAlpha hP hxH hx8 (hAH hp) (hSymm hpx) q (hAH hq) (mem_filter.mp hy).2.1.symm)
  intro p q u J K hp hq hpq hu hJ hpJ huJ hLJ hRJ hJX hRet hRemJ hJGrade hJQuota qroot hqroot hK hqK hqrootK hLK hRemK hEq
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hup := hSymm hpu
  have hqrootH := hUH (mem_filter.mp hqroot).1
  have hpH := hAH hp
  have hqH := hAH hq
  have hqU : q ∉ U := (mem_sdiff.mp (hAX hq)).2
  have hqu : q ≠ u := fun h => hqU (h ▸ huU)
  have hqJ : q ∉ J := by
    intro h
    have hh : q ∈ J ∩ X := mem_inter.mpr ⟨h,hAX hq⟩
    rw [hJX] at hh
    rcases mem_insert.mp hh with he | hD
    · exact hpq.symm he
    · have h0 := (mem_filter.mp (mem_inter.mp hD).2).2
      have h2 := (mem_filter.mp hq).2
      omega
  have hqMiss : ¬ G.Adj q p := by
    intro h
    have hB := hDPure q hq p h
    have hh : p ∈ H.filter (Bare G q) := mem_filter.mpr ⟨hpH,hB⟩
    rw [(hDouble q hq).2.2] at hh
    exact (mem_sdiff.mp (hAX hp)).2 (mem_filter.mp hh).1
  obtain ⟨y,hy,hqy⟩ := rank_twelve_no_p_six_zero_pure_meets_discarded_spoke ctx hH hAlpha hP
    huH hu8 hpH hup hqH hqu hpq.symm hqMiss (hDPure q hq) hJ hRemJ
    (Or.inr ⟨hqJ,hJQuota q (hAX hq) hqJ⟩)
  let C := (lows H).filter (Bare G u)
  let B := C \ J
  let F := J ∩ U
  let S := J ∩ D
  have hyB : y ∈ B := hy
  have hyC := (mem_sdiff.mp hyB).1
  have hyH := (mem_sdiff.mp (mem_filter.mp hyC).1).2
  have huy := (mem_filter.mp hyC).2
  have hB3 : B.card = 3 := by
    have hC : C.card = 8 := hu8
    have hPart := card_sdiff_add_card_inter C J
    have hi : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [hi,hC] at hPart
    change B.card + bareContacts G (J \ H) u = 8 at hPart
    omega
  have hF4 : F.card = 4 := by
    have hh := card_sdiff_add_card_inter U J
    change U \ J = L p at hLJ
    rw [hLJ,inter_comm U J,hU6,show (L p).card = 2 from (mem_filter.mp hp).2] at hh
    change 2 + F.card = 6 at hh
    omega
  have hDis : Disjoint F S := Finset.disjoint_left.mpr fun x hx hs =>
    (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hs).2).1).2 (mem_inter.mp hx).2
  have hNeed (x : Fin 67) (hx : x ∈ F ∪ S) : 1 ≤ bareContacts G B x := by
    have hxJ : x ∈ J := by
      rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).1
    have hxH : x ∈ H := by
      rcases mem_union.mp hx with h | h
      · exact hUH (mem_inter.mp h).2
      · exact (mem_sdiff.mp (mem_filter.mp (mem_inter.mp h).2).1).1
    have hxp : x ≠ p := by
      intro he
      subst x
      rcases mem_union.mp hx with h | h
      · exact (mem_sdiff.mp (hAX hp)).2 (mem_inter.mp h).2
      · have he0 := (mem_filter.mp (mem_inter.mp h).2).2
        have he2 := (mem_filter.mp hp).2
        omega
    have hPure : ∀ z, G.Adj x z → Bare G x z := by
      rcases mem_union.mp hx with hxU | hxS
      · have hx8 := (mem_filter.mp (mem_inter.mp hxU).2).2
        exact (rank_twelve_no_p_six_all_marks_pure_of_no_exception ctx hH hAlpha hP hNoException x hxH hx8).2.2
      · have hxX : x ∈ X := (mem_filter.mp (mem_inter.mp hxS).2).1
        obtain ⟨hx9,hx7⟩ := hJGrade x (mem_inter.mpr ⟨hxJ,hxX⟩)
        exact rank_twelve_no_p_six_mixed_nine_seven_pure ctx hAlpha hGrade hxH hx7 hx9
    obtain ⟨z,hz,hxz⟩ := rank_twelve_no_p_six_zero_pure_meets_discarded_spoke ctx hH hAlpha hP
      huH hu8 hpH hup hxH (fun h => huJ (h ▸ hxJ)) hxp
      (hJ hxJ (mem_inter.mp hpJ).1 hxp) hPure hJ hRemJ (Or.inl hxJ)
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hxz⟩⟩
  have hBcap (z : Fin 67) (hz : z ∈ B) : bareContacts G (F ∪ S) z ≤ 2 := by
    obtain ⟨hzC,hzJ⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp (mem_filter.mp hzC).1).2
    have hSub : F ∪ S ⊆ J := union_subset inter_subset_left inter_subset_left
    exact (card_le_card (filter_subset_filter _ hSub)).trans
      (ThirteenHighThirteen.four_star_zero_remaining_excess_bounds_omitted_low hRemJ huH huJ hzH hzJ)
  have huK : u ∈ K := by
    by_contra hn
    have h : u ∈ U \ K := mem_sdiff.mpr ⟨huU,hn⟩
    rw [hLK] at h
    exact hLeaf p q hp hq hpq u hu h
  have hyK : y ∉ K := fun hyK => hK huK hyK huy.1.ne huy.1
  have hKcap := ThirteenHighThirteen.four_star_zero_remaining_excess_bounds_omitted_low hRemK hqrootH hqrootK hyH hyK
  have hThree (x : Fin 67) (hxK : x ∈ K) (hxy : Bare G y x) (hxu : x ≠ u) (hxq : x ≠ q) : False := by
    have huq : u ≠ q := hqu.symm
    have hSub : ({x,u,q} : Finset (Fin 67)) ⊆ K.filter (Bare G y) :=
      insert_subset (mem_filter.mpr ⟨hxK,hxy⟩)
        (insert_subset (mem_filter.mpr ⟨huK,hSymm huy⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp hqK).1,hSymm hqy⟩)))
    have hC := (card_le_card hSub).trans hKcap
    have h3 : ({x,u,q} : Finset (Fin 67)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxu,hxq]),card_pair huq]
    omega
  have hFree : bareContacts G F y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxF,hyx⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hxF
    by_cases hxL : x ∈ L q
    · exact (mem_filter.mp hxL).2.2 ⟨y,hqy.1.symm,hyx.1⟩
    have hxK : x ∈ K := by
      by_contra hn
      have hh : x ∈ U \ K := mem_sdiff.mpr ⟨hxU,hn⟩
      rw [hLK] at hh
      exact hxL hh
    exact hThree x hxK hyx (fun he => huJ (he ▸ hxJ)) (fun he => hqU (he ▸ hxU))
  have hComp := (ThirteenHighThirteen.six_three_double_discarded_allocation hB3 hF4 hDis hNeed hBcap hyB hFree).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by change 0 < (J ∩ D).card; omega)
  have hxD := (mem_inter.mp hx).2
  have hxX := (mem_filter.mp hxD).1
  change x ∈ J ∩ D at hx
  have hxK : x ∈ K := (mem_inter.mp (hEq ▸ hx)).1
  have hxu : x ≠ u := fun he => (mem_sdiff.mp hxX).2 (he.symm ▸ huU)
  have hxq : x ≠ q := by
    intro he
    subst x
    have h0 := (mem_filter.mp hxD).2
    have h2 := (mem_filter.mp hq).2
    omega
  exact hThree x hxK (hSymm (hComp x hx)) hxu hxq

#print axioms rank_twelve_no_p_six_zero_double_terminals_different_companions
end Erdos151.Order67
