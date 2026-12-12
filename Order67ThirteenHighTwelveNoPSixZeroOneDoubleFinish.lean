import Order67ThirteenHighTwelveNoPSixZeroOneDoubleSingleGrade
import Order67ThirteenHighTwelveNoPSixZeroDoubleDiscarded
import Order67PEmptyEightFourStarIncidence

/-! One double and four single centers contradict the discarded spoke capacities. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_one_double_centers_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let S := X.filter fun x => bareContacts G U x = 1
    S.card = 4 → A.card ≠ 1 := by
  intro U X A S hS4 hA1
  let D := X.filter fun x => bareContacts G U x = 0
  let L (x : Fin 67) := U.filter (Bare G x)
  obtain ⟨hD2,hMate,hDrows⟩ := rank_twelve_no_p_six_zero_one_double_centers_skeleton ctx hH hAlpha hP hCount hNoException hS4 hA1
  have hDcard : D.card = 2 := hD2
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hSX : S ⊆ X := filter_subset _ _
  have hDX : D ⊆ X := filter_subset _ _
  have hAX : A ⊆ X := filter_subset _ _
  have hCap : ∀ x ∈ X, bareContacts G U x ≤ 2 :=
    (rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException).2.2.1
  have h8neg (x : Fin 67) (hx : x ∈ X) : spokes G H x ≠ 8 := fun h =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hXH hx,h⟩)
  obtain ⟨p,hpA⟩ := card_pos.mp (show 0 < A.card by omega)
  have hpH := hXH (hAX hpA)
  have hp8 := h8neg p (hAX hpA)
  have hp2 : (L p).card = 2 := (mem_filter.mp hpA).2
  have hOnlyA : A = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpA)
    (by rw [card_singleton]; exact hA1.le)).symm
  have hDouble := rank_twelve_no_p_six_zero_double_leaf_center ctx hH hAlpha hP hCount hNoException hpH hp8 hp2
  have hClass (x : Fin 67) (hx : x ∈ X) : x = p ∨ x ∈ S ∨ x ∈ D := by
    have h := hCap x hx
    have hc : bareContacts G U x = 0 ∨ bareContacts G U x = 1 ∨ bareContacts G U x = 2 := by omega
    rcases hc with he | he | he
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hx,he⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,he⟩))
    · have hxA : x ∈ A := mem_filter.mpr ⟨hx,he⟩
      rw [hOnlyA] at hxA
      exact Or.inl (mem_singleton.mp hxA)
  have hSingle (s : Fin 67) (hs : s ∈ S) :
      ∃ (x d r : Fin 67) (K : Finset (Fin 67)), x ∈ U ∧ d ∈ D ∧ r ∈ D ∧ d ≠ r ∧
        Bare G x s ∧ Bare G s d ∧ bareDegree G s = 9 ∧ spokes G H s = 7 ∧
        G.IsIndepSet K ∧ s ∈ K ∧ r ∈ K ∧ x ∉ K ∧
        bareRemainingExcess G H K x  = 0 ∧
        (∀ v ∈ U, ∀ t ∈ S, Bare G v t → Bare G t r → v ∈ K) ∧
        (∀ v ∈ U, ∀ t ∈ A, Bare G v t → v ∈ K) := by
    have hsX := hSX hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G U s from (mem_filter.mp hs).2.symm ▸ by decide)
    obtain ⟨hxU,hsx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have h1 : bareContacts G D s = 1 := hMate s hs
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < bareContacts G D s by omega)
    obtain ⟨hdD,hsd⟩ := mem_filter.mp hd
    have her : (D.erase d).card = 1 := by rw [card_erase_of_mem hdD,hDcard]
    obtain ⟨r,hr⟩ := card_eq_one.mp her
    have hre : r ∈ D.erase d := hr.symm ▸ mem_singleton_self r
    obtain ⟨hrd,hrD⟩ := mem_erase.mp hre
    have hD : D = {d,r} := by rw [← hr,insert_erase hdD]
    obtain ⟨hs9,hs7,K,hK,hsK,hrK,hxK,hRem,hKeep,hKeepA⟩ :=
      rank_twelve_no_p_six_zero_one_double_single_grade ctx hH hAlpha hP hCount hNoException
        hxH hx8 (hXH hsX) (h8neg s hsX) (hSymm hsx) hsd hrd.symm hS4 hA1 hs hD
    exact ⟨x,d,r,K,hxU,hdD,hrD,hrd.symm,hSymm hsx,hsd,hs9,hs7,hK,hsK,hrK,hxK,hRem,hKeep,hKeepA⟩
  have hGrade (x : Fin 67) (hxH : x ∈ H) : bareDegree G x ≤ 9 := by
    by_cases hxU : x ∈ U
    · exact rank_twelve_no_p_mark_grade_le_nine ctx hH hAlpha hP hxH (mem_filter.mp hxU).2
    rcases hClass x (mem_sdiff.mpr ⟨hxH,hxU⟩) with rfl | hxS | hxD
    · exact hDouble.1.le
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,h9,_⟩ := hSingle x hxS
      exact h9.le
    · exact (hDrows x hxD).1.le
  obtain ⟨u,huL⟩ := card_pos.mp (show 0 < (L p).card by omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp huL
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hup := hSymm hpu
  obtain ⟨J,hJ,hpJ,huJ,hLJ,hJD,hJX,hJret,hRemJ,hJgrade,_⟩ :=
    rank_twelve_no_p_six_zero_double_leaf_terminal ctx hH hAlpha hP hCount hNoException huH hu8 hpH hp8 hup hp2
  have hJDall : J ∩ D = D := eq_of_subset_of_card_le inter_subset_right (by
    change (J ∩ D).card = 2 at hJD
    omega)
  have hDJ : D ⊆ J := fun x hx => (mem_inter.mp (hJDall.symm ▸ hx)).1
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,d,r,K,hxU,hdD,hrD,hdr,hxs,hsd,hs9,hs7,hK,hsK,hrK,hxK,hRemK,hKeepK,hKeepA⟩ := hSingle s hs
  have hxH := hUH hxU
  have hsH := hXH (hSX hs)
  have hdH := hXH (hDX hdD)
  have huK : u ∈ K := hKeepA u huU p hpA hup
  have hxJ : x ∈ J := by
    by_contra hn
    have hh : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hn⟩
    change U \ J = L p at hLJ
    rw [hLJ] at hh
    have hx8 := (mem_filter.mp hxU).2
    have h := rank_twelve_no_p_mark_bare_mate_ordinary ctx hH hAlpha hP
      hxH hx8 hsH hxs p hpH (mem_filter.mp hh).2.1.symm
    have h1 := (mem_filter.mp hs).2
    rw [← h] at h1
    change bareContacts G U p = 2 at hp2
    omega
  have hsJ : s ∉ J := fun h => hJ hxJ h hxs.1.ne hxs.1
  have hsCross : 2 ≤ bareContacts G (J ∩ H) s := by
    have hSub : ({x,d} : Finset (Fin 67)) ⊆ (J ∩ H).filter (Bare G s) :=
      insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hSymm hxs⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_inter.mpr ⟨hDJ hdD,hdH⟩,hsd⟩))
    have hxne : x ≠ d := fun h => (mem_sdiff.mp (hDX hdD)).2 (h ▸ hxU)
    exact (card_pair hxne).symm.le.trans (card_le_card hSub)
  have hsp : s ≠ p := fun h => by
    have h1 := (mem_filter.mp hs).2
    rw [h] at h1
    change bareContacts G U p = 2 at hp2
    omega
  have hsu : s ≠ u := fun h => (mem_sdiff.mp (hSX hs)).2 (h ▸ huU)
  have hsPure := rank_twelve_no_p_six_mixed_nine_seven_pure ctx hAlpha
    hGrade hsH hs7 hs9
  have hsMiss : ¬ G.Adj s p := by
    intro h
    have hh : s ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hsH,hSymm (hsPure p h)⟩
    rw [hDouble.2.2] at hh
    exact (mem_sdiff.mp (hSX hs)).2 (mem_filter.mp hh).1
  obtain ⟨y,hy,hsy⟩ := rank_twelve_no_p_six_zero_pure_meets_discarded_spoke ctx hH hAlpha hP
    huH hu8 hpH hup hsH hsu hsp hsMiss hsPure hJ hRemJ (Or.inr ⟨hsJ,hsCross⟩)
  let C := (lows H).filter (Bare G u)
  let B := C \ J
  let F := J ∩ U
  let Q := F ∪ D
  have hyB : y ∈ B := hy
  have hyC := (mem_sdiff.mp hyB).1
  have hyH := (mem_sdiff.mp (mem_filter.mp hyC).1).2
  have huy := (mem_filter.mp hyC).2
  have hyK : y ∉ K := fun h => hK huK h huy.1.ne huy.1
  have hKcap := ThirteenHighThirteen.four_star_zero_remaining_excess_bounds_omitted_low hRemK hxH hxK hyH hyK
  have hB3 : B.card = 3 := by
    have hC : C.card = 8 := hu8
    have hPart := card_sdiff_add_card_inter C J
    have hi : C ∩ J = (J \ H).filter (Bare G u) := by
      ext z
      simp only [C,lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [hi,hC] at hPart
    change B.card + bareContacts G (J \ H) u = 8 at hPart
    omega
  have hF4 : F.card = 4 := by
    have hh := card_sdiff_add_card_inter U J
    change U \ J = L p at hLJ
    rw [hLJ,inter_comm U J,show U.card = 6 from hCount,hp2] at hh
    change 2 + F.card = 6 at hh
    omega
  have hDis : Disjoint F D := Finset.disjoint_left.mpr fun z hz hzD =>
    (mem_sdiff.mp (hDX hzD)).2 (mem_inter.mp hz).2
  have hQ6 : Q.card = 6 := by
    change (F ∪ D).card = 6
    rw [card_union_of_disjoint hDis,hF4,hDcard]
  have hQJ : Q ⊆ J := union_subset inter_subset_left hDJ
  have hNeed (z : Fin 67) (hzQ : z ∈ Q) : 1 ≤ bareContacts G B z := by
    have hzJ := hQJ hzQ
    have hzH : z ∈ H := by
      rcases mem_union.mp hzQ with hz | hz
      · exact hUH (mem_inter.mp hz).2
      · exact hXH (hDX hz)
    have hzp : z ≠ p := by
      intro h
      subst z
      rcases mem_union.mp hzQ with hz | hz
      · exact (mem_sdiff.mp (hAX hpA)).2 (mem_inter.mp hz).2
      · have h0 := (mem_filter.mp hz).2
        change bareContacts G U p = 2 at hp2
        omega
    have hzPure : ∀ w, G.Adj z w → Bare G z w := by
      rcases mem_union.mp hzQ with hz | hz
      · exact (rank_twelve_no_p_six_all_marks_pure_of_no_exception ctx hH hAlpha hP hNoException
          z hzH (mem_filter.mp (mem_inter.mp hz).2).2).2.2
      · obtain ⟨hz9,hz7,_⟩ := hDrows z hz
        exact rank_twelve_no_p_six_mixed_nine_seven_pure ctx hAlpha hGrade hzH hz7 hz9
    obtain ⟨w,hw,hzw⟩ := rank_twelve_no_p_six_zero_pure_meets_discarded_spoke ctx hH hAlpha hP
      huH hu8 hpH hup hzH (fun h => huJ (h ▸ hzJ)) hzp
      (hJ hzJ (mem_inter.mp hpJ).1 hzp) hzPure hJ hRemJ (Or.inl hzJ)
    exact card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hzw⟩⟩
  have hBcap (z : Fin 67) (hz : z ∈ B) : bareContacts G Q z ≤ 2 := by
    obtain ⟨hzC,hzJ⟩ := mem_sdiff.mp hz
    have hzH := (mem_sdiff.mp (mem_filter.mp hzC).1).2
    exact (card_le_card (filter_subset_filter _ hQJ)).trans
      (ThirteenHighThirteen.four_star_zero_remaining_excess_bounds_omitted_low hRemJ huH huJ hzH hzJ)
  have hFull : 2 ≤ bareContacts G Q y := by
    have hSum := sum_le_sum hNeed
    rw [sum_const,smul_eq_mul,mul_one,hQ6,sum_bareContacts_comm Q B] at hSum
    have hOthers := sum_le_sum (s := B.erase y) fun z hz => hBcap z (mem_of_mem_erase hz)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hyB,hB3] at hOthers
    have hPart := sum_erase_add B (fun z => bareContacts G Q z) hyB
    omega
  have hThree (z : Fin 67) (hzK : z ∈ K) (hyz : Bare G y z) (hzu : z ≠ u) (hzs : z ≠ s) : False := by
    have hSub : ({z,u,s} : Finset (Fin 67)) ⊆ K.filter (Bare G y) :=
      insert_subset (mem_filter.mpr ⟨hzK,hyz⟩)
        (insert_subset (mem_filter.mpr ⟨huK,hSymm huy⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hsK,hSymm hsy⟩)))
    have hh := (card_le_card hSub).trans hKcap
    rw [card_insert_of_notMem (by simp [hzu,hzs]),card_pair hsu.symm] at hh
    omega
  have hdrow := (hDrows d hdD).2.2
  have hd2 : (S.filter (Bare G d)).card = 2 := by
    rw [← hdrow]
    change bareContacts G H d = 2
    obtain ⟨h9,h7,_⟩ := hDrows d hdD
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) d
    rw [he] at hc
    omega
  have hsdMem : s ∈ S.filter (Bare G d) := mem_filter.mpr ⟨hs,hSymm hsd⟩
  have hds : ((S.filter (Bare G d)).erase s).card = 1 := by rw [card_erase_of_mem hsdMem,hd2]
  obtain ⟨t,ht⟩ := card_eq_one.mp hds
  have htE : t ∈ (S.filter (Bare G d)).erase s := ht.symm ▸ mem_singleton_self t
  have htS := (mem_filter.mp (mem_of_mem_erase htE)).1
  have hUone : ∀ z ∈ U, bareContacts G X z = 1 :=
    (rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException).2.1
  have hDexact : D = {d,r} := (eq_of_subset_of_card_le
    (insert_subset hdD (singleton_subset_iff.mpr hrD)) (by rw [hDcard,card_pair hdr])).symm
  have hCapY : Q.filter (Bare G y) ⊆ L t := by
    intro z hz
    obtain ⟨hzQ,hyz⟩ := mem_filter.mp hz
    rcases mem_union.mp hzQ with hzF | hzD
    swap
    · have hzU : z ∉ U := (mem_sdiff.mp (hDX hzD)).2
      have hzs : z ≠ s := fun he => by
        have h0 := (mem_filter.mp hzD).2
        have h1 := (mem_filter.mp hs).2
        rw [he,h1] at h0
        contradiction
      rw [hDexact] at hzD
      rcases mem_insert.mp hzD with rfl | hzr
      · exact (hsd.2 ⟨y,hsy.1.symm,hyz.1⟩).elim
      · have he := mem_singleton.mp hzr
        exact (hThree z (he.symm ▸ hrK) hyz (fun h => hzU (h ▸ huU)) hzs).elim
    obtain ⟨hzJ,hzU⟩ := mem_inter.mp hzF
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < bareContacts G X z by rw [hUone z hzU]; decide)
    obtain ⟨haX,hza⟩ := mem_filter.mp ha
    have haS : a ∈ S := by
      rcases hClass a haX with hap | haS | haD
      · exact (hJ hzJ (mem_inter.mp hpJ).1 (fun h => hza.1.ne (h.trans hap.symm))
          (hap ▸ hza.1)).elim
      · exact haS
      · have h0 := (mem_filter.mp haD).2
        have hh : 0 < bareContacts G U a := card_pos.mpr ⟨z,mem_filter.mpr ⟨hzU,hSymm hza⟩⟩
        omega
    have has : a ≠ s := fun he => (he ▸ hza).2 ⟨y,hyz.1,hsy.1.symm⟩
    have haNoR : ¬ Bare G a r := fun har =>
      hThree z (hKeepK z hzU a haS hza har) hyz (fun h => huJ (h ▸ hzJ))
        (fun h => (mem_sdiff.mp (hSX hs)).2 (h ▸ hzU))
    have h1 : bareContacts G D a = 1 := hMate a haS
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < bareContacts G D a by omega)
    obtain ⟨hbD,hab⟩ := mem_filter.mp hb
    rw [hDexact] at hbD
    have hbd : b = d := (mem_insert.mp hbD).resolve_right (fun hr => haNoR (mem_singleton.mp hr ▸ hab))
    have haE : a ∈ (S.filter (Bare G d)).erase s := mem_erase.mpr
      ⟨has,mem_filter.mpr ⟨haS,hSymm (hbd ▸ hab)⟩⟩
    rw [ht] at haE
    exact mem_filter.mpr ⟨hzU,mem_singleton.mp haE ▸ hSymm hza⟩
  have hLast := hFull.trans (card_le_card hCapY)
  change 2 ≤ bareContacts G U t at hLast
  have hT1 := (mem_filter.mp htS).2
  omega

#print axioms rank_twelve_no_p_six_zero_one_double_centers_impossible
end Erdos151.Order67
