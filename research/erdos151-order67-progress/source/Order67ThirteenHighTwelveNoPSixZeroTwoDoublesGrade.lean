import Order67ThirteenHighTwelveNoPSixZeroDoubleCompanionCross

/-! Two doubles and two singles force a common companion pair and a global grade-nine cap. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_two_double_centers_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let S := X.filter fun x => bareContacts G U x = 1
    let D := X.filter fun x => bareContacts G U x = 0
    S.card = 2 → A.card = 2 →
    (∀ x ∈ H, bareDegree G x ≤ 9) ∧
      ∃ R ⊆ D, R.card = 2 ∧ ∀ J : Finset (Fin 67),
        G.IsIndepSet J → (J ∩ D).card = 2 → J ∩ D = R := by
  intro U X A S D hS2 hA2
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 6 from hCount]
  have hCap : ∀ x ∈ X, bareContacts G U x ≤ 2 :=
    (rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException).2.2.1
  have hXH : X ⊆ H := sdiff_subset
  have hAX : A ⊆ X := filter_subset _ _
  have hSX : S ⊆ X := filter_subset _ _
  have hDX : D ⊆ X := filter_subset _ _
  have hClass (x : Fin 67) (hx : x ∈ X) : x ∈ A ∨ x ∈ S ∨ x ∈ D := by
    have h := hCap x hx
    have hh : bareContacts G U x = 0 ∨ bareContacts G U x = 1 ∨ bareContacts G U x = 2 := by omega
    rcases hh with h | h | h
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hx,h⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
    · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
  have hAD : Disjoint A S := Finset.disjoint_left.mpr fun x hx hy => by
    have h2 := (mem_filter.mp hx).2
    have h1 := (mem_filter.mp hy).2
    omega
  have hDpart : D = X \ (A ∪ S) := by
    ext x
    simp only [D,A,S,mem_filter,mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1,fun h' => by rcases h' with h' | h' <;> omega⟩,
      fun h => ⟨h.1,by
        have h1 : bareContacts G U x ≠ 1 := fun he => h.2 (Or.inr ⟨h.1,he⟩)
        have h2 : bareContacts G U x ≠ 2 := fun he => h.2 (Or.inl ⟨h.1,he⟩)
        have := hCap x h.1
        omega⟩⟩
  have hD3 : D.card = 3 := by
    rw [hDpart,card_sdiff_of_subset (union_subset hAX hSX),card_union_of_disjoint hAD,hX7,hA2,hS2]
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hDouble (x : Fin 67) (hx : x ∈ A) :
      bareDegree G x = 9 ∧ spokes G H x = 7 ∧ H.filter (Bare G x) = U.filter (Bare G x) := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp (hAX hx)
    exact rank_twelve_no_p_six_zero_double_leaf_center ctx hH hAlpha hP hCount hNoException hxH
      (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)) (mem_filter.mp hx).2
  have hNoA (x : Fin 67) (hx : x ∈ X) (y : Fin 67) (hy : y ∈ A) : ¬ Bare G x y := by
    intro h
    have hh : x ∈ H.filter (Bare G y) := mem_filter.mpr ⟨hXH hx,hSymm h⟩
    rw [(hDouble y hy).2.2] at hh
    exact (mem_sdiff.mp hx).2 (mem_filter.mp hh).1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
  have hpH := hXH (hAX hp)
  have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp (hAX hp)).2 (mem_filter.mpr ⟨hpH,h⟩)
  have hp2 := (mem_filter.mp hp).2
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U p by omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨J,hJ,hpJ,_,_,hR2,hSel,_,_,hJgrade,hQuota⟩ :=
    rank_twelve_no_p_six_zero_double_leaf_terminal ctx hH hAlpha hP hCount hNoException huH hu8 hpH hp8 (hSymm hpu) hp2
  let R := J ∩ D
  have hRD : R ⊆ D := inter_subset_right
  change R.card = 2 at hR2
  change J ∩ X = insert p R at hSel
  have hDC : (D \ R).card = 1 := by rw [card_sdiff_of_subset hRD,hD3,hR2]
  obtain ⟨z,hz⟩ := card_eq_one.mp hDC
  have hzDR : z ∈ D \ R := hz.symm ▸ mem_singleton_self z
  obtain ⟨hzD,hzR⟩ := mem_sdiff.mp hzDR
  have hzJ : z ∉ J := fun h => hzR (mem_inter.mpr ⟨h,hzD⟩)
  have hzCross := rank_twelve_no_p_six_zero_double_companion_cross ctx hH hAlpha hP hCount hNoException hpH hp8
    hp2 hR2 hSel hQuota z hzD hzJ
  change (J ∩ H).filter (Bare G z) = R at hzCross
  have hzRbare (r : Fin 67) (hr : r ∈ R) : Bare G z r :=
    (mem_filter.mp (hzCross.symm ▸ hr)).2
  have hRgrade (r : Fin 67) (hr : r ∈ R) :
      bareDegree G r = 9 ∧ spokes G H r = 7 := by
    exact hJgrade r (mem_inter.mpr ⟨(mem_inter.mp hr).1,hDX (hRD hr)⟩)
  have hRdeg (r : Fin 67) (hr : r ∈ R) : (H.filter (Bare G r)).card = 2 := by
    obtain ⟨h9,h7⟩ := hRgrade r hr
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) r
    change bareContacts G H r = 2
    omega
  have hSpos (s : Fin 67) (hs : s ∈ S) : 1 ≤ bareContacts G R s := by
    obtain ⟨hsX,hs1⟩ := mem_filter.mp hs
    have hsJ : s ∉ J := by
      intro h
      have hh : s ∈ J ∩ X := mem_inter.mpr ⟨h,hsX⟩
      rw [hSel] at hh
      rcases mem_insert.mp hh with he | he
      · subst s
        omega
      · have h0 := (mem_filter.mp (hRD he)).2
        omega
    by_contra hn
    have hEmpty : R.filter (Bare G s) = ∅ := card_eq_zero.mp (by change ¬1 ≤ (R.filter (Bare G s)).card at hn; omega)
    have hSub : (J ∩ H).filter (Bare G s) ⊆ U.filter (Bare G s) := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hsx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      refine mem_filter.mpr ⟨?_,hsx⟩
      by_contra hxU
      have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hSel] at hh
      rcases mem_insert.mp hh with rfl | hxR
      · exact hNoA s hsX _ hp hsx
      · have hm : x ∈ R.filter (Bare G s) := mem_filter.mpr ⟨hxR,hsx⟩
        simp [hEmpty] at hm
    have hh := (hQuota s hsX hsJ).trans (card_le_card hSub)
    change 2 ≤ bareContacts G U s at hh
    omega
  have hRcap (r : Fin 67) (hr : r ∈ R) : bareContacts G S r ≤ 1 := by
    have hzS : z ∉ S := fun h => by
      have h1 := (mem_filter.mp h).2
      have h0 := (mem_filter.mp hzD).2
      omega
    have hSub : insert z (S.filter (Bare G r)) ⊆ H.filter (Bare G r) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hXH (hDX hzD),hSymm (hzRbare r hr)⟩
      · exact mem_filter.mpr ⟨hXH (hSX (mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => hzS (mem_filter.mp h).1),hRdeg r hr] at hh
    change bareContacts G S r + 1 ≤ 2 at hh
    omega
  have hSum := sum_le_sum hRcap
  rw [sum_const,smul_eq_mul,mul_one,hR2,sum_bareContacts_comm R S] at hSum
  have hSone (s : Fin 67) (hs : s ∈ S) : bareContacts G R s = 1 := by
    have hLo := hSpos s hs
    have hOther := sum_le_sum (s := S.erase s) fun x hx => hSpos x (mem_of_mem_erase hx)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hs,hS2] at hOther
    have hh := sum_erase_add S (fun x => bareContacts G R x) hs
    omega
  have hzNoS (s : Fin 67) (hs : s ∈ S) : ¬ Bare G z s := by
    intro h
    obtain ⟨r,hr⟩ := card_pos.mp (hSpos s hs)
    obtain ⟨hrR,hsr⟩ := mem_filter.mp hr
    exact h.2 ⟨r,(hzRbare r hrR).1.symm,hsr.1.symm⟩
  have hDsplit (x : Fin 67) (hx : x ∈ D) : x ∈ R ∨ x = z := by
    by_cases hr : x ∈ R
    · exact Or.inl hr
    · exact Or.inr (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hx,hr⟩))
  have hzGrade : bareDegree G z ≤ 9 := by
    have hz0 := (mem_filter.mp hzD).2
    have hU0 : U.filter (Bare G z) = ∅ := card_eq_zero.mp hz0
    have hSub : H.filter (Bare G z) ⊆ R := by
      intro x hx
      obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
      have hxU : x ∉ U := fun h => by
        have hh : x ∈ U.filter (Bare G z) := mem_filter.mpr ⟨h,hzx⟩
        simp [hU0] at hh
      have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
      rcases hClass x hxX with hxA | hxS | hxD
      · exact (hNoA z (hDX hzD) x hxA hzx).elim
      · exact (hzNoS x hxS hzx).elim
      · exact (hDsplit x hxD).resolve_right hzx.1.ne.symm
    have hh := card_le_card hSub
    change bareContacts G H z ≤ R.card at hh
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    have hSp := ctx.spokesCap z (hXH (hDX hzD))
    have h8 : spokes G H z ≠ 8 := fun h =>
      (mem_sdiff.mp (hDX hzD)).2 (mem_filter.mpr ⟨hXH (hDX hzD),h⟩)
    omega
  have hSgrade (s : Fin 67) (hs : s ∈ S) : bareDegree G s ≤ 9 := by
    obtain ⟨hsX,hs1⟩ := mem_filter.mp hs
    obtain ⟨hsH,hsU⟩ := mem_sdiff.mp hsX
    have hSub : H.filter (Bare G s) ⊆
        U.filter (Bare G s) ∪ (R.filter (Bare G s) ∪ S.erase s) := by
      intro x hx
      obtain ⟨hxH,hsx⟩ := mem_filter.mp hx
      by_cases hxU : x ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hxU,hsx⟩)
      have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
      rcases hClass x hxX with hxA | hxS | hxD
      · exact (hNoA s hsX x hxA hsx).elim
      · exact mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨hsx.1.ne.symm,hxS⟩))
      · rcases hDsplit x hxD with hxR | rfl
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxR,hsx⟩))
        · exact (hzNoS s hs (hSymm hsx)).elim
    have hCard := (card_le_card hSub).trans (card_union_le _ _)
    have hB := card_union_le (R.filter (Bare G s)) (S.erase s)
    rw [card_erase_of_mem hs,hS2] at hB
    change bareContacts G H s ≤ bareContacts G U s + _ at hCard
    change _ ≤ bareContacts G R s + (2 - 1) at hB
    have hOne := hSone s hs
    have hSp := ctx.spokesCap s hsH
    have h8 : spokes G H s ≠ 8 := fun h => hsU (mem_filter.mpr ⟨hsH,h⟩)
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) s
    have h10 := rank_twelve_no_p_six_high_grade_le_ten ctx hH hAlpha hP hCount hsH
    by_contra! hn
    have hs7 : spokes G H s = 7 := by omega
    exact rank_twelve_no_p_six_no_ten_seven ctx hH hAlpha hP hCount hsH hs7 (by omega)
  refine ⟨?_,R,hRD,hR2,?_⟩
  · intro x hxH
    by_cases hxU : x ∈ U
    · exact rank_twelve_no_p_mark_grade_le_nine ctx hH hAlpha hP hxH (mem_filter.mp hxU).2
    rcases hClass x (mem_sdiff.mpr ⟨hxH,hxU⟩) with hxA | hxS | hxD
    · exact (hDouble x hxA).1.le
    · exact hSgrade x hxS
    · rcases hDsplit x hxD with hxR | rfl
      · exact (hRgrade x hxR).1.le
      · exact hzGrade
  · intro K hK hK2
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    obtain ⟨hxK,hxD⟩ := mem_inter.mp hx
    rcases hDsplit x hxD with hxR | hxz
    · exact hxR
    · subst x
      have hSub : K ∩ D ⊆ {z} := by
        intro y hy
        rcases hDsplit y (mem_inter.mp hy).2 with hyR | hyz
        · have hzy := (hzRbare y hyR).1
          exact (hK hxK (mem_inter.mp hy).1 hzy.ne hzy).elim
        · exact mem_singleton.mpr hyz
      have hh := card_le_card hSub
      rw [hK2,card_singleton] at hh
      omega

#print axioms rank_twelve_no_p_six_zero_two_double_centers_grade_cap
end Erdos151.Order67
