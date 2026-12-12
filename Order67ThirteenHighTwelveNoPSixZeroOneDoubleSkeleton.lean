import Order67ThirteenHighTwelveNoPSixZeroDoubleCenters

/-! The four singles are partitioned into two pairs by the inactive companions. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_one_double_centers_skeleton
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
    S.card = 4 → A.card = 1 →
    D.card = 2 ∧ (∀ x ∈ S, bareContacts G D x = 1) ∧
      (∀ d ∈ D, bareDegree G d = 9 ∧ spokes G H d = 7 ∧
        H.filter (Bare G d) = S.filter (Bare G d)) := by
  intro U X A S D hS4 hA1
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
  have hD2 : D.card = 2 := by
    rw [hDpart,card_sdiff_of_subset (union_subset hAX hSX),card_union_of_disjoint hAD,hX7,hA1,hS4]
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
  have hRDall : R = D := eq_of_subset_of_card_le hRD (by omega)
  have hRgrade (r : Fin 67) (hr : r ∈ R) :
      bareDegree G r = 9 ∧ spokes G H r = 7 := by
    exact hJgrade r (mem_inter.mpr ⟨(mem_inter.mp hr).1,hDX (hRD hr)⟩)
  have hRdeg (r : Fin 67) (hr : r ∈ R) : (H.filter (Bare G r)).card = 2 := by
    obtain ⟨h9,h7⟩ := hRgrade r hr
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) r
    rw [he] at hc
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
  have hRcap (r : Fin 67) (hr : r ∈ R) : bareContacts G S r ≤ 2 :=
    (card_le_card (filter_subset_filter _ (hSX.trans hXH))).trans (hRdeg r hr).le
  have hUpper := sum_le_sum hRcap
  rw [sum_const,smul_eq_mul,hR2] at hUpper
  have hLower := sum_le_sum hSpos
  rw [sum_const,smul_eq_mul,mul_one,hS4,sum_bareContacts_comm S R] at hLower
  have hRsum : (∑ r ∈ R, bareContacts G S r) = 4 := by omega
  have hSsum : (∑ s ∈ S, bareContacts G R s) = 4 := by rw [sum_bareContacts_comm S R,hRsum]
  refine ⟨hD2,?_,?_⟩
  · intro x hx
    have hEach := (sum_eq_sum_iff_of_le hSpos).mp (show (∑ x ∈ S, 1) =
        (∑ x ∈ S, bareContacts G R x) by rw [sum_const,smul_eq_mul,mul_one,hS4,hSsum])
    rw [← hRDall]
    exact (hEach x hx).symm
  · intro r hr
    have hrR : r ∈ R := hRDall.symm ▸ hr
    have hEach := (sum_eq_sum_iff_of_le hRcap).mp (show (∑ r ∈ R, bareContacts G S r) =
        ∑ _r ∈ R, 2 by rw [hRsum,sum_const,smul_eq_mul,hR2])
    refine ⟨(hRgrade r hrR).1,(hRgrade r hrR).2,?_⟩
    exact (eq_of_subset_of_card_le (filter_subset_filter _ (hSX.trans hXH))
      (by rw [hRdeg r hrR]; exact (hEach r hrR).ge)).symm

#print axioms rank_twelve_no_p_six_zero_one_double_centers_skeleton
end Erdos151.Order67
