import Order67ThirteenHighTwelveNoPSixZeroOneDoubleSingleGeometry

/-! All four single centers have grade nine and seven spokes. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_one_double_single_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    {u p d r : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) (hpd : Bare G p d) (hdr : d ≠ r) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let S := X.filter fun x => bareContacts G U x = 1
    let D := X.filter fun x => bareContacts G U x = 0
    S.card = 4 → A.card = 1 → p ∈ S → D = {d,r} →
    bareDegree G p = 9 ∧ spokes G H p = 7 ∧
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ p ∈ K ∧ r ∈ K ∧ u ∉ K ∧
      bareRemainingExcess G H K u = 0 ∧
      (∀ x ∈ U, ∀ s ∈ S, Bare G x s → Bare G s r → x ∈ K) ∧
      (∀ x ∈ U, ∀ t ∈ A, Bare G x t → x ∈ K) := by
  intro U X A S D hS4 hA1 hpS hD
  obtain ⟨_,hMate,hDrows⟩ := rank_twelve_no_p_six_zero_one_double_centers_skeleton ctx hH hAlpha hP hCount hNoException hS4 hA1
  obtain ⟨J,hJ,hLocal,hpJ,hrJ,huJ,hdJ,hn,ht,hRet,hSel,hKeep,hKeepA,hk,hBudget⟩ :=
    rank_twelve_no_p_six_zero_one_double_single_terminal ctx hH hAlpha hP hCount hNoException
      hu hu8 hp hp8 hup hpd hdr hS4 hA1 hpS hD
  have hpH := hp
  have hpJH : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
  rcases hk with h4 | h5
  · obtain ⟨_,hRem,hGd,_⟩ := rank_twelve_no_p_six_mixed_four_geometry ctx hH hAlpha hP hCount
      hu8 hJ hLocal huJ hpJH hup hn ht hRet h4 hBudget
    obtain ⟨h9,h78⟩ := hGd p hpJH
    exact ⟨h9,h78.resolve_right hp8,J,hJ,hpJ,hrJ,huJ,hRem,hKeep,hKeepA⟩
  have hdD : d ∈ D := hD.symm ▸ (by simp)
  have hrD : r ∈ D := hD.symm ▸ (by simp)
  have hrS : r ∉ S := fun h => by
    have h1 := (mem_filter.mp h).2
    have h0 := (mem_filter.mp hrD).2
    omega
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hT1 : (J ∩ S).card = 1 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff,h5,ht,hSel,card_insert_of_notMem (fun h => hrS (mem_inter.mp h).2)] at hPart
    omega
  have hSelS : J ∩ S = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨hpJ,hpS⟩)) (by rw [hT1,card_singleton])).symm
  rw [hSelS] at hSel
  obtain ⟨hd9,hd7,hdrow⟩ := hDrows d hdD
  have hdH := (mem_sdiff.mp (mem_filter.mp hdD).1).1
  have hrH := (mem_sdiff.mp (mem_filter.mp hrD).1).1
  have hd2 : (S.filter (Bare G d)).card = 2 := by
    rw [← hdrow]
    change bareContacts G H d = 2
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) d
    rw [he] at hc
    omega
  have hpds : p ∈ S.filter (Bare G d) := mem_filter.mpr ⟨hpS,hSymm hpd⟩
  have hqExists : 0 < ((S.filter (Bare G d)).erase p).card := by
    rw [card_erase_of_mem hpds,hd2]
    decide
  obtain ⟨q,hq⟩ := card_pos.mp hqExists
  have hqp : q ≠ p := ne_of_mem_erase hq
  obtain ⟨hqS,hdq⟩ := mem_filter.mp (mem_of_mem_erase hq)
  have hqX := (mem_filter.mp hqS).1
  have hqH := (mem_sdiff.mp hqX).1
  have hqJ : q ∉ J := fun h => hqp (mem_singleton.mp (hSelS ▸ mem_inter.mpr ⟨h,hqS⟩))
  have hqNoP : ¬ Bare G q p := fun h => h.2 ⟨d,hdq.1,hpd.1.symm⟩
  have hqNoR : ¬ Bare G q r := by
    intro hqr
    have hSub : ({d,r} : Finset (Fin 67)) ⊆ D.filter (Bare G q) :=
      insert_subset (mem_filter.mpr ⟨hdD,hSymm hdq⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hrD,hqr⟩))
    have hle := card_le_card hSub
    rw [card_pair hdr] at hle
    change 2 ≤ bareContacts G D q at hle
    have h1 : bareContacts G D q = 1 := hMate q hqS
    omega
  have hdx0 := (mem_filter.mp hdD).2
  have hdNoU : U.filter (Bare G d) = ∅ := card_eq_zero.mp hdx0
  have hdNoR : ¬ Bare G d r := fun h => hrS ((mem_filter.mp
    (hdrow ▸ (show r ∈ H.filter (Bare G d) from mem_filter.mpr ⟨hrH,h⟩))).1)
  have hdCross : bareContacts G (J ∩ H) d ≤ 1 := by
    have hSub : (J ∩ H).filter (Bare G d) ⊆ {p} := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hdx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      have hxU : x ∉ U := fun he => by
        have hh : x ∈ U.filter (Bare G d) := mem_filter.mpr ⟨he,hdx⟩
        simp [hdNoU] at hh
      have hxT : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hSel] at hxT
      rcases mem_insert.mp hxT with hxr | hxp
      · exact (hdNoR (hxr ▸ hdx)).elim
      · exact hxp
    exact (card_le_card hSub).trans (by rw [card_singleton])
  have hqCross : bareContacts G (J ∩ H) q ≤ 1 := by
    have hSub : (J ∩ H).filter (Bare G q) ⊆ U.filter (Bare G q) := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hqx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      refine mem_filter.mpr ⟨?_,hqx⟩
      by_contra hxU
      have hT : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hSel] at hT
      rcases mem_insert.mp hT with hxr | hxp
      · exact hqNoR (hxr ▸ hqx)
      · exact hqNoP (mem_singleton.mp hxp ▸ hqx)
    exact (card_le_card hSub).trans (by exact (mem_filter.mp hqS).2.le)
  let O := (H \ J).erase u
  let short (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  change δ + bareRemainingExcess G H J u + (∑ x ∈ O, short x) + 8 ≤ 2 * (J ∩ U).card at hBudget
  change (J ∩ U).card = 5 at h5
  have hdU := (mem_sdiff.mp (mem_filter.mp hdD).1).2
  have hqU := (mem_sdiff.mp hqX).2
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hdO : d ∈ O := mem_erase.mpr ⟨fun h => hdU (h ▸ huU),mem_sdiff.mpr ⟨hdH,hdJ⟩⟩
  have hqO : q ∈ O := mem_erase.mpr ⟨fun h => hqU (h ▸ huU),mem_sdiff.mpr ⟨hqH,hqJ⟩⟩
  have hdqne : d ≠ q := hdq.1.ne
  have hSub : ({d,q} : Finset (Fin 67)) ⊆ O := insert_subset hdO (singleton_subset_iff.mpr hqO)
  have hCountShort := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _) (f := short)
  rw [sum_insert (by simp [hdqne]),sum_singleton] at hCountShort
  have hdShort : 1 ≤ short d := by dsimp [short]; rw [if_neg hdU]; omega
  have hqShort : 1 ≤ short q := by dsimp [short]; rw [if_neg hqU]; omega
  have hDp := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hpJH
  change 7 - spokes G H p ≤ δ at hDp
  have hp7 : spokes G H p = 7 := by have := ctx.spokesCap p hpH; omega
  refine ⟨?_,hp7,J,hJ,hpJ,hrJ,huJ,by omega,hKeep,hKeepA⟩
  have h2 : 2 ≤ bareContacts G H p := by
    have hud : u ≠ d := fun h => hdU (h ▸ huU)
    have hSub : ({u,d} : Finset (Fin 67)) ⊆ H.filter (Bare G p) :=
      insert_subset (mem_filter.mpr ⟨hu,hSymm hup⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hdH,hpd⟩))
    have hh := card_le_card hSub
    rwa [card_pair hud] at hh
  have h10 := rank_twelve_no_p_six_high_grade_le_ten ctx hH hAlpha hP hCount hpH
  have hn10 : bareDegree G p ≠ 10 :=
    rank_twelve_no_p_six_no_ten_seven ctx hH hAlpha hP hCount hpH hp7
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  rw [he] at hc
  omega

#print axioms rank_twelve_no_p_six_zero_one_double_single_grade
end Erdos151.Order67
