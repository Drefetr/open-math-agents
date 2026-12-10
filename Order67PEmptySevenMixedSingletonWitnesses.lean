import Order67PEmptySevenMixedTwoDoubles

/-! Distinct singleton contacts at the discarded spokes of a double leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_double_leaf_distinct_singletons
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let B := X.filter fun x => bareContacts G U x = 1
    let S := U.filter fun x => 0 < bareContacts G B x
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ u ∈ U, Bare G u p →
      ∀ x ∈ U, Bare G x q → ∀ y ∈ U, Bare G y q → x ≠ y →
      ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧
        (∃ a ∉ H, Bare G a u ∧ Bare G a x ∧ Bare G a s) ∧
        (∃ b ∉ H, Bare G b u ∧ Bare G b y ∧ Bare G b t) := by
  intro U X A B S p hp q hq hpq u huU hup x hxU hxq y hyU hyq hxy
  let D := U.filter fun x => 0 < bareContacts G A x
  have hUH : U ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hBH : B ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hXp : p ∈ X := (mem_filter.mp hp).1
  have hp2 : bareContacts G U p = 2 := (mem_filter.mp hp).2
  have hpu : p ∉ U := (mem_sdiff.mp hXp).2
  have hp8 : spokes G H p ≠ 8 := fun h => hpu (mem_filter.mpr ⟨hAH hp,h⟩)
  have hu8 := (mem_filter.mp huU).2
  have hRev {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hUnique (r a b : Fin 67) (hr : r ∈ U) (ha : a ∈ H) (hb : b ∈ H)
      (hra : Bare G r a) (hrb : Bare G r b) : b = a :=
    noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH hr) (mem_filter.mp hr).2 ha hra b hb hrb.1
  obtain ⟨_,hS3,hWeight⟩ := noP_seven_mixed_two_double_low_contact_bound hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hNoIso
  change S.card = 3 at hS3
  obtain ⟨J,hJ,hpJ,huJ,hRet,hO,_⟩ := noP_seven_mixed_double_terminal_omits_just_its_leaves
    hG hNo14 hH hLow hSpokes hAlpha hP hCount (hUH huU) hu8 (hAH hp) hp8 hup hp2
  have hSelected (r a : Fin 67) (hr : r ∈ U) (ha : a ∈ H) (hra : Bare G r a) (hne : p ≠ a) :
      r ∈ J := by
    by_contra hrJ
    have hh : r ∈ U \ J := mem_sdiff.mpr ⟨hr,hrJ⟩
    rw [hO] at hh
    exact hne (hUnique r a p hr ha (hAH hp) hra (hRev (mem_filter.mp hh).2))
  have hSJ : S ⊆ J := by
    intro s hs
    obtain ⟨hsU,hsPos⟩ := mem_filter.mp hs
    obtain ⟨a,ha⟩ := card_pos.mp hsPos
    obtain ⟨haB,hsa⟩ := mem_filter.mp ha
    have ha1 : bareContacts G U a = 1 := (mem_filter.mp haB).2
    exact hSelected s a hsU (hBH haB) hsa (by intro he; subst a; omega)
  let C := (lows H).filter (Bare G u)
  let R := C \ J
  have hR3 : R.card = 3 := by
    have hPart := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G u) := by
      ext a
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [he] at hPart
    change R.card + bareContacts G (J \ H) u = C.card at hPart
    have hC8 : C.card = 8 := hu8
    omega
  have hMeet (r : Fin 67) (hrU : r ∈ U) (hrJ : r ∈ J) :
      0 < bareContacts G R r := by
    have hrp : r ≠ p := fun he => hpu (he ▸ hrU)
    have hpMiss (a : Fin 67) (ha : a ∈ C) : ¬ G.Adj p a :=
      fun h => hup.2 ⟨a,(mem_filter.mp ha).2.1.symm,h.symm⟩
    obtain ⟨a,ha,hra⟩ : ∃ a ∈ C, G.Adj r a := by
      by_contra! hn
      have hClique := noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow
        hSpokes hAlpha hP (hUH huU) hu8
      exact hJ hrJ hpJ hrp (hClique r (mem_filter.mpr ⟨hUH hrU,
        fun he => huJ (he ▸ hrJ),hn⟩) p (mem_filter.mpr ⟨hAH hp,hup.1.ne.symm,hpMiss⟩) hrp)
    have haH := (mem_sdiff.mp (mem_filter.mp ha).1).2
    have hrBare := noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
      r (hUH hrU) (mem_filter.mp hrU).2 a haH hra
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun he => hJ hrJ he hra.ne hra⟩,hrBare⟩⟩
  have huD : u ∈ D := mem_filter.mpr ⟨huU,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hup⟩⟩⟩
  have hxD : x ∈ D := mem_filter.mpr ⟨hxU,card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hxq⟩⟩⟩
  have hyD : y ∈ D := mem_filter.mpr ⟨hyU,card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hyq⟩⟩⟩
  have hRL (a : Fin 67) (ha : a ∈ R) : a ∉ H ∧ Bare G a u := by
    obtain ⟨haL,hua⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    exact ⟨(mem_sdiff.mp haL).2,hRev hua⟩
  have hCap (a : Fin 67) (ha : a ∈ R) : bareContacts G S a ≤ 1 := by
    obtain ⟨haH,hau⟩ := hRL a ha
    have hw := hWeight a haH
    change bareContacts G D a + 2 * bareContacts G S a ≤ 4 at hw
    have hd : 0 < bareContacts G D a := card_pos.mpr ⟨u,mem_filter.mpr ⟨huD,hau⟩⟩
    omega
  have hReq (s : Fin 67) (hs : s ∈ S) : 1 ≤ bareContacts G R s :=
    hMeet s (mem_filter.mp hs).1 (hSJ hs)
  have hLower := sum_le_sum hReq
  rw [sum_const,smul_eq_mul,mul_one,hS3] at hLower
  have hUpper := sum_le_sum hCap
  rw [sum_const,smul_eq_mul,mul_one,hR3] at hUpper
  have hSame := sum_bareContacts_comm (G := G) R S
  have hEqR : (∑ a ∈ R, bareContacts G S a) = ∑ _a ∈ R, 1 := by
    rw [sum_const,smul_eq_mul,mul_one,hR3]
    omega
  have hEqS : (∑ _s ∈ S, 1) = ∑ s ∈ S, bareContacts G R s := by
    rw [sum_const,smul_eq_mul,mul_one,hS3]
    omega
  have hEveryR := (sum_eq_sum_iff_of_le hCap).mp hEqR
  have hEveryS := (sum_eq_sum_iff_of_le hReq).mp hEqS
  obtain ⟨a,ha⟩ := card_pos.mp (hMeet x hxU (hSelected x q hxU (hAH hq) hxq hpq))
  obtain ⟨b,hb⟩ := card_pos.mp (hMeet y hyU (hSelected y q hyU (hAH hq) hyq hpq))
  obtain ⟨haR,hxa⟩ := mem_filter.mp ha
  obtain ⟨hbR,hyb⟩ := mem_filter.mp hb
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < bareContacts G S a by rw [hEveryR a haR]; decide)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < bareContacts G S b by rw [hEveryR b hbR]; decide)
  obtain ⟨hsS,has⟩ := mem_filter.mp hs
  obtain ⟨htS,hbt⟩ := mem_filter.mp ht
  obtain ⟨haH,hau⟩ := hRL a haR
  obtain ⟨hbH,hbu⟩ := hRL b hbR
  have hab : a ≠ b := by
    intro he
    subst b
    have hux : u ≠ x := by
      intro he
      subst x
      exact hpq (hUnique u p q huU (hAH hp) (hAH hq) hup hxq).symm
    have huy : u ≠ y := by
      intro he
      subst y
      exact hpq (hUnique u p q huU (hAH hp) (hAH hq) hup hyq).symm
    have hSub : ({u,x,y} : Finset (Fin 67)) ⊆ D.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨huD,hau⟩) (insert_subset (mem_filter.mpr ⟨hxD,hRev hxa⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyD,hRev hyb⟩)))
    have hh := card_le_card hSub
    have h3 : ({u,x,y} : Finset (Fin 67)).card = 3 := by simp [hux,huy,hxy]
    rw [h3] at hh
    change 3 ≤ bareContacts G D a at hh
    have hw := hWeight a haH
    change bareContacts G D a + 2 * bareContacts G S a ≤ 4 at hw
    have := hEveryR a haR
    omega
  have hst : s ≠ t := by
    intro he
    subst t
    have hSub : ({a,b} : Finset (Fin 67)) ⊆ R.filter (Bare G s) :=
      insert_subset (mem_filter.mpr ⟨haR,hRev has⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbR,hRev hbt⟩))
    have hh := card_le_card hSub
    rw [card_pair hab] at hh
    change 2 ≤ bareContacts G R s at hh
    have := hEveryS s hsS
    omega
  exact ⟨s,hsS,t,htS,hst,⟨a,haH,hau,hRev hxa,has⟩,⟨b,hbH,hbu,hRev hyb,hbt⟩⟩

#print axioms noP_seven_mixed_double_leaf_distinct_singletons

end Erdos151.Order67.ThirteenHighThirteen
