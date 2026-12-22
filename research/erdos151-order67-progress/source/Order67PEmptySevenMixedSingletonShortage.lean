import Order67PEmptySevenMixedSingletonExceptional

/-! The common omitted pair exceeds the marked shortage allowance. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_singleton_pair_shortage
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ s ∈ U, ∀ t ∈ U, s ≠ t →
    ∀ p ∈ X, ∀ q ∈ X, p ≠ q → Bare G s p → Bare G t q →
    bareContacts G U q = 1 →
    ∀ r ∈ X, (X.filter fun x => bareContacts G U x = 0) = {r} →
    ¬ Bare G p r → ¬ Bare G q r →
    G.IsIndepSet J → p ∈ J → U \ J = {s,t} →
    (J ∩ X).card + (J ∩ U).card = 7 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J s +
      (∑ y ∈ (H \ J).erase s,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 9 ≤
      2 * (J ∩ U).card → False := by
  intro U X s hs t ht hst p hp q hq hpq hsp htq hq1 r hr hInactive hpr hqr
    hJ hpJ hO hWidth hBudget
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hU7 : U.card = 7 := hCount
  have hsOut : s ∈ U \ J := hO ▸ (by simp : s ∈ ({s,t} : Finset (Fin 67)))
  have htOut : t ∈ U \ J := hO ▸ (by simp : t ∈ ({s,t} : Finset (Fin 67)))
  have hk : (J ∩ U).card = 5 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hO,card_pair hst,hU7] at hh
    omega
  have hX2 : (J ∩ X).card = 2 := by omega
  have hpX : p ∈ J ∩ X := mem_inter.mpr ⟨hpJ,hp⟩
  obtain ⟨z,hz⟩ := card_pos.mp (by rw [card_erase_of_mem hpX,hX2]; decide :
    0 < ((J ∩ X).erase p).card)
  obtain ⟨hzp,hz⟩ := mem_erase.mp hz
  obtain ⟨hzJ,hzX⟩ := mem_inter.mp hz
  have hJS : J ∩ X = {p,z} := by
    have he : ({p,z} : Finset (Fin 67)) ⊆ J ∩ X :=
      insert_subset hpX (singleton_subset_iff.mpr hz)
    exact (eq_of_subset_of_card_le he (by rw [hX2,card_pair hzp.symm])).symm
  have hComp : z = r ∨ z = q := by
    by_cases h0 : bareContacts G U z = 0
    · have h : z ∈ X.filter (fun x => bareContacts G U x = 0) := mem_filter.mpr ⟨hzX,h0⟩
      rw [hInactive] at h
      exact Or.inl (mem_singleton.mp h)
    · obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < bareContacts G U z)
      obtain ⟨haU,hza⟩ := mem_filter.mp ha
      have haOut : a ∈ U \ J := mem_sdiff.mpr ⟨haU,fun h => hJ hzJ h hza.1.ne hza.1⟩
      rw [hO] at haOut
      rcases mem_insert.mp haOut with he | he
      · subst a
        exact False.elim (hzp (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
          hSpokes hAlpha hP (hUH hs) (mem_filter.mp hs).2 (hXH hp) hsp z (hXH hzX) hza.1.symm))
      · have heq := mem_singleton.mp he
        subst a
        exact Or.inr (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
          hSpokes hAlpha hP (hUH ht) (mem_filter.mp ht).2 (hXH hq) htq z (hXH hzX) hza.1.symm)
  have hr0 : bareContacts G U r = 0 := by
    have hh : r ∈ X.filter (fun x => bareContacts G U x = 0) :=
      hInactive ▸ mem_singleton_self r
    exact (mem_filter.mp hh).2
  let W := (H \ J).erase s
  let d (a : Fin 67) := 2 - bareContacts G (J ∩ H) a - (if a ∈ U then 1 else 0)
  have hShort : (∑ a ∈ W, d a) ≤ 1 := by
    change _ + _ + (∑ a ∈ W, d a) + 9 ≤ 2 * (J ∩ U).card at hBudget
    omega
  have hOmitX (a : Fin 67) (ha : a ∈ X) (haJ : a ∉ J) : a ∈ W :=
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp ha).2 (h ▸ hs),mem_sdiff.mpr ⟨hXH ha,haJ⟩⟩
  have hFromX (a x : Fin 67) (hx : x ∈ (J ∩ H).filter (Bare G a)) (h : x ∉ U) :
      x ∈ ({p,z} : Finset (Fin 67)) := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
    have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,h⟩⟩
    rw [hJS] at hh
    exact hh
  rcases hComp with he | he
  · subst z
    have hqrNe : q ≠ r := by
      intro h
      subst r
      omega
    have hqJ : q ∉ J := by
      intro h
      have hh : q ∈ J ∩ X := mem_inter.mpr ⟨h,hq⟩
      rw [hJS] at hh
      exact (mem_insert.mp hh).elim (fun he => hpq he.symm)
        (fun he => hqrNe (mem_singleton.mp he))
    have hqW := hOmitX q hq hqJ
    have htW : t ∈ W := mem_erase.mpr
      ⟨hst.symm,mem_sdiff.mpr ⟨hUH ht,(mem_sdiff.mp htOut).2⟩⟩
    have hqLeaf : U.filter (Bare G q) = {t} := by
      have hh : ({t} : Finset (Fin 67)) ⊆ U.filter (Bare G q) :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,hRev htq⟩)
      exact (eq_of_subset_of_card_le hh (by change bareContacts G U q ≤ _; rw [hq1,card_singleton])).symm
    have hqSub : (J ∩ H).filter (Bare G q) ⊆ {p} := by
      intro x hx
      obtain ⟨hxJH,hqx⟩ := mem_filter.mp hx
      have hxU : x ∉ U := fun h => by
        have hh : x ∈ U.filter (Bare G q) := mem_filter.mpr ⟨h,hqx⟩
        rw [hqLeaf] at hh
        exact (mem_sdiff.mp htOut).2 ((mem_singleton.mp hh) ▸ (mem_inter.mp hxJH).1)
      rcases mem_insert.mp (hFromX q x hx hxU) with h | h
      · exact mem_singleton.mpr h
      · exact False.elim (hqr ((mem_singleton.mp h) ▸ hqx))
    have hqCap := card_le_card hqSub
    rw [card_singleton] at hqCap
    change bareContacts G (J ∩ H) q ≤ 1 at hqCap
    have htZero : bareContacts G (J ∩ H) t = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxJH,htx⟩ := mem_filter.mp hx
      have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        (hUH ht) (mem_filter.mp ht).2 (hXH hq) htq x (mem_inter.mp hxJH).2 htx.1
      exact hqJ (he ▸ (mem_inter.mp hxJH).1)
    have hqD : 1 ≤ d q := by simp only [d,if_neg (mem_sdiff.mp hq).2,Nat.sub_zero]; omega
    have htD : d t = 1 := by simp [d,ht,htZero]
    have hh := add_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) hqW htW
      (fun he => (mem_sdiff.mp hq).2 (he ▸ ht))
    omega
  · subst z
    have hrJ : r ∉ J := by
      intro h
      have hh : r ∈ J ∩ X := mem_inter.mpr ⟨h,hr⟩
      rw [hJS] at hh
      rcases mem_insert.mp hh with he | he
      · have hPos : 0 < bareContacts G U p := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,hRev hsp⟩⟩
        exact (ne_of_gt hPos) (he ▸ hr0)
      · exact (by have hne : r ≠ q := by intro he; subst r; omega
                  exact hne (mem_singleton.mp he))
    have hrZero : bareContacts G (J ∩ H) r = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hrx := (mem_filter.mp hx).2
      have hxU : x ∉ U := fun h => by
        have hh : 0 < bareContacts G U r := card_pos.mpr ⟨x,mem_filter.mpr ⟨h,hrx⟩⟩
        omega
      rcases mem_insert.mp (hFromX r x hx hxU) with he | he
      · exact hpr (hRev (he ▸ hrx))
      · exact hqr (hRev ((mem_singleton.mp he) ▸ hrx))
    have hPoint := single_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) (hOmitX r hr hrJ)
    have hD : d r = 2 := by simp [d,hrZero,(mem_sdiff.mp hr).2]
    omega

#print axioms noP_seven_mixed_singleton_pair_shortage

end Erdos151.Order67.ThirteenHighThirteen
