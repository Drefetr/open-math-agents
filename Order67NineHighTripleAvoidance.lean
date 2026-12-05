import Order67AtMostFiveHighCommon
import Order67TenAnchorResidueBudget
import Order67BarePacking
import Order67TenAnchorLinkCaps

/-! A reusable contact budget for the three-high deletion used in the
nine-high, independence-nine triple-avoidance argument.  This module is kept
separate from the projected finite atlas. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open AtMostFiveHigh

open Classical in
private theorem nine_floor_contradicts_centered_raw_cap
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {p : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hp : p ∉ I)
    (hCenter : 5 ≤ bareContacts G I p)
    (hRaw : (∑ x ∈ I, bareDegree G x) ≤ 53)
    (hFloor : 52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) : False := by
  have hCenterExcess : 3 ≤
      (∑ x ∈ univ \ I, (bareContacts G I x - 2)) := by
    have hpOut : p ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ p, hp⟩
    have h := single_le_sum (s := univ \ I)
      (f := fun x => bareContacts G I x - 2) (fun _ _ => Nat.zero_le _)
      hpOut
    have hpTerm : 3 ≤ bareContacts G I p - 2 := by omega
    exact hpTerm.trans h
  rw [bareDegree_sum_eq_effective_add_excess hI] at hRaw
  omega

open Classical in
private theorem omitted_high_meets_retained_eight
    {G : SimpleGraph (Fin 67)} {H C J : Finset (Fin 67)} {p z : Fin 67}
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hI : G.IsIndepSet J) (hJ8 : J.card = 8) (hzH : z ∈ H)
    (hp : p ∈ H) (hpz : p ≠ z) (hpJ : p ∉ J) (hzJ : z ∉ J)
    (hWidth : (J ∩ H).card ≤ 3) (hKeep : 5 ≤ (C ∩ J).card)
    (hC : ∀ a ∈ C, Bare G p a)
    (hGrades : (∀ x ∈ H, bareDegree G x ≤ 7) ∧
      (∀ x ∉ H, bareDegree G x ≤ 5)) :
    0 < ordinaryContacts G J z := by
  by_contra hZero
  have hMiss : ∀ x ∈ J, ¬ G.Adj z x := by
    intro x hx hAdj
    have hxContact : x ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hx, hAdj⟩
    have : 0 < ordinaryContacts G J z := card_pos.mpr ⟨x, hxContact⟩
    omega
  let I := insert z J
  have hI' : G.IsIndepSet I := indep_insert_of_misses hI hMiss
  have hI9 : I.card = 9 := by simp [I, hJ8, hzJ]
  have hpI : p ∉ I := by simp [I, hpJ, hpz]
  have hWidthI : (I ∩ H).card ≤ 4 := by
    have hSub : I ∩ H ⊆ insert z (J ∩ H) := by
      intro x hx
      have hxH : x ∈ H := (mem_inter.mp hx).2
      rcases mem_insert.mp (mem_inter.mp hx).1 with heq | hxJ
      · subst x
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxJ, hxH⟩)
    exact (card_le_card hSub).trans (by
      have := card_insert_le z (J ∩ H)
      omega)
  have hRaw : (∑ x ∈ I, bareDegree G x) ≤ 53 := by
    have hPoint (x : Fin 67) (hx : x ∈ I) :
        bareDegree G x ≤ if x ∈ H then 7 else 5 := by
      by_cases hxH : x ∈ H
      · simp [hxH, hGrades.1 x hxH]
      · simp [hxH, hGrades.2 x hxH]
    have hSum := sum_le_sum (s := I) hPoint
    have hIndicator :
        (∑ x ∈ I, (if x ∈ H then 7 else 5)) = 5 * I.card + 2 * (I ∩ H).card := by
      have hRepr (x : Fin 67) : (if x ∈ H then 7 else 5) =
          5 + 2 * (if x ∈ H then 1 else 0) := by
        by_cases hx : x ∈ H <;> simp [hx]
      have hFilter : (∑ x ∈ I, if x ∈ H then 1 else 0) = (I ∩ H).card := by
        rw [← sum_filter]
        simp [Finset.filter_mem_eq_inter, inter_comm]
      calc
        (∑ x ∈ I, (if x ∈ H then 7 else 5)) =
            ∑ x ∈ I, (5 + 2 * (if x ∈ H then 1 else 0)) := by
          apply sum_congr rfl
          intro x hx
          exact hRepr x
        _ = (∑ _x ∈ I, (5 : Nat)) +
              (∑ x ∈ I, 2 * (if x ∈ H then 1 else 0)) := by rw [sum_add_distrib]
        _ = 5 * I.card + 2 * (I ∩ H).card := by
          simp only [sum_const, smul_eq_mul, mul_one]
          rw [← Finset.mul_sum, hFilter]
          omega
    rw [hIndicator] at hSum
    omega
  have hCenter : 5 ≤ bareContacts G I p := by
    have hSub : C ∩ J ⊆ I.filter (Bare G p) := by
      intro a ha
      have haC := (mem_inter.mp ha).1
      have haJ := (mem_inter.mp ha).2
      exact mem_filter.mpr ⟨subset_insert _ _ haJ, hC a haC⟩
    have hCard := card_le_card hSub
    have hCard' : 5 ≤ (I.filter (Bare G p)).card := hKeep.trans hCard
    simpa [bareContacts] using hCard'
  exact nine_floor_contradicts_centered_raw_cap hI' hI9 hpI hCenter hRaw (hFloor I hI' hI9)

open Classical in
/-- A narrower eight-set needs no retained-center charge: adding a missed
high gives a nine-set whose raw cap is already below 52. -/
private theorem omitted_high_meets_narrow_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {z : Fin 67}
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hI : G.IsIndepSet J) (hJ8 : J.card = 8) (hzH : z ∈ H) (hzJ : z ∉ J)
    (hWidth : (J ∩ H).card ≤ 2)
    (hGrades : (∀ x ∈ H, bareDegree G x ≤ 7) ∧
      (∀ x ∉ H, bareDegree G x ≤ 5)) :
    0 < ordinaryContacts G J z := by
  by_contra hZero
  have hMiss : ∀ x ∈ J, ¬ G.Adj z x := by
    intro x hx hAdj
    have hxContact : x ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hx, hAdj⟩
    have : 0 < ordinaryContacts G J z := card_pos.mpr ⟨x, hxContact⟩
    omega
  let I := insert z J
  have hI' : G.IsIndepSet I := indep_insert_of_misses hI hMiss
  have hI9 : I.card = 9 := by simp [I, hJ8, hzJ]
  have hWidthI : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert z (J ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with hxEq | hxJ
      · subst x
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxJ, (mem_inter.mp hx).2⟩)
    exact (card_le_card hSub).trans (by
      have := card_insert_le z (J ∩ H)
      omega)
  have hRaw : (∑ x ∈ I, bareDegree G x) ≤ 51 := by
    have hPoint (x : Fin 67) (hx : x ∈ I) :
        bareDegree G x ≤ if x ∈ H then 7 else 5 := by
      by_cases hxH : x ∈ H
      · simp [hxH, hGrades.1 x hxH]
      · simp [hxH, hGrades.2 x hxH]
    have hSum := sum_le_sum (s := I) hPoint
    have hIndicator :
        (∑ x ∈ I, (if x ∈ H then 7 else 5)) = 5 * I.card + 2 * (I ∩ H).card := by
      have hRepr (x : Fin 67) : (if x ∈ H then 7 else 5) =
          5 + 2 * (if x ∈ H then 1 else 0) := by
        by_cases hx : x ∈ H <;> simp [hx]
      have hFilter : (∑ x ∈ I, if x ∈ H then 1 else 0) = (I ∩ H).card := by
        rw [← sum_filter]
        simp [Finset.filter_mem_eq_inter, inter_comm]
      calc
        (∑ x ∈ I, (if x ∈ H then 7 else 5)) =
            ∑ x ∈ I, (5 + 2 * (if x ∈ H then 1 else 0)) := by
          apply sum_congr rfl
          intro x hx
          exact hRepr x
        _ = (∑ _x ∈ I, (5 : Nat)) +
              (∑ x ∈ I, 2 * (if x ∈ H then 1 else 0)) := by rw [sum_add_distrib]
        _ = 5 * I.card + 2 * (I ∩ H).card := by
          simp only [sum_const, smul_eq_mul, mul_one]
          rw [← Finset.mul_sum, hFilter]
          omega
    rw [hIndicator] at hSum
    omega
  have := bareDegree_sum_eq_effective_add_excess hI'
  rw [this] at hRaw
  have hFloorI := hFloor I hI' hI9
  omega

open Classical in
/-- Every positive-contact family contains enough one-contact vertices once
its total contact sum is capped. -/
theorem one_contact_count_lower_bound_of_hit_sum
    {α : Type*} [DecidableEq α] (A : Finset α) (f : α → Nat)
    (hHit : ∀ x ∈ A, 0 < f x) (hSum : (∑ x ∈ A, f x) ≤ 72)
    (hCard : 55 ≤ A.card) :
    38 ≤ (A.filter fun x => f x = 1).card := by
  have hPoint (x : α) (hx : x ∈ A) :
      2 ≤ f x + (if f x = 1 then 1 else 0) := by
    have hp := hHit x hx
    split <;> omega
  have hAll := sum_le_sum (s := A) hPoint
  simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hAll
  change A.card * 2 ≤ (∑ x ∈ A, f x) + (A.filter fun x => f x = 1).card at hAll
  omega

open Classical in
private theorem maximum_independent_contacts_with_excess_triple
    {G : SimpleGraph (Fin 67)} {I K : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hIK : I ⊆ K)
    (hMax : ∀ J ⊆ K, G.IsIndepSet J → J.card ≤ I.card) :
    2 * (K.card - I.card) +
      (∑ x ∈ K \ I, (ordinaryContacts G I x - 2)) ≤
      (∑ a ∈ I, ordinaryContacts G K a) + 2 * I.card := by
  have hNo : ¬ enlargesIn G I K := by
    rintro ⟨J, hJK, hJ, hSize, _⟩
    have := hMax J hJK hJ
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hI hIK hNo
  have hPrivate : (oneContact G I (K \ I)).card ≤ 2 * I.card := by
    rw [← sum_fiber_sizes]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := I) fun a ha => fiber_card_le_two hG (hFib a ha))
  have hCross :
      (∑ x ∈ K \ I, ordinaryContacts G I x) =
        ∑ a ∈ I, ordinaryContacts G K a := by
    rw [show (∑ x ∈ K \ I, ordinaryContacts G I x) =
        ∑ a ∈ I, ordinaryContacts G (K \ I) a from
      sum_induced_cross_contacts_comm I (K \ I)]
    apply sum_congr rfl
    intro a ha
    have hFilter : (K \ I).filter (G.Adj a) = K.filter (G.Adj a) := by
      ext x
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨hxK, hxI⟩, hax⟩
        exact ⟨hxK, hax⟩
      · rintro ⟨hxK, hax⟩
        refine ⟨⟨hxK, ?_⟩, hax⟩
        intro hxI
        exact hI ha hxI hax.ne hax
    simp only [ordinaryContacts, hFilter]
  have hPoint (x : Fin 67) (hx : x ∈ K \ I) :
      2 + (ordinaryContacts G I x - 2) =
        ordinaryContacts G I x + (if ordinaryContacts G I x = 1 then 1 else 0) := by
    have := hDom x hx
    split <;> omega
  have hSum := sum_congr rfl hPoint
  rw [sum_add_distrib, sum_add_distrib, hCross, ← sum_filter] at hSum
  simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hIK] at hSum
  change _ + _ = _ + (oneContact G I (K \ I)).card at hSum
  omega

open Classical in
/-- In the graph left after deleting three distinct marked highs, a maximum
independent eight-set has at most eight total contacts to the deleted highs
and positive off-center excess. -/
theorem triple_deleted_independent_eight_contact_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {u v w : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ x, G.degree x ≤ 13)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hIK : I ⊆ univ \ {u, v, w})
    (hMax : ∀ J ⊆ univ \ {u, v, w}, G.IsIndepSet J → J.card ≤ 8) :
    ordinaryContacts G I u + ordinaryContacts G I v + ordinaryContacts G I w +
      (∑ x ∈ (univ \ {u, v, w}) \ I,
        (ordinaryContacts G I x - 2)) ≤ 8 := by
  let U : Finset (Fin 67) := {u, v, w}
  let K : Finset (Fin 67) := univ \ U
  have hK : K.card = 64 := by
    simp [K, U, card_sdiff, huv, huw, hvw]
  have hMax' : ∀ J ⊆ K, G.IsIndepSet J → J.card ≤ I.card := by
    intro J hJK hJ
    rw [hI8]
    exact hMax J (by simpa [K, U] using hJK) hJ
  have hInc := maximum_independent_contacts_with_excess_triple hG hI
    (by simpa [K, U] using hIK) hMax'
  have hTotal : (∑ x ∈ I, G.degree x) ≤ 104 := by
    simpa [hI8] using (sum_le_sum (s := I) fun x _ => hDegree x)
  have hSplit :
      (∑ x ∈ I, ordinaryContacts G K x) +
        (∑ x ∈ I, ordinaryContacts G U x) =
          ∑ x ∈ I, G.degree x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G U x)
  have hCross :
      (∑ x ∈ I, ordinaryContacts G U x) =
        ordinaryContacts G I u + ordinaryContacts G I v + ordinaryContacts G I w := by
    change (∑ x ∈ I, (U.filter (G.Adj x)).card) = _
    rw [← sum_induced_cross_contacts_comm I U]
    simp [U, ordinaryContacts, sum_insert, huv, huw, hvw]
    omega
  rw [hCross] at hSplit
  change 2 * (K.card - I.card) + _ ≤
    (∑ x ∈ I, ordinaryContacts G K x) + 2 * I.card at hInc
  rw [hK, hI8] at hInc
  simp only [K, U] at hInc
  have hSplit' :
      (∑ x ∈ I, ordinaryContacts G (univ \ {u, v, w}) x) +
        (ordinaryContacts G I u + ordinaryContacts G I v + ordinaryContacts G I w) =
          ∑ x ∈ I, G.degree x := by
    simpa [K, U] using hSplit
  have hLower : 96 +
      (∑ x ∈ (univ \ {u, v, w}) \ I, (ordinaryContacts G I x - 2)) ≤
        (∑ x ∈ I, ordinaryContacts G (univ \ {u, v, w}) x) := by omega
  have hUpper :
      (∑ x ∈ I, ordinaryContacts G (univ \ {u, v, w}) x) +
        (ordinaryContacts G I u + ordinaryContacts G I v + ordinaryContacts G I w) ≤ 104 := by
    exact hSplit'.le.trans hTotal
  omega

open Classical in
private theorem triple_saturated_budget_fills_all_private_fibers
    {G : SimpleGraph (Fin 67)} {D K J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hDegree : ∀ x, G.degree x ≤ 13)
    (hK : K = univ \ D) (hK64 : K.card = 64)
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJK : J ⊆ K)
    (hMax : ∀ S ⊆ K, G.IsIndepSet S → S.card ≤ 8)
    (hBalance : (∑ a ∈ J, ordinaryContacts G D a) +
      (∑ x ∈ K \ J, (ordinaryContacts G J x - 2)) = 8) :
    ∀ a ∈ J, (fiber G J (K \ J) a).card = 2 := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨S, hSK, hS, hSize, _⟩
    have hBound := hMax S hSK hS
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hMax' : ∀ S ⊆ K, G.IsIndepSet S → S.card ≤ J.card := by
    intro S hSK hS
    rw [hJ8]
    exact hMax S hSK hS
  have hInc := maximum_independent_contacts_with_excess_triple hG hJ hJK hMax'
  have hTotal : (∑ a ∈ J, G.degree a) ≤ 104 := by
    simpa [hJ8] using (sum_le_sum (s := J) fun a _ => hDegree a)
  have hSplit :
      (∑ a ∈ J, ordinaryContacts G K a) +
        (∑ a ∈ J, ordinaryContacts G D a) =
          ∑ a ∈ J, G.degree a := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have hPart := ordinary_degree_high_low_partition G D a
    change ordinaryContacts G (univ \ D) a + ordinaryContacts G D a = G.degree a at hPart
    simpa [hK] using hPart
  let E : Nat := ∑ x ∈ K \ J, (ordinaryContacts G J x - 2)
  have hDeleted : (∑ a ∈ J, ordinaryContacts G D a) + E = 8 := by
    simpa [E] using hBalance
  have hInternalUpper :
      (∑ a ∈ J, ordinaryContacts G K a) ≤ 96 + E := by
    omega
  have hIncidence := induced_incidence_bound hJ hJK hDom
  have hQUpper : (oneContact G J (K \ J)).card ≤ 16 := by
    rw [← sum_fiber_sizes]
    have hEach (a : Fin 67) (ha : a ∈ J) : (fiber G J (K \ J) a).card ≤ 2 :=
      fiber_card_le_two hG (hFib a ha)
    simpa [hJ8, Nat.mul_comm] using (sum_le_sum (s := J) hEach)
  have hCross :
      (∑ x ∈ K \ J, ordinaryContacts G J x) =
        ∑ a ∈ J, ordinaryContacts G K a := by
    rw [show (∑ x ∈ K \ J, ordinaryContacts G J x) =
        ∑ a ∈ J, ordinaryContacts G (K \ J) a from
      sum_induced_cross_contacts_comm J (K \ J)]
    apply sum_congr rfl
    intro a ha
    have hFilter : (K \ J).filter (G.Adj a) = K.filter (G.Adj a) := by
      ext x
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨hxK, hxJ⟩, hax⟩
        exact ⟨hxK, hax⟩
      · rintro ⟨hxK, hax⟩
        refine ⟨⟨hxK, ?_⟩, hax⟩
        intro hxJ
        exact hJ ha hxJ hax.ne hax
    simp only [ordinaryContacts, hFilter]
  have hPoint (x : Fin 67) (hx : x ∈ K \ J) :
      2 + (ordinaryContacts G J x - 2) =
        ordinaryContacts G J x + (if ordinaryContacts G J x = 1 then 1 else 0) := by
    have hPos := hDom x hx
    split <;> omega
  have hIdentity := sum_congr rfl hPoint
  rw [sum_add_distrib, sum_add_distrib, hCross, ← sum_filter] at hIdentity
  simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hJK] at hIdentity
  have hIdentity' : 2 * (K.card - J.card) + E =
      (∑ a ∈ J, ordinaryContacts G K a) + (oneContact G J (K \ J)).card := by
    simpa [E, oneContact, Nat.mul_comm] using hIdentity
  have hInternal :
      (∑ a ∈ J, ordinaryContacts G K a) = 96 + E := by
    have hLower : 96 + E ≤ (∑ a ∈ J, ordinaryContacts G K a) := by
      rw [hK64, hJ8] at hIdentity'
      have hQ := hQUpper
      omega
    omega
  have hQ : (oneContact G J (K \ J)).card = 16 := by
    rw [hK64, hJ8, hInternal] at hIdentity'
    omega
  have hFiberSum : (∑ a ∈ J, (fiber G J (K \ J) a).card) = 16 := by
    rw [sum_fiber_sizes, hQ]
  have hFiberCap (a : Fin 67) (ha : a ∈ J) : (fiber G J (K \ J) a).card ≤ 2 :=
    fiber_card_le_two hG (hFib a ha)
  intro a ha
  by_contra hNe
  have hLt : (fiber G J (K \ J) a).card < 2 :=
    lt_of_le_of_ne (hFiberCap a ha) hNe
  have hStrict := sum_lt_sum hFiberCap ⟨a, ha, hLt⟩
  have hConst : (∑ _a ∈ J, (2 : Nat)) = 16 := by simp [hJ8]
  rw [hFiberSum, hConst] at hStrict
  omega

open Classical in
private theorem singleton_deleted_high_forces_four_clique
    {G : SimpleGraph (Fin 67)} {H C K J : Finset (Fin 67)} {p z : Fin 67}
    (hG : G.CliqueFree 4)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hGrades : (∀ x ∈ H, bareDegree G x ≤ 7) ∧
      (∀ x ∉ H, bareDegree G x ≤ 5))
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJK : J ⊆ K)
    (hMax : ∀ S ⊆ K, G.IsIndepSet S → S.card ≤ 8)
    (hFull : ∀ a ∈ J, (fiber G J (K \ J) a).card = 2)
    (hWidth : (J ∩ H).card ≤ 2) (hC6 : C.card = 6) (hCJ : C ⊆ J)
    (hC : ∀ a ∈ C, Bare G p a) (hp : p ∈ H) (hz : z ∈ H) (hpz : p ≠ z)
    (hpK : p ∉ K) (hzK : z ∉ K)
    (hOne : ordinaryContacts G J z = 1) : False := by
  have hFilterCard : (J.filter (G.Adj z)).card = 1 := by simpa [ordinaryContacts] using hOne
  obtain ⟨a, hFilterEq⟩ := card_eq_one.mp hFilterCard
  have haFilter : a ∈ J.filter (G.Adj z) := by rw [hFilterEq]; simp
  have haJ : a ∈ J := (mem_filter.mp haFilter).1
  have hza : G.Adj z a := (mem_filter.mp haFilter).2
  let F := fiber G J (K \ J) a
  have hF : F.card = 2 := hFull a haJ
  obtain ⟨x, hxF, y, hyF, hxy⟩ := one_lt_card.mp (by rw [hF]; decide)
  have hxOut : x ∉ J := (mem_sdiff.mp (mem_filter.mp hxF).1).2
  have hyOut : y ∉ J := (mem_sdiff.mp (mem_filter.mp hyF).1).2
  have hxPrivate := fiber_private hxF hxOut
  have hyPrivate := fiber_private hyF hyOut
  have hXY : G.Adj x y := by
    by_contra hNoEdge
    have hSwap := swap_two hJ haJ hxPrivate hyPrivate hxy hNoEdge
    have hSwapSub : insert x (insert y (J.erase a)) ⊆ K := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact (mem_sdiff.mp (mem_filter.mp hxF).1).1
      · rcases mem_insert.mp hb with rfl | hb
        · exact (mem_sdiff.mp (mem_filter.mp hyF).1).1
        · exact hJK (mem_of_mem_erase hb)
    have hTooLarge := hMax _ hSwapSub hSwap.1
    rw [hSwap.2, hJ8] at hTooLarge
    omega
  have hRotX := swap_one hJ haJ hxPrivate
  have hRotY := swap_one hJ haJ hyPrivate
  let Jx := insert x (J.erase a)
  let Jy := insert y (J.erase a)
  have hJxK : Jx ⊆ K := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (mem_sdiff.mp (mem_filter.mp hxF).1).1
    · exact hJK (mem_of_mem_erase hb)
  have hJyK : Jy ⊆ K := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (mem_sdiff.mp (mem_filter.mp hyF).1).1
    · exact hJK (mem_of_mem_erase hb)
  have hWidthX : (Jx ∩ H).card ≤ 3 := by
    have hSub : Jx ∩ H ⊆ insert x (J ∩ H) := by
      intro b hb
      have hbH := (mem_inter.mp hb).2
      rcases mem_insert.mp (mem_inter.mp hb).1 with rfl | hbJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hbJ, hbH⟩)
    have h := card_le_card hSub
    have hInsert := card_insert_le x (J ∩ H)
    omega
  have hWidthY : (Jy ∩ H).card ≤ 3 := by
    have hSub : Jy ∩ H ⊆ insert y (J ∩ H) := by
      intro b hb
      have hbH := (mem_inter.mp hb).2
      rcases mem_insert.mp (mem_inter.mp hb).1 with rfl | hbJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hbJ, hbH⟩)
    have h := card_le_card hSub
    have hInsert := card_insert_le y (J ∩ H)
    omega
  have hKeepX : 5 ≤ (C ∩ Jx).card := by
    have hSub : C.erase a ⊆ C ∩ Jx := by
      intro b hb
      have hbC := mem_of_mem_erase hb
      have hbJ := hCJ hbC
      refine mem_inter.mpr ⟨hbC, mem_insert_of_mem (mem_erase.mpr ⟨?_, hbJ⟩)⟩
      exact ne_of_mem_erase hb
    have hCard := card_le_card hSub
    by_cases haC : a ∈ C
    · rw [card_erase_of_mem haC, hC6] at hCard
      exact hCard
    · rw [erase_eq_of_notMem haC, hC6] at hCard
      omega
  have hKeepY : 5 ≤ (C ∩ Jy).card := by
    have hSub : C.erase a ⊆ C ∩ Jy := by
      intro b hb
      have hbC := mem_of_mem_erase hb
      have hbJ := hCJ hbC
      refine mem_inter.mpr ⟨hbC, mem_insert_of_mem (mem_erase.mpr ⟨?_, hbJ⟩)⟩
      exact ne_of_mem_erase hb
    have hCard := card_le_card hSub
    by_cases haC : a ∈ C
    · rw [card_erase_of_mem haC, hC6] at hCard
      exact hCard
    · rw [erase_eq_of_notMem haC, hC6] at hCard
      omega
  have hRotX8 : Jx.card = 8 := by simpa [Jx] using hRotX.2.trans hJ8
  have hRotY8 : Jy.card = 8 := by simpa [Jy] using hRotY.2.trans hJ8
  have hzX : 0 < ordinaryContacts G Jx z :=
    omitted_high_meets_retained_eight hFloor hRotX.1 hRotX8 hz hp hpz
      (fun hpJ => hpK (hJxK hpJ)) (fun hzJ => hzK (hJxK hzJ))
      hWidthX hKeepX hC hGrades
  have hzY : 0 < ordinaryContacts G Jy z :=
    omitted_high_meets_retained_eight hFloor hRotY.1 hRotY8 hz hp hpz
      (fun hpJ => hpK (hJyK hpJ)) (fun hzJ => hzK (hJyK hzJ))
      hWidthY hKeepY hC hGrades
  have hxz : G.Adj z x := by
    have hxContact := card_pos.mp hzX
    obtain ⟨b, hb⟩ := hxContact
    rcases mem_insert.mp (mem_filter.mp hb).1 with rfl | hbErase
    · exact (mem_filter.mp hb).2
    · have hbJ : b ∈ J := mem_of_mem_erase hbErase
      have hbNe : b ≠ a := ne_of_mem_erase hbErase
      have hbSingleton : b ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hbJ, (mem_filter.mp hb).2⟩
      rw [hFilterEq] at hbSingleton
      exact (hbNe (mem_singleton.mp hbSingleton)).elim
  have hyz : G.Adj z y := by
    have hyContact := card_pos.mp hzY
    obtain ⟨b, hb⟩ := hyContact
    rcases mem_insert.mp (mem_filter.mp hb).1 with rfl | hbErase
    · exact (mem_filter.mp hb).2
    · have hbJ : b ∈ J := mem_of_mem_erase hbErase
      have hbNe : b ≠ a := ne_of_mem_erase hbErase
      have hbSingleton : b ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hbJ, (mem_filter.mp hb).2⟩
      rw [hFilterEq] at hbSingleton
      exact (hbNe (mem_singleton.mp hbSingleton)).elim
  exact four_clique_absurd hG (fiber_contact hxF).2.symm (fiber_contact hyF).2.symm
    hXY hza hxz hyz

open Classical in
private theorem narrow_singleton_deleted_high_forces_four_clique
    {G : SimpleGraph (Fin 67)} {H K J : Finset (Fin 67)} {z : Fin 67}
    (hG : G.CliqueFree 4)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hGrades : (∀ x ∈ H, bareDegree G x ≤ 7) ∧
      (∀ x ∉ H, bareDegree G x ≤ 5))
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJK : J ⊆ K)
    (hMax : ∀ S ⊆ K, G.IsIndepSet S → S.card ≤ 8)
    (hFull : ∀ a ∈ J, (fiber G J (K \ J) a).card = 2)
    (hWidth : (J ∩ H).card ≤ 1) (hz : z ∈ H) (hzK : z ∉ K)
    (hOne : ordinaryContacts G J z = 1) : False := by
  have hFilterCard : (J.filter (G.Adj z)).card = 1 := by simpa [ordinaryContacts] using hOne
  obtain ⟨a, hFilterEq⟩ := card_eq_one.mp hFilterCard
  have haFilter : a ∈ J.filter (G.Adj z) := by rw [hFilterEq]; simp
  have haJ : a ∈ J := (mem_filter.mp haFilter).1
  have hza : G.Adj z a := (mem_filter.mp haFilter).2
  let F := fiber G J (K \ J) a
  have hF : F.card = 2 := hFull a haJ
  obtain ⟨x, hxF, y, hyF, hxy⟩ := one_lt_card.mp (by rw [hF]; decide)
  have hxOut : x ∉ J := (mem_sdiff.mp (mem_filter.mp hxF).1).2
  have hyOut : y ∉ J := (mem_sdiff.mp (mem_filter.mp hyF).1).2
  have hxPrivate := fiber_private hxF hxOut
  have hyPrivate := fiber_private hyF hyOut
  have hXY : G.Adj x y := by
    by_contra hNoEdge
    have hSwap := swap_two hJ haJ hxPrivate hyPrivate hxy hNoEdge
    have hSwapSub : insert x (insert y (J.erase a)) ⊆ K := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact (mem_sdiff.mp (mem_filter.mp hxF).1).1
      · rcases mem_insert.mp hb with rfl | hb
        · exact (mem_sdiff.mp (mem_filter.mp hyF).1).1
        · exact hJK (mem_of_mem_erase hb)
    have hTooLarge := hMax _ hSwapSub hSwap.1
    rw [hSwap.2, hJ8] at hTooLarge
    omega
  have hRotX := swap_one hJ haJ hxPrivate
  have hRotY := swap_one hJ haJ hyPrivate
  let Jx := insert x (J.erase a)
  let Jy := insert y (J.erase a)
  have hJxK : Jx ⊆ K := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (mem_sdiff.mp (mem_filter.mp hxF).1).1
    · exact hJK (mem_of_mem_erase hb)
  have hJyK : Jy ⊆ K := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (mem_sdiff.mp (mem_filter.mp hyF).1).1
    · exact hJK (mem_of_mem_erase hb)
  have hWidthX : (Jx ∩ H).card ≤ 2 := by
    have hSub : Jx ∩ H ⊆ insert x (J ∩ H) := by
      intro b hb
      have hbH := (mem_inter.mp hb).2
      rcases mem_insert.mp (mem_inter.mp hb).1 with rfl | hbJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hbJ, hbH⟩)
    have h := card_le_card hSub
    have hInsert := card_insert_le x (J ∩ H)
    omega
  have hWidthY : (Jy ∩ H).card ≤ 2 := by
    have hSub : Jy ∩ H ⊆ insert y (J ∩ H) := by
      intro b hb
      have hbH := (mem_inter.mp hb).2
      rcases mem_insert.mp (mem_inter.mp hb).1 with rfl | hbJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hbJ, hbH⟩)
    have h := card_le_card hSub
    have hInsert := card_insert_le y (J ∩ H)
    omega
  have hzX : 0 < ordinaryContacts G Jx z :=
    omitted_high_meets_narrow_eight hFloor hRotX.1 (by rw [hRotX.2, hJ8]) hz
      (fun hzJ => hzK (hJxK hzJ)) hWidthX hGrades
  have hzY : 0 < ordinaryContacts G Jy z :=
    omitted_high_meets_narrow_eight hFloor hRotY.1 (by rw [hRotY.2, hJ8]) hz
      (fun hzJ => hzK (hJyK hzJ)) hWidthY hGrades
  have hxz : G.Adj z x := by
    obtain ⟨b, hb⟩ := card_pos.mp hzX
    rcases mem_insert.mp (mem_filter.mp hb).1 with rfl | hbErase
    · exact (mem_filter.mp hb).2
    · have hbJ : b ∈ J := mem_of_mem_erase hbErase
      have hbNe : b ≠ a := ne_of_mem_erase hbErase
      have hbSingleton : b ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hbJ, (mem_filter.mp hb).2⟩
      rw [hFilterEq] at hbSingleton
      exact (hbNe (mem_singleton.mp hbSingleton)).elim
  have hyz : G.Adj z y := by
    obtain ⟨b, hb⟩ := card_pos.mp hzY
    rcases mem_insert.mp (mem_filter.mp hb).1 with rfl | hbErase
    · exact (mem_filter.mp hb).2
    · have hbJ : b ∈ J := mem_of_mem_erase hbErase
      have hbNe : b ≠ a := ne_of_mem_erase hbErase
      have hbSingleton : b ∈ J.filter (G.Adj z) := mem_filter.mpr ⟨hbJ, (mem_filter.mp hb).2⟩
      rw [hFilterEq] at hbSingleton
      exact (hbNe (mem_singleton.mp hbSingleton)).elim
  exact four_clique_absurd hG (fiber_contact hxF).2.symm (fiber_contact hyF).2.symm
    hXY hza hxz hyz

open Classical in
/-- If a high vertex has six bare low neighbors, then any prescribed pair of
other highs can be omitted together with it by a maximum independent nine-set. -/
theorem nine_high_triple_avoidable_from_six_low_neighbors
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hDegree : ∀ x, G.degree x ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 9)
    (hGrades : (∀ x ∈ H, bareDegree G x ≤ 7) ∧
      (∀ x ∉ H, bareDegree G x ≤ 5))
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (p v w : Fin 67) (hp : p ∈ H) (hv : v ∈ H) (hw : w ∈ H)
    (hpv : p ≠ v) (hpw : p ≠ w) (hvw : v ≠ w)
    (C : Finset (Fin 67)) (hC6 : C.card = 6)
    (hCH : C ⊆ univ \ H) (hBare : ∀ a ∈ C, Bare G p a) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧
      p ∉ I ∧ v ∉ I ∧ w ∉ I := by
  classical
  by_contra hNo
  let D : Finset (Fin 67) := {p, v, w}
  let K : Finset (Fin 67) := univ \ D
  have hpw' : p ≠ w := hpw
  have hpv' : p ≠ v := hpv
  have hvw' : v ≠ w := hvw
  have hDcard : D.card = 3 := by simp [D, hpv', hpw', hvw']
  have hK64 : K.card = 64 := by
    have hCard := card_sdiff_add_card_inter (univ : Finset (Fin 67)) D
    have hInter : (univ : Finset (Fin 67)) ∩ D = D := by simp
    rw [hInter, hDcard] at hCard
    simp only [card_univ, Fintype.card_fin] at hCard
    have hCard' : K.card + 3 = 67 := by simpa [K] using hCard
    omega
  have hNoNine : ∀ I : Finset (Fin 67), I ⊆ K → G.IsIndepSet I → I.card ≠ 9 := by
    intro I hIK hI hI9
    apply hNo
    refine ⟨I, hI, hI9, ?_, ?_, ?_⟩
    · intro hpI
      exact (mem_sdiff.mp (hIK hpI)).2 (by simp [K, D])
    · intro hvI
      exact (mem_sdiff.mp (hIK hvI)).2 (by simp [K, D])
    · intro hwI
      exact (mem_sdiff.mp (hIK hwI)).2 (by simp [K, D])
  have hMax : ∀ I ⊆ K, G.IsIndepSet I → I.card ≤ 8 := by
    intro I hIK hI
    by_contra hLarge
    obtain ⟨J, hJI, hJ9⟩ := exists_subset_card_eq (show 9 ≤ I.card by omega)
    exact hNoNine J (hJI.trans hIK) (hI.mono (coe_subset.mpr hJI)) hJ9
  have hCK : C ⊆ K := by
    intro a ha
    have haNotH := (mem_sdiff.mp (hCH ha)).2
    refine mem_sdiff.mpr ⟨mem_univ a, ?_⟩
    simp only [D, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact haNotH hp
    · exact haNotH hv
    · exact haNotH hw
  have hCind : G.IsIndepSet C := by
    apply (bareNeighbors_independent G univ p).mono (coe_subset.mpr ?_)
    intro a ha
    exact mem_filter.mpr ⟨mem_univ a, hBare a ha⟩
  have hOCard : (K \ C).card = 58 := by
    rw [card_sdiff_of_subset hCK, hK64, hC6]
  have hDsubH : D ⊆ H := by
    intro x hx
    simp only [D, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hv
    · exact hw
  have hKHigh : (K ∩ H).card = 6 := by
    have hEq : K ∩ H = H \ D := by
      ext x
      simp [K, D, and_comm, hDsubH]
    rw [hEq, card_sdiff_of_subset hDsubH, hH]
    simp [D, hpv', hpw', hvw']
  let O : Finset (Fin 67) := K \ C
  let W : Finset (Fin 67) := O \ H
  let Hit : Finset (Fin 67) := O.filter fun x => 0 < ordinaryContacts G C x
  let Miss : Finset (Fin 67) := O.filter fun x => ordinaryContacts G C x = 0
  have hO58 : O.card = 58 := by simpa [O] using hOCard
  have hW52 : W.card = 52 := by
    have hOH : (O ∩ H).card = 6 := by
      have hEq : O ∩ H = K ∩ H := by
        ext x
        simp only [O, mem_inter, mem_sdiff]
        constructor
        · rintro ⟨⟨hxK, _⟩, hxH⟩
          exact ⟨hxK, hxH⟩
        · rintro ⟨hxK, hxH⟩
          refine ⟨⟨hxK, ?_⟩, hxH⟩
          intro hxC
          exact (mem_sdiff.mp (hCH hxC)).2 hxH
      simpa [hEq] using hKHigh
    have hPart := card_sdiff_add_card_inter O H
    rw [hOH, hO58] at hPart
    simpa [W, inter_comm] using hPart
  have hHitMiss : Hit.card + Miss.card = O.card := by
    have hSplit := card_filter_add_card_filter_not (s := O)
      (fun x => 0 < ordinaryContacts G C x)
    have hEq : O.filter (fun x => ¬ 0 < ordinaryContacts G C x) = Miss := by
      ext x
      simp [Miss, Nat.not_lt]
    rw [hEq] at hSplit
    simpa [Hit] using hSplit
  have hMissClique : G.IsClique (Miss : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNoEdge
    have hxMiss : x ∈ Miss := by simpa using hx
    have hyMiss : y ∈ Miss := by simpa using hy
    have hxO := (mem_filter.mp hxMiss).1
    have hyO := (mem_filter.mp hyMiss).1
    have hxZero := (mem_filter.mp hxMiss).2
    have hyZero := (mem_filter.mp hyMiss).2
    have hxyNe : x ≠ y := hxy
    let J : Finset (Fin 67) := insert x (insert y C)
    have hxNotC : x ∉ C := (mem_sdiff.mp hxO).2
    have hyNotC : y ∉ C := (mem_sdiff.mp hyO).2
    have hBase : G.IsIndepSet (insert y C : Finset (Fin 67)) := by
      simpa using (indep_insert_of_misses hCind (by
        intro a ha hAdj
        have hContact : 0 < ordinaryContacts G C y :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hAdj⟩⟩
        omega))
    have hJInd : G.IsIndepSet J := by
      apply indep_insert_of_misses hBase
      intro a ha hAdj
      simp only [J, mem_insert] at ha
      rcases ha with rfl | ha
      · exact hNoEdge hAdj
      · have hContact : 0 < ordinaryContacts G C x :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hAdj⟩⟩
        omega
    have hJ8 : J.card = 8 := by simp [J, hC6, hxNotC, hyNotC, hxyNe]
    have hJK : J ⊆ K := by
      intro z hz
      simp only [J, mem_insert] at hz
      rcases hz with hzx | hrest
      · subst z
        exact (mem_sdiff.mp hxO).1
      · rcases hrest with hzy | hzCmem
        · subst z
          exact (mem_sdiff.mp hyO).1
        · exact hCK hzCmem
    have hWidth : (J ∩ H).card ≤ 2 := by
      have hSub : J ∩ H ⊆ ({x, y} : Finset (Fin 67)) := by
        intro z hz
        have hzJ := (mem_inter.mp hz).1
        have hzNotC : z ∉ C := by
          intro hzC
          exact (mem_sdiff.mp (hCH hzC)).2 (mem_inter.mp hz).2
        simp only [J, mem_insert] at hzJ
        rcases hzJ with hzx | hrest
        · subst z
          simp
        · rcases hrest with hzy | hzCmem
          · subst z
            simp
          · exact (hzNotC hzCmem).elim
      exact (card_le_card hSub).trans (by simp [hxyNe])
    have hvJ : v ∉ J := by
      intro hvJ
      exact (mem_sdiff.mp (hJK hvJ)).2 (by simp [K, D])
    have hwJ : w ∉ J := by
      intro hwJ
      exact (mem_sdiff.mp (hJK hwJ)).2 (by simp [K, D])
    have hvContact := omitted_high_meets_narrow_eight hFloor hJInd hJ8 hv hvJ hWidth hGrades
    have hwContact := omitted_high_meets_narrow_eight hFloor hJInd hJ8 hw hwJ hWidth hGrades
    have hpContact : 6 ≤ ordinaryContacts G J p := by
      have hSub : C ⊆ J.filter (G.Adj p) := by
        intro a ha
        have haJ : a ∈ J := by simp [J, ha]
        exact mem_filter.mpr ⟨haJ, (hBare a ha).1⟩
      simpa [ordinaryContacts] using (hC6 ▸ card_le_card hSub)
    have hBudget := triple_deleted_independent_eight_contact_budget hG hDegree hpv hpw hvw
      hJInd hJ8 hJK hMax
    have hDelEq : (∑ a ∈ J, ordinaryContacts G D a) =
        ordinaryContacts G J p + ordinaryContacts G J v + ordinaryContacts G J w := by
      rw [← sum_induced_cross_contacts_comm J D]
      simp [D, ordinaryContacts, hpv, hpw, hvw]
      omega
    have hB : ordinaryContacts G J p + ordinaryContacts G J v + ordinaryContacts G J w +
        (∑ x ∈ K \ J, (ordinaryContacts G J x - 2)) ≤ 8 := by
      simpa [D, K] using hBudget
    have hBalance : (∑ a ∈ J, ordinaryContacts G D a) +
        (∑ x ∈ K \ J, (ordinaryContacts G J x - 2)) = 8 := by
      rw [hDelEq]
      have hLower : 8 ≤ ordinaryContacts G J p + ordinaryContacts G J v + ordinaryContacts G J w := by
        omega
      omega
    have hFull := triple_saturated_budget_fills_all_private_fibers hG hDegree rfl hK64
      hJInd hJ8 hJK hMax hBalance
    have hpK : p ∉ K := by simp [K, D]
    have hvK : v ∉ K := by simp [K, D]
    have hPExact : ordinaryContacts G J p = 6 := by omega
    have hvExact : ordinaryContacts G J v = 1 := by omega
    have hwExact : ordinaryContacts G J w = 1 := by omega
    exact singleton_deleted_high_forces_four_clique hG hFloor hGrades hJInd hJ8 hJK hMax
      hFull hWidth hC6 (by intro a ha; simp [J, ha]) hBare hp hv hpv hpK hvK hvExact
  have hMiss3 : Miss.card ≤ 3 := by
    by_contra hLarge
    obtain ⟨T, hTM, hT4⟩ := exists_subset_card_eq (show 4 ≤ Miss.card by omega)
    have hClique : G.IsNClique 4 T := ⟨hMissClique.subset (coe_subset.mpr hTM), hT4⟩
    exact hG T hClique
  have hHit55 : 55 ≤ Hit.card := by omega
  have hContactSum : (∑ x ∈ Hit, ordinaryContacts G C x) ≤ 72 := by
    rw [sum_induced_cross_contacts_comm C Hit]
    have hPoint (a : Fin 67) (ha : a ∈ C) : ordinaryContacts G Hit a ≤ 12 := by
      have hpNotHit : p ∉ Hit := by
        intro hpHit
        have hpO := (mem_filter.mp hpHit).1
        have hpK' := (mem_sdiff.mp hpO).1
        exact (mem_sdiff.mp hpK').2 (by simp [D])
      have hDegreeSplit := ordinary_degree_high_low_partition G Hit a
      have hpOutside : 1 ≤ ordinaryContacts G (univ \ Hit) a := by
        have : p ∈ (univ \ Hit).filter (G.Adj a) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hpNotHit⟩, (hBare a ha).1.symm⟩
        exact card_pos.mpr ⟨p, this⟩
      change ordinaryContacts G (univ \ Hit) a + ordinaryContacts G Hit a = G.degree a at hDegreeSplit
      have hDeg := hDegree a
      omega
    simpa [hC6] using (sum_le_sum (s := C) hPoint)
  have hOneCount : 38 ≤ (Hit.filter fun x => ordinaryContacts G C x = 1).card :=
    one_contact_count_lower_bound_of_hit_sum Hit (ordinaryContacts G C) (by
      intro x hx
      exact (mem_filter.mp hx).2) hContactSum hHit55
  have hOneO : (Hit.filter fun x => ordinaryContacts G C x = 1) = oneContact G C O := by
    ext x
    simp only [mem_filter, Hit, oneContact]
    constructor
    · rintro ⟨⟨hxO, _⟩, hxOne⟩
      exact ⟨hxO, hxOne⟩
    · rintro ⟨hxO, hxOne⟩
      exact ⟨⟨hxO, by rw [hxOne]; decide⟩, hxOne⟩
  have hLowOne : 32 ≤ (oneContact G C W).card := by
    have hOneCard : 38 ≤ (oneContact G C O).card := by simpa [hOneO] using hOneCount
    have hPart := card_sdiff_add_card_inter (oneContact G C O) H
    have hInter : ((oneContact G C O) ∩ H).card ≤ 6 := by
      have hSub : (oneContact G C O) ∩ H ⊆ K ∩ H := by
        intro x hx
        exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).1, (mem_inter.mp hx).2⟩
      exact (card_le_card hSub).trans (by rw [hKHigh])
    have hEq : oneContact G C W = oneContact G C O \ H := by
      ext x
      simp only [oneContact, W, O, mem_sdiff, mem_filter]
      tauto
    rw [← hEq] at hPart
    omega
  have hFiberSum : (∑ a ∈ C, (fiber G C W a).card) = (oneContact G C W).card :=
    sum_fiber_sizes G C W
  have hSomeFiber : ∃ a ∈ C, 6 ≤ (fiber G C W a).card := by
    by_contra! hNone
    have hEach (a : Fin 67) (ha : a ∈ C) : (fiber G C W a).card ≤ 5 := by
      have h := hNone a ha
      omega
    have hSum := sum_le_sum (s := C) hEach
    rw [hFiberSum] at hSum
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    rw [hC6] at hSum
    omega
  obtain ⟨a, haC, hFiber6⟩ := hSomeFiber
  let F := fiber G C W a
  have hFTriangle : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
    intro T hTF hTri
    exact hG _ (hTri.insert (a := a) fun x hx => (fiber_contact (hTF hx)).2.symm)
  have hTriple : ∃ T ⊆ F, G.IsIndepSet T ∧ T.card = 3 := by
    by_contra hNone
    have hSmall : ∀ T ⊆ F, G.IsIndepSet T → T.card ≤ 2 := by
      intro T hTF hT
      by_contra hLarge
      obtain ⟨T3, hT3, hT3card⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      apply hNone
      exact ⟨T3, hT3.trans hTF, hT.mono (coe_subset.mpr hT3), hT3card⟩
    have hF5 := triangleFree_independentTwo_card_le_five hFTriangle hSmall
    have hFCard : F.card ≥ 6 := by simpa [F] using hFiber6
    omega
  obtain ⟨T, hTF, hTind, hT3⟩ := hTriple
  let J2 := C.erase a ∪ T
  have hTprivate (x : Fin 67) (hxT : x ∈ T) : OrdinaryPrivateAt G C a x := by
    have hxW := (mem_filter.mp (hTF hxT)).1
    have hxO := (mem_sdiff.mp hxW).1
    have hxNotC := (mem_sdiff.mp hxO).2
    exact fiber_private (hTF hxT) hxNotC
  have hJ2Ind : G.IsIndepSet J2 := by
    intro x hx y hy hxy hadj
    change x ∈ J2 at hx
    change y ∈ J2 at hy
    simp only [J2, mem_union] at hx hy
    rcases hx with hxC | hxT <;> rcases hy with hyC | hyT
    · exact hCind (mem_of_mem_erase hxC) (mem_of_mem_erase hyC) hxy hadj
    · exact (hTprivate y hyT).2.2 x (mem_of_mem_erase hxC) (ne_of_mem_erase hxC) hadj.symm
    · exact (hTprivate x hxT).2.2 y (mem_of_mem_erase hyC) (ne_of_mem_erase hyC) hadj
    · exact hTind hxT hyT hxy hadj
  have hJ2Card : J2.card = 8 := by
    have hDisj : Disjoint (C.erase a) T := by
      rw [Finset.disjoint_left]
      intro x hxErase hxT
      have hxC := mem_of_mem_erase hxErase
      have hxW : x ∈ W := (mem_filter.mp (hTF hxT)).1
      have hxO := (mem_sdiff.mp hxW).1
      exact (mem_sdiff.mp hxO).2 hxC
    rw [card_union_of_disjoint hDisj, card_erase_of_mem haC, hC6, hT3]
  have hJ2K : J2 ⊆ K := by
    intro x hx
    change x ∈ J2 at hx
    simp only [J2, mem_union] at hx
    rcases hx with hxC | hxT
    · exact hCK (mem_of_mem_erase hxC)
    · have hxW := (mem_filter.mp (hTF hxT)).1
      exact (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
  have hJ2Width : (J2 ∩ H).card ≤ 1 := by
    have hSub : J2 ∩ H ⊆ T ∩ H := by
      intro x hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      simp only [J2, mem_union] at hxJ
      rcases hxJ with hxErase | hxT
      · have hxC := mem_of_mem_erase hxErase
        exact False.elim ((mem_sdiff.mp (hCH hxC)).2 hxH)
      · exact mem_inter.mpr ⟨hxT, hxH⟩
    have hTlow : T ⊆ univ \ H := by
      intro x hx
      have hxW := (mem_filter.mp (hTF hx)).1
      exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hxW).2⟩
    have hTInterSet : T ∩ H = ∅ := by
      ext x
      constructor
      · intro hx
        rcases mem_inter.mp hx with ⟨hxT, hxH⟩
        exact False.elim ((mem_sdiff.mp (hTlow hxT)).2 hxH)
      · intro hx
        simp at hx
    have hTInter : (T ∩ H).card = 0 := by simp [hTInterSet]
    have hCardSub := card_le_card hSub
    omega
  have hKeepJ2 : 5 ≤ (C ∩ J2).card := by
    have hSub : C.erase a ⊆ C ∩ J2 := by
      intro x hx
      refine mem_inter.mpr ⟨mem_of_mem_erase hx, ?_⟩
      exact mem_union_left _ hx
    have hCard := card_le_card hSub
    rw [card_erase_of_mem haC, hC6] at hCard
    exact hCard
  have hvJ2 : v ∉ J2 := fun hvJ => (mem_sdiff.mp (hJ2K hvJ)).2 (by simp [K, D])
  have hwJ2 : w ∉ J2 := fun hwJ => (mem_sdiff.mp (hJ2K hwJ)).2 (by simp [K, D])
  have hJ2Width2 : (J2 ∩ H).card ≤ 2 := hJ2Width.trans (by decide)
  have hvK : v ∉ K := by simp [K, D]
  have hvJ2Contact := omitted_high_meets_narrow_eight hFloor hJ2Ind hJ2Card hv hvJ2 hJ2Width2 hGrades
  have hwJ2Contact := omitted_high_meets_narrow_eight hFloor hJ2Ind hJ2Card hw hwJ2 hJ2Width2 hGrades
  have hP5 : 5 ≤ ordinaryContacts G J2 p := by
    have hSub : C.erase a ⊆ J2.filter (G.Adj p) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_left _ hx, (hBare x (mem_of_mem_erase hx)).1⟩
    have hCard := card_le_card hSub
    simpa [ordinaryContacts, card_erase_of_mem haC, hC6] using hCard
  have haExcess : 1 ≤ ordinaryContacts G J2 a - 2 := by
    have hSub : T ⊆ J2.filter (G.Adj a) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_right _ hx, (fiber_contact (hTF hx)).2.symm⟩
    have hCard := card_le_card hSub
    change T.card ≤ (J2.filter (G.Adj a)).card at hCard
    rw [hT3] at hCard
    change 1 ≤ (J2.filter (G.Adj a)).card - 2
    omega
  have hBudget2 := triple_deleted_independent_eight_contact_budget hG hDegree hpv hpw hvw
    hJ2Ind hJ2Card hJ2K hMax
  have hDelEq2 : (∑ x ∈ J2, ordinaryContacts G D x) =
      ordinaryContacts G J2 p + ordinaryContacts G J2 v + ordinaryContacts G J2 w := by
    rw [← sum_induced_cross_contacts_comm J2 D]
    simp [D, ordinaryContacts, hpv, hpw, hvw]
    omega
  have hB2 : ordinaryContacts G J2 p + ordinaryContacts G J2 v + ordinaryContacts G J2 w +
        (∑ x ∈ K \ J2, (ordinaryContacts G J2 x - 2)) ≤ 8 := by
    simpa [D, K] using hBudget2
  have haK : a ∈ K := hCK haC
  have haNotJ2 : a ∉ J2 := by
    intro haJ
    simp only [J2, mem_union] at haJ
    rcases haJ with haErase | haT
    · exact (mem_erase.mp haErase).1 rfl
    · have haW := (mem_filter.mp (hTF haT)).1
      have haO := (mem_sdiff.mp haW).1
      exact (mem_sdiff.mp haO).2 haC
  have haOutside : a ∈ K \ J2 := mem_sdiff.mpr ⟨haK, haNotJ2⟩
  have hExcessLower : 1 ≤ (∑ x ∈ K \ J2, (ordinaryContacts G J2 x - 2)) := by
    have h := single_le_sum (s := K \ J2) (f := fun x => ordinaryContacts G J2 x - 2)
      (fun _ _ => Nat.zero_le _) haOutside
    exact le_trans haExcess h
  have hBalance2 : (∑ x ∈ J2, ordinaryContacts G D x) +
      (∑ x ∈ K \ J2, (ordinaryContacts G J2 x - 2)) = 8 := by
    rw [hDelEq2]
    have hLower : 7 ≤ ordinaryContacts G J2 p + ordinaryContacts G J2 v + ordinaryContacts G J2 w := by
      omega
    have hLower8 : 8 ≤ ordinaryContacts G J2 p + ordinaryContacts G J2 v + ordinaryContacts G J2 w +
        (∑ x ∈ K \ J2, (ordinaryContacts G J2 x - 2)) := by omega
    exact Nat.le_antisymm hB2 hLower8
  have hFull2 := triple_saturated_budget_fills_all_private_fibers hG hDegree rfl hK64
    hJ2Ind hJ2Card hJ2K hMax hBalance2
  have hvExact2 : ordinaryContacts G J2 v = 1 := by omega
  exact narrow_singleton_deleted_high_forces_four_clique hG hFloor hGrades hJ2Ind hJ2Card hJ2K hMax
    hFull2 hJ2Width hv hvK hvExact2

end Erdos151.Order67
