import Order67ThirteenHighElevenNoEightAllGradeNineElevenAGenericTerminal

/-! Retained-low row costs for the eleven-A profile, allowing either exception
to have fewer than six spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_eleven_a_retained_rows_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p ≤ 6) (hq6 : spokes G H q ≤ 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11)
    (hDPair : H \ H.filter (fun v => spokes G H v = 7) = {p,q}) :
    ∃ R : Fin 67 → Finset (Fin 67),
      (∀ a ∈ H.filter (fun v => spokes G H v = 7),
        R a ⊆ (lows H).filter (Bare G a) ∧ (R a).card = 5 ∧
          (∑ l ∈ R a, (bareContacts G H l - 1)) +
            bareContacts G (H \ H.filter (fun v => spokes G H v = 7)) a ≤ 2) ∧
      (∑ a ∈ H.filter (fun v => spokes G H v = 7),
        ∑ l ∈ R a, (bareContacts G H l - 1)) +
      (∑ a ∈ H.filter (fun v => spokes G H v = 7),
        bareContacts G (H \ H.filter (fun v => spokes G H v = 7)) a) ≤ 22 := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let L := lows H
  have hDPair' : D = {p,q} := by simpa [D,A] using hDPair
  have hSpD (v : Fin 67) (hv : v ∈ D) : spokes G H v ≤ 6 := by
    rw [hDPair'] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with hv | hv
    · subst v
      exact hp6
    · subst v
      exact hq6
  have hZero : (isolates G H).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hx8 := (mem_filter.mp hx).2
    have hxSp := hSp x hxH
    omega
  have hA11' : A.card = 11 := by simpa [A] using hA11
  have hDH : D ⊆ H := sdiff_subset
  have hDCard : D.card = 2 := by
    rw [hDPair']
    simp [hpq]
  have hRows (a : Fin 67) (ha : a ∈ A) :
      ∃ R : Finset (Fin 67), R ⊆ L.filter (Bare G a) ∧ R.card = 5 ∧
        (∑ l ∈ R, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    have haH := (mem_filter.mp ha).1
    have ha7 := (mem_filter.mp ha).2
    obtain ⟨J,hJ,hJ11,haJ,hJ6,hR5,hKeep,_,_⟩ :=
      rank_eleven_eleven_a_seven_spoke_terminal ctx hH hAlpha hZero haH
        (hGrade a haH) ha7 hGrade
    let R := bareRetainedLows G H J a
    have hRcard : R.card = 5 := by simpa [R,bareRetainedLows,bareContacts] using hR5
    have hRSub : R ⊆ L.filter (Bare G a) := by
      intro x hx
      obtain ⟨hxLow,hxa⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hxLow).2⟩,hxa⟩
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
    have hCap := bare_terminal_remaining_excess_cap hJ haH haJ
      (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
      (fun x hx => ctx.spokesCap x (mem_inter.mp hx).2) (floor := 74) hFloor
    let T := (J ∩ H).filter (fun x => x ∈ D)
    have hDefLower : 6 + T.card ≤ ∑ x ∈ J ∩ H, (8 - spokes G H x) := by
      have hPoint (x : Fin 67) (hx : x ∈ J ∩ H) :
          (1 : ℕ) + (if x ∈ D then 1 else 0) ≤ 8 - spokes G H x := by
        have hxH := (mem_inter.mp hx).2
        by_cases hxD : x ∈ D
        · have hxSp : spokes G H x ≤ 6 := hSpD x hxD
          simp [hxD]
          omega
        · have hxA : x ∈ A := by
            by_contra hn
            exact hxD (mem_sdiff.mpr ⟨hxH,hn⟩)
          simp [hxD,(mem_filter.mp hxA).2]
      have hSum := sum_le_sum hPoint
      have hCount : (∑ x ∈ J ∩ H, (1 + if x ∈ D then (1 : ℕ) else 0)) = 6 + T.card := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
        have hEq : (∑ x ∈ J ∩ H, if x ∈ D then (1 : ℕ) else 0) = T.card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [hEq,hJ6]
      omega
    have hCap' : T.card +
        (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
        bareRemainingExcess G H J a ≤ 2 := by
      change 74 + R.card + (∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x)) +
          (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
          bareRemainingExcess G H J a ≤ 5 * J.card + (J ∩ H).card + 2 * H.card at hCap
      have hDef' : 6 + T.card ≤
          ∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x) := by
        simpa [spokes,lows] using hDefLower
      rw [hJ11,hJ6,hH,hRcard] at hCap
      omega
    have hRetBound := sum_bareContacts_retained_le_shortage_add_remaining_excess
      (M := H) (m := a) hJ (Subset.rfl : H ⊆ H)
    rw [sum_bareContacts_comm] at hRetBound
    change (∑ x ∈ R, bareContacts G (H.erase a) x) ≤ _ at hRetBound
    have hEq (x : Fin 67) (hx : x ∈ R) :
        bareContacts G H x - 1 = bareContacts G (H.erase a) x := by
      have hxa := (mem_filter.mp hx).2
      have hax : Bare G a x := hxa
      have hxa' : Bare G x a := by
        refine ⟨hax.1.symm,?_⟩
        intro hc
        exact hax.2 ⟨hc.choose,hc.choose_spec.2,hc.choose_spec.1⟩
      have hain : a ∈ H.filter (Bare G x) := mem_filter.mpr ⟨haH,hxa'⟩
      have he : (H.erase a).filter (Bare G x) = (H.filter (Bare G x)).erase a := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      change (H.filter (Bare G x)).card - 1 = ((H.erase a).filter (Bare G x)).card
      rw [he,card_erase_of_mem hain]
    have hCostEq : (∑ x ∈ R, (bareContacts G H x - 1)) =
        ∑ x ∈ R, bareContacts G (H.erase a) x := sum_congr rfl hEq
    have hCost : (∑ x ∈ R, (bareContacts G H x - 1)) ≤
        (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
          bareRemainingExcess G H J a := by rw [hCostEq]; exact hRetBound
    have hDSelected : bareContacts G D a ≤ T.card := by
      have hSub : D.filter (Bare G a) ⊆ T := by
        intro x hx
        have hxD := (mem_filter.mp hx).1
        have hxH := hDH hxD
        have hxJ : x ∈ J := hKeep (mem_filter.mpr ⟨hxH,(mem_filter.mp hx).2⟩)
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxD⟩
      have hc := card_le_card hSub
      change bareContacts G D a ≤ T.card at hc
      exact hc
    have hFinal : (∑ x ∈ R, (bareContacts G H x - 1)) + bareContacts G D a ≤ 2 := by
      omega
    exact ⟨R,hRSub,hRcard,hFinal⟩
  let R := fun a => if ha : a ∈ A then Classical.choose (hRows a ha) else ∅
  have hSpec (a : Fin 67) (ha : a ∈ A) :
      R a ⊆ L.filter (Bare G a) ∧ (R a).card = 5 ∧
        (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    simpa only [R,dif_pos ha] using Classical.choose_spec (hRows a ha)
  have hRet : (∑ a ∈ A, (R a).card) = 55 := by
    rw [show (∑ a ∈ A, (R a).card) = ∑ _a ∈ A, (5 : ℕ) from
      sum_congr rfl (fun a ha => (hSpec a ha).2.1), sum_const, smul_eq_mul, hA11']
  have hCost := sum_le_sum (s := A)
    (f := fun a => (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a)
    (g := fun _ => (2 : ℕ)) (fun a ha => (hSpec a ha).2.2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hA11',sum_bareContacts_comm A D] at hCost
  have hSpecOut : ∀ a ∈ H.filter (fun v => spokes G H v = 7),
      R a ⊆ (lows H).filter (Bare G a) ∧ (R a).card = 5 ∧
        (∑ l ∈ R a, (bareContacts G H l - 1)) +
          bareContacts G (H \ H.filter (fun v => spokes G H v = 7)) a ≤ 2 := by
    intro a ha
    simpa [A,D,L] using hSpec a ha
  rw [← sum_bareContacts_comm A D] at hCost
  exact ⟨R,hSpecOut,by simpa [A,D] using hCost⟩

end Erdos151.Order67
