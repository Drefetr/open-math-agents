import Order67ThirteenHighTwelveElevenAWeightedLows
import Order67ThirteenHighThirteenQEmpty
import Order67ThirteenHighElevenNoEightAllGradeNineElevenAGenericTerminal

/-! The two six-spoke highs are nonadjacent bare and have at least five common bare lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)

theorem eleven_a_flip_bare {G : SimpleGraph (Fin 67)} {x y : Fin 67} :
    Bare G x y → Bare G y x := by
  intro h
  refine ⟨h.1.symm,?_⟩
  intro hc
  exact h.2 ⟨hc.choose,hc.choose_spec.2,hc.choose_spec.1⟩

open Classical in
theorem rank_eleven_all_grade_nine_eleven_a_low_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q) (hp6 : spokes G H p = 6) (hq6 : spokes G H q = 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11)
    (hDPair : H \ H.filter (fun v => spokes G H v = 7) = {p, q}) :
    ¬ Bare G p q ∧
    5 ≤ (((lows H).filter (Bare G p)) ∩ ((lows H).filter (Bare G q))).card ∧
    ∀ l ∈ lows H, Bare G p l ∨ Bare G q l → 4 ≤ bareContacts G H l := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let L := lows H
  change A.card = 11 at hA11
  change D = {p, q} at hDPair
  have hZero : (isolates G H).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hx8 := (mem_filter.mp hx).2
    have hCap := hSp x hxH
    omega
  have hAH : A ⊆ H := filter_subset _ _
  have hDH : D ⊆ H := sdiff_subset
  have hAD : Disjoint A D := disjoint_left.mpr fun v ha hd => (mem_sdiff.mp hd).2 ha
  have hUnion : A ∪ D = H := union_sdiff_of_subset hAH
  have hL54 : L.card = 54 := by simp [L, lows, card_sdiff_of_subset (subset_univ H), hH]
  have hD2 : D.card = 2 := by rw [hDPair, card_pair hpq]
  have hL5 (l : Fin 67) (hl : l ∈ L) : bareContacts G H l ≤ 5 :=
    (card_le_card (filter_subset_filter _ (subset_univ H))).trans (ctx.lowGrade l (mem_sdiff.mp hl).2)
  have hD6 (v : Fin 67) (hv : v ∈ D) : spokes G H v = 6 := by
    rw [hDPair] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with e | e <;> simp [e, hp6, hq6]
  have hD3 (v : Fin 67) (hv : v ∈ D) : bareContacts G H v = 3 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2, hB v (hDH hv), hD6 v hv] at h
    omega
  have hDInc : (∑ l ∈ L, bareContacts G D l) = 12 := by
    rw [sum_bareContacts_comm L D]
    change (∑ v ∈ D, spokes G H v) = 12
    rw [show (∑ v ∈ D, spokes G H v) = ∑ _v ∈ D, (6 : ℕ) from sum_congr rfl hD6, sum_const, smul_eq_mul, hD2]
  have hInc : (∑ l ∈ L, bareContacts G H l) = 89 := by
    rw [sum_bareContacts_comm L H]
    change (∑ v ∈ H, spokes G H v) = 89
    have he := sum_sdiff (f := spokes G H) hAH
    have h1 : (∑ v ∈ A, spokes G H v) = 77 := by
      rw [show (∑ v ∈ A, spokes G H v) = ∑ _v ∈ A, (7 : ℕ) from
        sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, hA11]
    have h2 : (∑ v ∈ D, spokes G H v) = 12 := by rwa [sum_bareContacts_comm L D] at hDInc
    change (∑ v ∈ D, spokes G H v) + _ = _ at he
    omega
  have hRows (a : Fin 67) (ha : a ∈ A) : ∃ R : Finset (Fin 67), R ⊆ L.filter (Bare G a) ∧ R.card = 5 ∧
      (∑ l ∈ R, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    have haH : a ∈ H := (mem_filter.mp ha).1
    have ha7 : spokes G H a = 7 := (mem_filter.mp ha).2
    obtain ⟨J,hJ,hJ11,haJ,hJ6,hR5,hKeep,_,_⟩ :=
      rank_eleven_eleven_a_seven_spoke_terminal ctx hH hAlpha hZero haH (hB a haH) ha7 hB
    let R := bareRetainedLows G H J a
    have hRSub : R ⊆ L.filter (Bare G a) := by
      intro x hx
      obtain ⟨hxLow,hxa⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hxLow).2⟩,hxa⟩
    have hRcard : R.card = 5 := by
      simpa [R,bareRetainedLows,bareContacts] using hR5
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
    have hCap := bare_terminal_remaining_excess_cap hJ haH haJ
      (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
      (fun x hx => ctx.spokesCap x (mem_inter.mp hx).2) (floor := 74) hFloor
    let T := (J ∩ H).filter (fun x => x ∈ D)
    have hDef : (∑ x ∈ J ∩ H, (8 - spokes G H x)) = 6 + T.card := by
      have hPoint (x : Fin 67) (hx : x ∈ J ∩ H) :
          8 - spokes G H x = 1 + if x ∈ D then 1 else 0 := by
        have hxH := (mem_inter.mp hx).2
        by_cases hxD : x ∈ D
        · have hxSp : spokes G H x = 6 := hD6 x hxD
          simp [hxD,hxSp]
        · have hxA : x ∈ A := by
            by_contra hn
            exact hxD (mem_sdiff.mpr ⟨hxH,hn⟩)
          simp [hxD, (mem_filter.mp hxA).2]
      calc
        _ = ∑ x ∈ J ∩ H, (1 + if x ∈ D then 1 else 0) := sum_congr rfl hPoint
        _ = (J ∩ H).card + T.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          rw [show (∑ x ∈ J ∩ H, if x ∈ D then (1 : ℕ) else 0) = T.card by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          ]
        _ = 6 + T.card := by rw [hJ6]
    have hCap' : T.card +
        (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
        bareRemainingExcess G H J a ≤ 2 := by
      change 74 + R.card + (∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x)) +
          (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
          bareRemainingExcess G H J a ≤ 5 * J.card + (J ∩ H).card + 2 * H.card at hCap
      have hDef' : (∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x)) = 6 + T.card := by
        simpa [spokes] using hDef
      rw [hJ11,hJ6,hH,hRcard,hDef'] at hCap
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
        intro hCommon
        exact hax.2 ⟨hCommon.choose, hCommon.choose_spec.2, hCommon.choose_spec.1⟩
      have hain : a ∈ H.filter (Bare G x) := mem_filter.mpr ⟨haH,hxa'⟩
      have he : (H.erase a).filter (Bare G x) = (H.filter (Bare G x)).erase a := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      change (H.filter (Bare G x)).card - 1 = ((H.erase a).filter (Bare G x)).card
      rw [he,card_erase_of_mem hain]
    have hCostEq : (∑ x ∈ R, (bareContacts G H x - 1)) =
        ∑ x ∈ R, bareContacts G (H.erase a) x := by
      exact sum_congr rfl hEq
    have hCost : (∑ x ∈ R, (bareContacts G H x - 1)) ≤
        (∑ j ∈ (H \ J).erase a, (2 - bareContacts G (J ∩ H) j)) +
          bareRemainingExcess G H J a := by rw [hCostEq]; exact hRetBound
    have hDSelected : bareContacts G D a ≤ T.card := by
      have hSub : D.filter (Bare G a) ⊆ T := by
        intro x hx
        have hxD := (mem_filter.mp hx).1
        have hxH := hDH hxD
        have hxJ : x ∈ J := hKeep (mem_filter.mpr ⟨hDH hxD,(mem_filter.mp hx).2⟩)
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxD⟩
      have hc := card_le_card hSub
      change bareContacts G D a ≤ T.card at hc
      exact hc
    have hCostFinal : (∑ x ∈ R, (bareContacts G H x - 1)) + bareContacts G D a ≤ 2 := by
      have := hCap'
      omega
    exact ⟨R,hRSub,hR5,hCostFinal⟩
  let R := fun a => if ha : a ∈ A then Classical.choose (hRows a ha) else ∅
  have hSpec (a : Fin 67) (ha : a ∈ A) : R a ⊆ L.filter (Bare G a) ∧ (R a).card = 5 ∧
      (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a ≤ 2 := by
    simpa only [R, dif_pos ha] using Classical.choose_spec (hRows a ha)
  have hRet : (∑ a ∈ A, (R a).card) = 55 := by
    rw [show (∑ a ∈ A, (R a).card) = ∑ _a ∈ A, (5 : ℕ) from
      sum_congr rfl (fun a ha => (hSpec a ha).2.1), sum_const, smul_eq_mul, hA11]
  have hCost := sum_le_sum (s := A) (f := fun a => (∑ l ∈ R a, (bareContacts G H l - 1)) + bareContacts G D a)
    (g := fun _ => (2 : ℕ)) (fun a ha => (hSpec a ha).2.2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, hA11, sum_bareContacts_comm A D] at hCost
  have hCross (v : Fin 67) (hv : v ∈ D) : bareContacts G A v + bareContacts G D v = 3 := by
    have h := bareContacts_union_disjoint (G := G) hAD v
    rw [hUnion, hD3 v hv] at h
    exact h.symm
  have hSmallD (v : Fin 67) (hv : v ∈ D) : bareContacts G D v ≤ 1 := by
    have hs : D.filter (Bare G v) ⊆ D.erase v := fun x hx =>
      mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm, (mem_filter.mp hx).1⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hv, hD2] at h
    exact h
  have hWeighted := eleven_a_weighted_low_pool R hAH hDH hAD hL54 hL5 (fun a ha => (hSpec a ha).1) hInc hDInc hRet
  have hNo : ¬ Bare G p q := by
    intro hBare
    have ht (l : Fin 67) (_ : l ∈ L) : bareContacts G D l ≤ 1 := by
      by_cases hlp : Bare G l p
      · have hnq : ¬ Bare G l q := fun h => hBare.2 ⟨l, hlp.1, h.1⟩
        unfold bareContacts
        rw [hDPair, filter_insert, if_pos hlp, filter_singleton, if_neg hnq]
        simp
      · unfold bareContacts
        rw [hDPair, filter_insert, if_neg hlp]
        exact (card_filter_le _ _).trans (card_singleton _).le
    have hCross4 : 4 ≤ ∑ v ∈ D, bareContacts G A v := by
      have hh := sum_le_sum (s := D) (f := fun _ => (2 : ℕ)) (g := bareContacts G A) (fun v hv => by
        have h := hCross v hv
        have hc := hSmallD v hv
        omega)
      rwa [sum_const, smul_eq_mul, hD2] at hh
    exact hWeighted.1 ht (by omega)
  have hDZero (v : Fin 67) (hv : v ∈ D) : bareContacts G D v = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx h
    rw [hDPair] at hv hx
    simp only [mem_insert, mem_singleton] at hv hx
    rcases hv with hv | hv <;> rcases hx with hx | hx
    · exact h.1.ne (hv.trans hx.symm)
    · exact hNo (hv ▸ hx ▸ h)
    · exact hNo (eleven_a_flip_bare (hv ▸ hx ▸ h))
    · exact h.1.ne (hv.trans hx.symm)
  have hCross6 : (∑ v ∈ D, bareContacts G A v) = 6 := by
    rw [show (∑ v ∈ D, bareContacts G A v) = ∑ _v ∈ D, (3 : ℕ) from sum_congr rfl (by
      intro v hv
      have h := hCross v hv
      rw [hDZero v hv, add_zero] at h
      exact h), sum_const, smul_eq_mul, hD2]
  obtain ⟨hPool, hDeg⟩ := hWeighted.2 (by omega)
  have hpD : p ∈ D := hDPair.symm ▸ mem_insert_self _ _
  have hqD : q ∈ D := hDPair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hPos (l : Fin 67) (hl : Bare G p l ∨ Bare G q l) : 0 < bareContacts G D l := by
    apply card_pos.mpr
    exact hl.elim (fun h => ⟨p, mem_filter.mpr ⟨hpD, eleven_a_flip_bare h⟩⟩)
      (fun h => ⟨q, mem_filter.mpr ⟨hqD, eleven_a_flip_bare h⟩⟩)
  refine ⟨hNo, ?_, fun l hl h => hDeg l hl (hPos l h)⟩
  let Lp := L.filter (Bare G p)
  let Lq := L.filter (Bare G q)
  have hSub : Lp ∪ Lq ⊆ L.filter (fun l => 0 < bareContacts G D l) := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1, hPos l (Or.inl (mem_filter.mp hl).2)⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1, hPos l (Or.inr (mem_filter.mp hl).2)⟩
  have hCard := card_union_add_card_inter Lp Lq
  have hSmall := (card_le_card hSub).trans hPool
  change Lp.card = 6 at hp6
  change Lq.card = 6 at hq6
  change 5 ≤ (Lp ∩ Lq).card
  omega

#print axioms rank_eleven_all_grade_nine_eleven_a_low_profile
end Erdos151.Order67
