import Order67ThirteenHighElevenNineSixUniqueExceptionSpoke

/-! A low-spoke exception can serve only as many (9,6) hubs as its own
grade-nine bare row has high positions.  The local ten at every served hub
also pins down all of its selected high labels. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

/-- Exact high cardinality of an exceptional vertex's own grade-nine row. -/
theorem rank_eleven_exception_grade_nine_probe_cardinality
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q : Fin 67}
    (hq9 : bareDegree G q = 9) :
    (spokes G H q = 3 → (bareRow G q ∩ H).card = 6) ∧
    (spokes G H q = 4 → (bareRow G q ∩ H).card = 5) := by
  have hcut := (bare_row_cut (G := G) (H := H) q).1
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hcut
  constructor <;> intro hc <;> omega

/-- The own grade-nine probe of an exceptional vertex gives the sharp
incidence ceiling: six served hubs at c=3, five at c=4. -/
theorem rank_eleven_exception_served_hubs_probe_bound
    {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)} {q : Fin 67}
    (hq9 : bareDegree G q = 9)
    (hP : P ⊆ bareRow G q ∩ H) :
    (spokes G H q = 3 → P.card ≤ 6) ∧
    (spokes G H q = 4 → P.card ≤ 5) := by
  have hcut := (bare_row_cut (G := G) (H := H) q).1
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hcut
  have hcard : P.card ≤ (bareRow G q ∩ H).card := card_le_card hP
  constructor <;> intro hc <;> omega

/-- The selected labels in the local ten of a served (9,6) hub: if its
exception is c=3, every other selected high is c=6; if it is c=4, every
other selected high has c≥5. -/
theorem rank_eleven_exception_served_hub_ten_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H)
    (hqSp : spokes G H q = 3 ∨ spokes G H q = 4) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementStep G (bareRow G p) J ∧
      (J ∩ H).card = 5 ∧ bareRow G p ∩ H ⊆ J ∧ q ∈ J ∧
      (∀ x ∈ J ∩ H, x ≠ q →
        (spokes G H q = 3 → spokes G H x = 6) ∧
        (spokes G H q = 4 → 5 ≤ spokes G H x)) ∧
      (spokes G H q = 4 →
        ((J ∩ H).filter (fun x => spokes G H x = 5)).card ≤ 1) ∧
      (spokes G H q = 3 →
        ((J ∩ H).filter (fun x => spokes G H x = 6)).card = 4) ∧
      (spokes G H q = 4 →
        3 ≤ ((J ∩ H).filter (fun x => spokes G H x = 6)).card) := by
  have hGradeCap : ∀ x ∈ H, bareDegree G x ≤ 9 := fun x hx => (hGrade x hx).le
  obtain ⟨J,hJ,hLoc,hStep,hWidth,hOld,_,_,hDef⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor
      c hH hAlpha hSp hGradeCap hp (hGrade p hp) hp6
  have hqJ : q ∈ J := hOld hq
  have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,(mem_inter.mp hq).2⟩
  have hqCost3 : spokes G H q = 3 → 6 - spokes G H q = 3 := by omega
  have hqCost4 : spokes G H q = 4 → 6 - spokes G H q = 2 := by omega
  have hPairCost (x : Fin 67) (hx : x ∈ J ∩ H) (hne : x ≠ q) :
      (6 - spokes G H q) + (6 - spokes G H x) ≤ 3 := by
    have hsub : ({q,x} : Finset (Fin 67)) ⊆ J ∩ H := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hqJH
      · exact hx
    have hsum := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun z => 6 - spokes G H z) (fun _ _ _ => Nat.zero_le _)
    have hpair : (∑ z ∈ ({q,x} : Finset (Fin 67)), (6 - spokes G H z)) =
        (6 - spokes G H q) + (6 - spokes G H x) := by
      rw [sum_pair (Ne.symm hne)]
    rw [hpair] at hsum
    omega
  refine ⟨J,hJ,hLoc,hStep,hWidth,hOld,hqJ,?_,?_,?_,?_⟩
  intro x hx hne
  constructor
  · intro hq3
    have hcost := hPairCost x hx hne
    have hqcost := hqCost3 hq3
    have hxCap := hSp x (mem_inter.mp hx).2
    omega
  · intro hq4
    have hcost := hPairCost x hx hne
    have hqcost := hqCost4 hq4
    have hxCap := hSp x (mem_inter.mp hx).2
    omega
  · intro hq4
    let S := J ∩ H
    let T := S.filter (fun x => spokes G H x = 5)
    have hqNotT : q ∉ T := by
      simp [T,S,hq4]
    have hTsub : T ⊆ S.erase q := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => hqNotT (he ▸ hx), (mem_filter.mp hx).1⟩
    have hRest : (∑ x ∈ S.erase q, (6 - spokes G H x)) ≤ 1 := by
      have hsplit := sum_erase_add S (fun x => 6 - spokes G H x) hqJH
      have hqcost := hqCost4 hq4
      change (∑ x ∈ S, (6 - spokes G H x)) ≤ 3 at hDef
      rw [← hsplit] at hDef
      change (∑ x ∈ S.erase q, (6 - spokes G H x)) ≤ 1
      omega
    have hTsum : (∑ x ∈ T, (6 - spokes G H x)) = T.card := by
      calc
        _ = ∑ x ∈ T, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          simp [(mem_filter.mp hx).2]
        _ = T.card := by simp
    have hTle := sum_le_sum_of_subset_of_nonneg hTsub
      (f := fun x => 6 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
    rw [hTsum] at hTle
    have hTcard : T.card ≤ 1 := by omega
    simpa [T,S] using hTcard
  · intro hq3
    let S := J ∩ H
    have hqS : q ∈ S := hqJH
    have hT : S.filter (fun x => spokes G H x = 6) = S.erase q := by
      ext x
      constructor
      · intro hx
        have hxS := (mem_filter.mp hx).1
        have hx6 := (mem_filter.mp hx).2
        have hxne : x ≠ q := by
          intro he
          subst x
          omega
        exact mem_erase.mpr ⟨hxne,hxS⟩
      · intro hx
        have hxS := (mem_erase.mp hx).2
        have hxne := (mem_erase.mp hx).1
        have hcost := hPairCost x hxS hxne
        have hqcost := hqCost3 hq3
        have hxcap := hSp x (mem_inter.mp hxS).2
        have hx6 : spokes G H x = 6 := by omega
        exact mem_filter.mpr ⟨hxS,hx6⟩
    rw [hT,card_erase_of_mem hqS,hWidth]
  · intro hq4
    let S := J ∩ H
    let T := S.erase q
    have hqS : q ∈ S := hqJH
    have hTcard : T.card = 4 := by
      change (S.erase q).card = 4
      rw [card_erase_of_mem hqS,hWidth]
    have hT5 : T.filter (fun x => spokes G H x = 5) ⊆
        S.filter (fun x => spokes G H x = 5) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
    have hRest : (∑ x ∈ T, (6 - spokes G H x)) ≤ 1 := by
      have hsplit := sum_erase_add S (fun x => 6 - spokes G H x) hqS
      have hqcost := hqCost4 hq4
      change (∑ x ∈ S, (6 - spokes G H x)) ≤ 3 at hDef
      have htotal :
          (∑ x ∈ T, (6 - spokes G H x)) + (6 - spokes G H q) ≤ 3 := by
        calc
          _ = ∑ x ∈ S, (6 - spokes G H x) := by simpa [T] using hsplit
          _ ≤ 3 := hDef
      omega
    have hT5sum :
        (∑ x ∈ T.filter (fun x => spokes G H x = 5), (6 - spokes G H x)) =
          (T.filter (fun x => spokes G H x = 5)).card := by
      calc
        _ = ∑ x ∈ T.filter (fun x => spokes G H x = 5), (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          simp [(mem_filter.mp hx).2]
        _ = _ := by simp
    have hT5sub : T.filter (fun x => spokes G H x = 5) ⊆ T := filter_subset _ _
    have hT5le := sum_le_sum_of_subset_of_nonneg
      (s := T.filter (fun x => spokes G H x = 5)) (t := T)
      (f := fun x => 6 - spokes G H x) hT5sub (fun _ _ _ => Nat.zero_le _)
    rw [hT5sum] at hT5le
    have hT5card : (T.filter (fun x => spokes G H x = 5)).card ≤ 1 := by omega
    have hDichotomy (x : Fin 67) (hx : x ∈ T) :
        spokes G H x = 5 ∨ spokes G H x = 6 := by
      have hxS := (mem_erase.mp hx).2
      have hxne := (mem_erase.mp hx).1
      have hcost := hPairCost x hxS hxne
      have hqcost := hqCost4 hq4
      have hxcap := hSp x (mem_inter.mp hxS).2
      omega
    have hComp : T.filter (fun x => ¬ spokes G H x = 5) =
        T.filter (fun x => spokes G H x = 6) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, hnot5⟩
        rcases hDichotomy x hx with h5 | h6
        · exact False.elim (hnot5 h5)
        · exact ⟨hx,h6⟩
      · rintro ⟨hx,hx6⟩
        exact ⟨hx, fun h5 => by omega⟩
    have hsplit := card_filter_add_card_filter_not (s := T)
      (fun x => spokes G H x = 5)
    rw [hComp] at hsplit
    have hSixSubset : T.filter (fun x => spokes G H x = 6) ⊆
        S.filter (fun x => spokes G H x = 6) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
    have hSixCard := card_le_card hSixSubset
    have hT6lower : 3 ≤ (T.filter (fun x => spokes G H x = 6)).card := by omega
    exact hT6lower.trans hSixCard

/-- Old high neighbors of a served hub inherit the sharpened terminal
profile.  In particular a c=3 exception leaves two other (9,6) hubs; a c=4
exception leaves at least one. -/
theorem rank_eleven_exception_served_hub_old_neighbor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H)
    (hqSp : spokes G H q = 3 ∨ spokes G H q = 4) :
    (spokes G H q = 3 →
      ∀ x ∈ bareRow G p ∩ H, x ≠ q → spokes G H x = 6) ∧
    (spokes G H q = 4 →
      (∀ x ∈ bareRow G p ∩ H, x ≠ q → 5 ≤ spokes G H x) ∧
      ∃ x ∈ bareRow G p ∩ H, x ≠ q ∧ spokes G H x = 6) := by
  obtain ⟨J,hJ,hLoc,hStep,hWidth,hOld,hqJ,hEach,hFive⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hp hp6 hq hqSp
  constructor
  · intro hq3 x hx hne
    have hxJH : x ∈ J ∩ H := mem_inter.mpr ⟨hOld hx,(mem_inter.mp hx).2⟩
    exact (hEach x hxJH hne).1 hq3
  · intro hq4
    have hRowCard : (bareRow G p ∩ H).card = 3 := by
      have hcut := (bare_row_cut (G := G) (H := H) p).1
      change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hcut
      have hpgrade := hGrade p hp
      omega
    have hqRow : q ∈ bareRow G p ∩ H := hq
    have hNoFourteen :
        ∀ x ∈ bareRow G p ∩ H, x ≠ q → 5 ≤ spokes G H x := by
      intro x hx hne
      have hxJH : x ∈ J ∩ H := mem_inter.mpr ⟨hOld hx,(mem_inter.mp hx).2⟩
      exact (hEach x hxJH hne).2 hq4
    refine ⟨hNoFourteen, ?_⟩
    by_contra hNone
    have hNoSix (x : Fin 67) (hx : x ∈ (bareRow G p ∩ H).erase q) :
        spokes G H x ≠ 6 := by
      intro hx6
      apply hNone
      exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1,hx6⟩
    have hAllFive (x : Fin 67) (hx : x ∈ (bareRow G p ∩ H).erase q) :
        spokes G H x = 5 := by
      have hxrow := (mem_erase.mp hx).2
      have hxne := (mem_erase.mp hx).1
      have hxlow := hNoFourteen x hxrow hxne
      have hxcap := hSp x (mem_inter.mp hxrow).2
      have hxnot6 := hNoSix x hx
      omega
    have hSub : (bareRow G p ∩ H).erase q ⊆
        (J ∩ H).filter (fun x => spokes G H x = 5) := by
      intro x hx
      have hxrow := (mem_erase.mp hx).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hOld hxrow,(mem_inter.mp hxrow).2⟩,
        hAllFive x hx⟩
    have hTcard : ((bareRow G p ∩ H).erase q).card = 2 := by
      rw [card_erase_of_mem hqRow,hRowCard]
    have hTle := card_le_card hSub
    have hFives := hFive.1 hq4
    omega

/-- Pack the unique exception and its consequences on the other two old high
neighbors of any all-grade-nine six-spoke hub. -/
theorem rank_eleven_all_grade_nine_nine_six_hub_exception_structure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6) :
    ∃ q ∈ bareRow G p ∩ H, (spokes G H q = 3 ∨ spokes G H q = 4) ∧
      (∀ x ∈ bareRow G p ∩ H, x ≠ q → 5 ≤ spokes G H x) ∧
      (spokes G H q = 3 →
        ∀ x ∈ bareRow G p ∩ H, x ≠ q → spokes G H x = 6) ∧
      (spokes G H q = 4 →
        ∃ x ∈ bareRow G p ∩ H, x ≠ q ∧ spokes G H x = 6) := by
  obtain ⟨q,hq,hCase,hOthers⟩ :=
    rank_eleven_all_grade_nine_nine_six_exception_neighbor_profile
      c hH hAlpha hSp hGrade hp hp6
  have hOld := rank_eleven_exception_served_hub_old_neighbor_profile
    c hH hAlpha hSp hGrade hp hp6 hq hCase
  refine ⟨q,hq,hCase,hOthers,?_,?_⟩
  · exact hOld.1
  · intro hq4
    exact (hOld.2 hq4).2

#print axioms rank_eleven_exception_served_hubs_probe_bound
#print axioms rank_eleven_exception_grade_nine_probe_cardinality
#print axioms rank_eleven_exception_served_hub_ten_profile
#print axioms rank_eleven_exception_served_hub_old_neighbor_profile
#print axioms rank_eleven_all_grade_nine_nine_six_hub_exception_structure

end Erdos151.Order67
