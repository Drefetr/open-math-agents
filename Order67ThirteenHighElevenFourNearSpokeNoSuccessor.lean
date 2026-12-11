import Order67ThirteenHighElevenFourNearSpokeRows
import Order67ThirteenHighElevenFourRaw
import Order67ThirteenHighElevenIsolatedBudget
import Order67OrdinaryEnlargement

/-! No ordinary one-step 11-set successor of the bare ten-neighborhood of p. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_four_near_spoke_no_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    {T : Finset (Fin 67)} (hTcard : T.card = 6) (hTsub : T ⊆ H)
    (hTbare : ∀ x ∈ T, Bare G p x)
    (hTall : ∀ x ∈ H, Bare G p x → x ∈ T)
    (hTspokes : ∀ x ∈ T, spokes G H x ≤ 6)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K)
    (hStep : OrdinaryEnlargementStep G (bareRow G p) K) : False := by
  let A := bareRow G p
  let S := K ∩ H
  let U := isolates G H
  let t := S.card
  let k := (K ∩ U).card
  have hAcard : A.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hKcard : K.card = 11 := by rw [hStep.size,hAcard]
  have hLost : (A \ K).card ≤ 1 := hStep.lost
  have hGain : (K \ A).card ≤ 2 := by
    have h := card_sdiff_add_card_inter K A
    rw [hKcard] at h
    have hInt : (K ∩ A).card ≥ 9 := by
      have hh := card_sdiff_add_card_inter A K
      rw [inter_comm] at hh
      omega
    omega
  have hTintoA : T ⊆ A ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨by simpa [A,bareRow] using hTbare x hx,hTsub hx⟩
  have hAHcard : (A ∩ H).card = 6 := by
    have hCut := ManyHigh.bare_row_cut (G := G) (H := H) p
    have hEq := hCut.1
    rw [hp10,hp4] at hEq
    change (A ∩ H).card + 4 = 10 at hEq
    omega
  have hTeq : T = A ∩ H := eq_of_subset_of_card_le hTintoA (by rw [hTcard,hAHcard])
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hAiso : A ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxU := (mem_inter.mp hx).2
    have hxA := (mem_inter.mp hx).1
    have hpAdj := (mem_filter.mp hxA).2.1
    exact hIso x hxU p hpH hpAdj.symm
  have hTkeep : 5 ≤ (T ∩ K).card := by
    have hLostT : (T \ K).card ≤ 1 := by
      have hTA : T ⊆ A := fun x hx => (mem_inter.mp (hTintoA hx)).1
      have hsub : T \ K ⊆ A \ K := sdiff_subset_sdiff_left _ hTA
      exact (card_le_card hsub).trans hLost
    have h := card_sdiff_add_card_inter T K
    omega
  have htLower : 5 ≤ t := by
    have hsub : T ∩ K ⊆ K ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).2,hTsub (mem_inter.mp hx).1⟩
    exact hTkeep.trans (card_le_card hsub)
  have htUpper : t ≤ 8 := by
    have hsub : K ∩ H ⊆ (A ∩ H) ∪ (K \ A) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA,(mem_inter.mp hx).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,hxA⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have hh : t ≤ (A ∩ H).card + (K \ A).card := by simpa [t] using h
    omega
  have hKiso : k ≤ 2 := by
    have hsub : K ∩ U ⊆ K \ A := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).1,?_⟩
      intro hxA
      have : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,(mem_inter.mp hx).2⟩
      rw [hAiso] at this
      exact notMem_empty _ this
    exact (card_le_card hsub).trans hGain
  have hpNotK : p ∉ K := by
    intro hpK
    have hSub : A ⊆ A \ K := by
      intro x hxA
      refine mem_sdiff.mpr ⟨hxA,?_⟩
      intro hxK
      exact hK hpK hxK (by intro hEq; exact (mem_filter.mp hxA).2.1.ne hEq)
        ((mem_filter.mp hxA).2.1)
    have h := card_le_card hSub
    rw [hAcard] at h
    omega
  have hpContacts : 9 ≤ bareContacts G K p := by
    have hInt : 9 ≤ (A ∩ K).card := by
      have h := card_sdiff_add_card_inter A K
      omega
    have hEq : bareContacts G K p = (A ∩ K).card := by
      have hh : K.filter (Bare G p) = K ∩ A := by
        ext x
        simp [A,bareRow,inter_comm]
      change (K.filter (Bare G p)).card = (A ∩ K).card
      rw [hh]
      simp [inter_comm]
    omega
  have hpHighContacts : bareContacts G (K ∩ H) p ≤ 6 := by
    have hsub : (K ∩ H).filter (Bare G p) ⊆ H.filter (Bare G p) :=
      filter_subset_filter _ inter_subset_right
    have hh := card_le_card hsub
    change bareContacts G (K ∩ H) p ≤ bareContacts G H p at hh
    have hCut := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hp10,hp4] at hCut
    omega
  have hpLowRet : 3 ≤ bareContacts G (K \ H) p := by
    have hPart := bareContacts_partition (G := G) (I := K) (H := H) p
    omega
  have hLocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hKcard.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G K :=
    effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal hKcard
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hK
    (mem_sdiff.mpr ⟨hpH,hpNotK⟩)
  have hDelta : sevenDeficit G H K ≤ 3 * k - 4 := by
    change effective G K + bareContacts G (K \ H) p + sevenDeficit G H K +
      2 * U.card ≤ 5 * K.card + 26 + 3 * k + (if p ∈ U then 2 else 0) at hMarked
    have hpU : p ∉ U := by
      intro hpU
      have hp8 := (mem_filter.mp hpU).2
      omega
    rw [hKcard,show U.card=4 from hMany,if_neg hpU] at hMarked
    omega
  have hDelta2 : sevenDeficit G H K ≤ 2 := by omega
  have hGrade (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 8 + (7 - spokes G H x) + (if x ∈ U then 1 else 0) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 := rank_eleven_four_eights_grade_eight c hH hAlpha hMany hxU
      rw [hx8]
      change x ∈ isolates G H at hxU
      have hc8 := (mem_filter.mp hxU).2
      omega
    · have hx8 : spokes G H x ≠ 8 := by
        intro hh
        exact hxU (mem_filter.mpr ⟨hxH,hh⟩)
      have hc := c.spokesCap x hxH
      have hc7 : spokes G H x ≤ 7 := by omega
      have hn11 := rank_eleven_four_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
      have hb11 := (bare_degree_le_independence_number G x).trans_eq hAlpha
      have hb10 : bareDegree G x ≤ 10 := by omega
      by_cases hc7eq : spokes G H x = 7
      · have hb8 := rank_eleven_four_eights_seven_spoke_grade_le_eight
          c hH hAlpha hMany hxH hc7eq
        rw [if_neg hxU]
        omega
      · have hc6le : spokes G H x ≤ 6 := by omega
        by_cases hc6 : spokes G H x = 6
        · have hb10ne : bareDegree G x ≠ 10 := by
            intro hh
            have hcap := hTenCap x hxH hh
            omega
          have hb9 : bareDegree G x ≤ 9 := by omega
          rw [if_neg hxU]
          omega
        · have hc5 : spokes G H x ≤ 5 := by omega
          rw [if_neg hxU]
          omega
  have hRawUpper : (∑ x ∈ K, bareDegree G x) ≤ 55 + 3 * t + sevenDeficit G H K + k := by
    have hHigh := sum_le_sum hGrade
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hHigh
    have hSelectedU : (S.filter (fun x => x ∈ U)).card = k := by
      have hEq : S ∩ U = K ∩ U := by
        ext x
        simp only [mem_inter]
        dsimp [S]
        simp only [mem_inter]
        constructor
        · rintro ⟨⟨hxK,hxH⟩,hxU⟩
          exact ⟨hxK,hxU⟩
        · rintro ⟨hxK,hxU⟩
          exact ⟨⟨hxK,isolates_subset hxU⟩,hxU⟩
      have hEq' : S.filter (fun x => x ∈ U) = S ∩ U := by
        ext x
        simp [mem_inter]
      rw [hEq',hEq]
    have hUind : (∑ x ∈ S, if x ∈ U then 1 else 0) = k := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      simpa [hSelectedU,k]
    have hHigh' : (∑ x ∈ S, bareDegree G x) ≤ 8 * t + sevenDeficit G H K + k := by
      rw [hUind] at hHigh
      simpa [S,t,sevenDeficit,add_assoc,add_comm,add_left_comm,Nat.mul_comm] using hHigh
    have hLow := sum_le_sum (s := K \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLow
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : S ⊆ K)
    rw [show K \ S = K \ H by ext x; simp [S]] at hSum
    change (∑ x ∈ K \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
    have hCards := card_sdiff_add_card_inter K H
    change (K \ H).card + t = K.card at hCards
    omega
  have hExcess : 7 ≤ ∑ x ∈ univ \ K, (bareContacts G K x - 2) := by
    have h := single_le_sum (s := univ \ K) (f := fun x => bareContacts G K x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p,hpNotK⟩)
    have hpEx : 7 ≤ bareContacts G K p - 2 := by omega
    exact hpEx.trans h
  have hRawIdentity := bareDegree_sum_eq_effective_add_excess hK
  change (∑ x ∈ K, bareDegree G x) = effective G K + _ at hRawIdentity
  have hRawLower : 81 ≤ ∑ x ∈ K, bareDegree G x := by omega
  by_cases ht8 : t = 8
  · have hKeepT : T ⊆ K := by
      intro x hx
      by_contra hxK
      have hLostT : (T \ K).card > 0 := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxK⟩⟩
      have hTK : (T ∩ K).card ≤ 5 := by
        have h := card_sdiff_add_card_inter T K
        omega
      have hsub : S ⊆ (T ∩ K) ∪ (K \ A) := by
        intro y hy
        by_cases hyA : y ∈ A
        · have hyT : y ∈ T := by
            have hyH := (mem_inter.mp hy).2
            have hyBare : Bare G p y := (mem_filter.mp hyA).2
            exact hTall y hyH hyBare
          exact mem_union_left _ (mem_inter.mpr ⟨hyT,(mem_inter.mp hy).1⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,hyA⟩)
      have hh := (card_le_card hsub).trans (card_union_le _ _)
      have hSubGain : (K \ A).card ≤ 2 := hGain
      change t ≤ (T ∩ K).card + (K \ A).card at hh
      rw [ht8] at hh
      omega
    have hDelta6 : 6 ≤ sevenDeficit G H K := by
      have hsub : T ⊆ S := by
        intro x hx
        have hxK := hKeepT hx
        exact mem_inter.mpr ⟨hxK,hTsub hx⟩
      have h := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
        hsub (fun _ _ _ => Nat.zero_le _)
      have hTerm : (∑ x ∈ T, (1 : ℕ)) ≤ ∑ x ∈ T, (7 - spokes G H x) :=
        sum_le_sum (fun x hx => by have := hTspokes x hx; omega)
      have hConst : (∑ x ∈ T, (1 : ℕ)) = 6 := by simp [hTcard]
      change (∑ x ∈ T, (7 - spokes G H x)) ≤ sevenDeficit G H K at h
      omega
    omega
  · have ht7 : t ≤ 7 := by omega
    have hDeltaK : sevenDeficit G H K + k ≤ 4 := by omega
    omega

open Classical in
theorem rank_eleven_four_near_spoke_bare_ten_contradiction
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    {T : Finset (Fin 67)} (hTcard : T.card = 6) (hTsub : T ⊆ H)
    (hTbare : ∀ x ∈ T, Bare G p x)
    (hTall : ∀ x ∈ H, Bare G p x → x ∈ T)
    (hTspokes : ∀ x ∈ T, spokes G H x ≤ 6) : False := by
  let A := bareRow G p
  let U := isolates G H
  have hAcard : A.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hAHcard : (A ∩ H).card = 6 := by
    have hCut := ManyHigh.bare_row_cut (G := G) (H := H) p
    have hh := hCut.1
    rw [hp4,hp10] at hh
    change (A ∩ H).card + 4 = 10 at hh
    omega
  have hTintoA : T ⊆ A ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨by simpa [A,bareRow] using hTbare x hx,hTsub hx⟩
  have hTeq : T = A ∩ H := eq_of_subset_of_card_le hTintoA (by rw [hTcard,hAHcard])
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hAiso : A ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxU := (mem_inter.mp hx).2
    have hxA := (mem_inter.mp hx).1
    exact hIso x hxU p hpH ((mem_filter.mp hxA).2.1).symm
  have hpNotU : p ∉ U := by
    intro hpU
    exact (by omega : spokes G H p ≠ 8) (mem_filter.mp hpU).2
  have hpNotA : p ∉ A := by
    intro hpA
    exact (mem_filter.mp hpA).2.1.ne rfl
  have hLocal : OrdinaryLocal G A := by
    by_contra hNonlocal
    obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hAInd hNonlocal
    exact rank_eleven_four_near_spoke_no_successor c hH hAlpha hMany hTenCap
      hpH hp10 hp4 hTcard hTsub hTbare hTall hTspokes hK hStep
  have hFloor : 63 ≤ effective G A :=
    effective_floor_at_local_ten c.fourFree c.no14 hAInd hLocal hAcard
  have hLow : bareContacts G (A \ H) p = 4 := by
    have hPart := bareContacts_partition (G := G) (I := A) (H := H) p
    have hTotal : bareContacts G A p = 10 := by
      have hEq : A.filter (Bare G p) = A := by
        ext x
        constructor
        · intro hx
          exact (mem_filter.mp hx).1
        · intro hx
          exact mem_filter.mpr ⟨hx,(mem_filter.mp hx).2⟩
      change (A.filter (Bare G p)).card = 10
      rw [hEq,hAcard]
    have hHigh : bareContacts G (A ∩ H) p = 6 := by
      have hEq : (A ∩ H).filter (Bare G p) = A ∩ H := by
        ext x
        constructor
        · intro hx
          exact (mem_filter.mp hx).1
        · intro hx
          exact mem_filter.mpr ⟨hx,(mem_filter.mp (mem_inter.mp hx).1).2⟩
      change ((A ∩ H).filter (Bare G p)).card = 6
      rw [hEq,hAHcard]
    omega
  have hDelta : 6 ≤ sevenDeficit G H A := by
    have hterm : ∀ x ∈ T, 1 ≤ 7 - spokes G H x := by
      intro x hx
      have := hTspokes x hx
      omega
    have hsum := sum_le_sum (fun x hx => hterm x hx)
    have hcard : (∑ x ∈ T, (1 : ℕ)) = 6 := by simp [hTcard]
    have hDef : (∑ x ∈ T, (7 - spokes G H x)) = sevenDeficit G H A := by
      change (∑ x ∈ T, (7 - spokes G H x)) =
        (∑ x ∈ A ∩ H, (7 - spokes G H x))
      rw [← hTeq]
    calc
      6 = (∑ x ∈ T, (1 : ℕ)) := hcard.symm
      _ ≤ ∑ x ∈ T, (7 - spokes G H x) := hsum
      _ = sevenDeficit G H A := hDef
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hAInd
    (mem_sdiff.mpr ⟨hpH,hpNotA⟩)
  change effective G A + bareContacts G (A \ H) p + sevenDeficit G H A +
      2 * U.card ≤ 5 * A.card + 26 + 3 * (A ∩ U).card + (if p ∈ U then 2 else 0) at hMark
  rw [hAcard,show U.card=4 from hMany,hAiso,if_neg hpNotU] at hMark
  simp at hMark
  omega

#print axioms rank_eleven_four_near_spoke_no_successor
#print axioms rank_eleven_four_near_spoke_bare_ten_contradiction

end Erdos151.Order67
