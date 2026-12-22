import Order67ThirteenHighTenSelectedMateFiveSpokeSwapLowDropRound4
import Order67ThirteenHighTenSelectedMateSuccessorExcessRound4
/-! The low-drop successor must insert two grade-at-least-eight highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_row_32_two_high_successor_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ z ∈ H,
      OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a z ∧ x ≠ z ∧ ¬ G.Adj x z ∧
      G.IsIndepSet (insert x (insert z ((bareRow G y).erase a)) : Finset (Fin 67)) ∧
      (insert x (insert z ((bareRow G y).erase a))).card = 10 ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G z ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      69 ≤ ∑ p ∈ insert x (insert z ((bareRow G y).erase a)), bareDegree G p ∧
      (∑ p ∈ insert x (insert z ((bareRow G y).erase a)), bareDegree G p) ≤ 70 := by
  let A := bareRow G y
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hALow : (A \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    omega
  obtain ⟨a,ha,x,z,hx,hz,hxz,hMiss,hIind,hI10,_,_,_⟩ :=
    thirteen_ten_nine_five_row_32_low_drop_high_add_round4
      hG hNo14 hAlpha hLow hGrade hy9 hy5 hHighSum hHighLower
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hxA : x ∉ A := hx.1
  have hzA : z ∉ A := hz.1
  let I := insert x (insert z (A.erase a))
  have hKeep : A.erase a ⊆ I := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem hp)
  have hKeep8 : (A.erase a).card = 8 := by rw [card_erase_of_mem haA,hA9]
  have hyI : y ∉ I := by
    intro hy
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (A.erase a).card)
    have hpI := hKeep hp
    have hyp := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact hIind hy hpI hyp.1.ne hyp.1
  have hYcontacts : 8 ≤ bareContacts G I y := by
    have hSub : A.erase a ⊆ I.filter (Bare G y) := by
      intro p hp
      exact mem_filter.mpr ⟨hKeep hp,(mem_filter.mp (mem_of_mem_erase hp)).2⟩
    have hh := card_le_card hSub
    change (A.erase a).card ≤ bareContacts G I y at hh
    omega
  have hLocal := ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hIind hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hIind
  change (∑ p ∈ I, bareDegree G p) =
    (∑ p ∈ univ \ I, min (bareContacts G I p) 2) +
      (∑ p ∈ univ \ I, (bareContacts G I p - 2)) at hRaw
  have hOne := single_le_sum (s := univ \ I)
    (f := fun p => bareContacts G I p - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ y,hyI⟩)
  change 63 ≤ ∑ p ∈ univ \ I, min (bareContacts G I p) 2 at hFloor
  have hIRaw : 69 ≤ ∑ p ∈ I, bareDegree G p := by omega
  have hRetHigh : (A.erase a) ∩ H = A ∩ H := by
    ext p
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hpA⟩,hpH⟩; exact ⟨hpA,hpH⟩
    · rintro ⟨hpA,hpH⟩
      have hne : p ≠ a := by intro he; subst p; exact haLow hpH
      exact ⟨⟨hne,hpA⟩,hpH⟩
  have hRetLow : (A.erase a) \ H = (A \ H).erase a := by
    ext p; simp [and_left_comm, and_comm]
  have hRetLowCard : ((A.erase a) \ H).card = 4 := by
    rw [hRetLow,card_erase_of_mem ha,hALow]
  have hLowSum : (∑ p ∈ (A.erase a) \ H, bareDegree G p) ≤ 20 := by
    have hh := sum_le_sum (s := (A.erase a) \ H) (fun p hp => hLow p (mem_sdiff.mp hp).2)
    simpa [hRetLowCard,Nat.mul_comm] using hh
  have hRetSplit := sum_sdiff (f := bareDegree G)
    (show (A.erase a) ∩ H ⊆ A.erase a from inter_subset_left)
  rw [sdiff_inter_self_left,hRetHigh] at hRetSplit
  change (∑ p ∈ A ∩ H, bareDegree G p) ≤ 32 at hHighSum
  have hRetRaw : (∑ p ∈ A.erase a, bareDegree G p) ≤ 52 := by omega
  have hxNot : x ∉ insert z (A.erase a) := by simp [hxz,hxA]
  have hzNot : z ∉ A.erase a := fun h => hzA (mem_of_mem_erase h)
  have hIRel : (∑ p ∈ I, bareDegree G p) =
      bareDegree G x + bareDegree G z + ∑ p ∈ A.erase a, bareDegree G p := by
    change (∑ p ∈ insert x (insert z (A.erase a)), bareDegree G p) = _
    rw [sum_insert hxNot,sum_insert hzNot]
    omega
  have hCap (p : Fin 67) : bareDegree G p ≤ 9 := by
    by_cases hpH : p ∈ H
    · exact hGrade p hpH
    · have hh := hLow p hpH; omega
  have hx9 := hCap x
  have hz9 := hCap z
  have hx8 : 8 ≤ bareDegree G x := by omega
  have hz8 : 8 ≤ bareDegree G z := by omega
  have hxH : x ∈ H := by by_contra hn; have hh := hLow x hn; omega
  have hzH : z ∈ H := by by_contra hn; have hh := hLow z hn; omega
  have hLow19 : 19 ≤ ∑ p ∈ (A.erase a) \ H, bareDegree G p := by omega
  have hIRawCap : (∑ p ∈ I, bareDegree G p) ≤ 70 := by omega
  exact ⟨a,ha,x,hxH,z,hzH,hx,hz,hxz,hMiss,hIind,hI10,hx8,hz8,hLow19,hIRaw,hIRawCap⟩

#print axioms thirteen_ten_nine_five_row_32_two_high_successor_round4
end
end Erdos151.Order67.ElevenHighThirteen
