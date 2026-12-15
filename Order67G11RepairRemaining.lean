import Order67G11RepairBase
import Order67G11Heavy
import Order67G11PureSlack
import Order67G11TwentyFourClipData

/-! At a low outsider keep all excess, and at a high one keep the
even excess coming from bare contacts alone. The latter can be lost
on clipping, so a single spare unit always survives. -/
namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ y, SharedRoot G y 13)

private theorem total_high (hc : Erdos151.Order67.highCount G = 26) (v : Fin 67) :
    (outsiderSet G v ∩ highSet G).card + ((markedNbrs G v).filter (fun y => 6 ≤ bareDegree G y)).card ≤
      26 - (if 6 ≤ bareDegree G v then 1 else 0) - highBareContacts G v := by
  have out : outsiderSet G v ∩ highSet G =
      (highSet G).filter fun x => x ≠ v ∧ ¬ G.Adj v x := by
    ext x
    simp [outsiderSet,and_comm]
  have one : ((highSet G).filter (· = v)).card = (if 6 ≤ bareDegree G v then 1 else 0) := by
    rw [filter_eq']
    by_cases h : 6 ≤ bareDegree G v <;> simp [highSet,h]
  have mark : (markedNbrs G v).filter (fun y => 6 ≤ bareDegree G y) =
      (highSet G).filter (fun y => G.Adj v y ∧ ¬ Bare G v y) := by
    ext y
    simp [highSet,markedNbrs,and_comm]
  rw [mark]
  have bound : (outsiderSet G v ∩ highSet G).card +
      ((highSet G).filter (fun y => G.Adj v y ∧ ¬ Bare G v y)).card + highBareContacts G v +
      (if 6 ≤ bareDegree G v then 1 else 0) ≤ (highSet G).card := by
    rw [out,← one]
    unfold highBareContacts
    simp only [card_filter,← sum_add_distrib]
    rw [show (highSet G).card = ∑ _v ∈ highSet G, 1 by simp]
    apply sum_le_sum
    intro y _
    by_cases h : Bare G v y
    · simp [h,h.1,h.1.ne.symm]
    · by_cases e : y=v
      · subst y; simp [h]
      · by_cases a : G.Adj v y <;> simp [h,e,a]
  have h : (highSet G).card = 26 := hc
  omega


private theorem transfer_bare (x : Fin 67) :
    (∑ y ∈ univ.filter (Bare G x), (bareDegree G y-1)) +
    (∑ y ∈ markedNbrs G x, highBareContacts G y) ≤
    (∑ y ∈ univ.filter (Bare G x),
      (bareDegree G y-highBareContacts G y-(if bareDegree G x < 6 then 1 else 0))) +
      ∑ v ∈ outsiderSet G x ∩ highSet G, contactB G x v := by
  let H := outsiderSet G x ∩ highSet G
  have count : (∑ v ∈ H, contactB G x v) =
      ∑ y ∈ G.neighborFinset x, (H.filter (Bare G y)).card := by
    unfold contactB
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => sum_congr rfl (fun v _ => by
      rw [show Bare G v y ↔ Bare G y v from ⟨low_bare_flip G,low_bare_flip G⟩]))
  have b (y) (hy : y ∈ G.neighborFinset x) :
      H.filter (Bare G y) = ((highSet G).filter (Bare G y)).erase x := by
    ext v
    simp only [H,mem_filter,mem_inter,outsiderSet,mem_univ,true_and,mem_erase]
    have adj := (G.mem_neighborFinset _ _).mp hy
    exact ⟨fun h => ⟨h.1.1.1,h.1.2,h.2⟩,
      fun h => ⟨⟨⟨h.1,fun a => h.2.2.2 ⟨x,adj,a⟩⟩,h.2.1⟩,h.2.2⟩⟩
  have eB : (G.neighborFinset x).filter (Bare G x) = univ.filter (Bare G x) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    exact and_iff_right_of_imp (fun h => h.1)
  have eM : (G.neighborFinset x).filter (fun y => ¬Bare G x y) = markedNbrs G x := by
    ext y
    simp [markedNbrs]
  rw [← sum_filter_add_sum_filter_not (G.neighborFinset x) (Bare G x),eB,eM] at count
  rw [count,← add_assoc,← sum_add_distrib]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro y hy
    have xy := (mem_filter.mp hy).2
    rw [b y ((G.mem_neighborFinset _ _).mpr xy.1)]
    unfold highBareContacts
    by_cases h : bareDegree G x < 6
    · have out : x ∉ (highSet G).filter (Bare G y) :=
        fun hb => Nat.not_le.mpr h (mem_filter.mp (mem_filter.mp hb).1).2
      rw [erase_eq_of_notMem out,if_pos h]
      omega
    · have inside : x ∈ (highSet G).filter (Bare G y) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,low_bare_flip G xy⟩
      rw [card_erase_of_mem inside,if_neg h]
      omega
  · apply sum_le_sum
    intro y hy
    obtain ⟨adj,nb⟩ := (mem_filter.mp hy).2
    have out : x ∉ (highSet G).filter (Bare G y) := fun h => nb (low_bare_flip G (mem_filter.mp h).2)
    rw [b y ((G.mem_neighborFinset _ _).mpr adj),erase_eq_of_notMem out]
    exact le_rfl

/-- Compare the clipped price with the contribution from bare contacts
alone. This retains the allowance at every high outsider. -/
noncomputable def bareSlack (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  ∑ v ∈ outsiderSet G x ∩ highSet G, (4 - 2*contactB G x v)

theorem transfer_clip (hc : Erdos151.Order67.highCount G = 26) (x : Fin 67) :
    rawSupply G X x + bareSlack G x +
        (∑ y ∈ markedNbrs G x, 2*TwentyFour.shift (bareDegree G y) (highBareContacts G y)) ≤
      4*(26-(if 6 ≤ bareDegree G x then 1 else 0)-highBareContacts G x) +
      2*(∑ y ∈ univ.filter (Bare G x),
        (bareDegree G y-highBareContacts G y-(if bareDegree G x < 6 then 1 else 0))) +
      (∑ y ∈ markedNbrs G x, markedPrice G X y x) +
      2*(∑ v ∈ outsiderSet G x ∩ highSet G, (contactB G x v - 2)) := by
  have hi := total_high G hc x
  have b := transfer_bare G x
  have cost := sum_le_sum (s := outsiderSet G x ∩ highSet G) (fun v _ =>
      show 2*contactB G x v + (4-2*contactB G x v) ≤ 4 + 2*(contactB G x v - 2) by omega)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at cost
  have shift := sum_le_sum (s := markedNbrs G x) (fun y _ =>
      show 2*TwentyFour.shift (bareDegree G y) (highBareContacts G y) ≤
        2*highBareContacts G y + (if 6 ≤ bareDegree G y then 4 else 0) by
        unfold TwentyFour.shift
        split <;> omega)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at shift
  unfold rawSupply bareSlack
  rw [← mul_sum (s := markedNbrs G x)]
  omega

theorem remaining (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (x : Fin 67) :
    let R := rawSupply G X x
    let C := 4*(26-(if 6 ≤ bareDegree G x then 1 else 0)-highBareContacts G x) +
      2*(∑ y ∈ univ.filter (Bare G x),
        (bareDegree G y-highBareContacts G y-(if bareDegree G x < 6 then 1 else 0))) +
      ∑ y ∈ markedNbrs G x, markedPrice G X y x
    let debt := ∑ y ∈ markedNbrs G x, 2*TwentyFour.shift (bareDegree G y) (highBareContacts G y)
    let ell := strongContactFloorAt 67 13 (G.degree x) (bareDegree G x)
    let slack := if bareDegree G x < 6 then bareSlack G x else 0
    let E := ∑ v ∈ (coverOutsiders G x).filter (fun v => bareDegree G v < 6),
      (2*contactB G x v + contactU G x v - 4)
    ell + E ≤ R ∧ ell + slack + debt + E ≤ C ∧
      (ell+1 ≤ R → ell+2 ≤ R ∨ ell+slack+debt+1 ≤ C) := by
  intro R C debt ell slack E
  let g := ∑ v ∈ outsiderSet G x ∩ highSet G, (contactB G x v - 2)
  have upper : R + bareSlack G x + debt ≤ C + 2*g := transfer_clip G X hc x
  have lower : ell + E + 2*g ≤ R := by
    have floor : ell ≤ ∑ v ∈ coverOutsiders G x, contactLambda2 G x v :=
      strongContactFloorAt_le_lambdaSum G x h4 cap le_rfl
    have sub : outsiderSet G x ∩ highSet G =
        (coverOutsiders G x).filter (fun v => 6 ≤ bareDegree G v) := by
      ext v
      simp [cover_outsiders_eq_outsiderSet,highSet]
    apply le_trans _ (show _ ≤ R from charged G X x)
    refine (Nat.add_le_add_right (Nat.add_le_add_right floor _) _).trans ?_
    unfold E g
    rw [sub, sum_filter, mul_sum, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum (fun v _ => ?_)
    unfold contactLambda2
    split <;> split <;> omega
  have small : slack ≤ bareSlack G x := by unfold slack; split <;> omega
  omega

#print axioms remaining

end Erdos151.Order67.G11.Repair
