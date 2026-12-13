import Order67ThirteenHighTenPrivateReplacement
import Order67ThirteenHighTenSixRefined
import Order67ThirteenHighTenSevenExcessEightTerra

/-! Degree budget for the high part of a grade-ten row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem private_degree_budget {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → (bareContacts G H x=6 ∨ bareContacts G H x=7) →
    let P := bareRow G x∩H
    let D := ∑ z∈P,bareContacts G H z
    ∃ B : Nat, 21≤B ∧ (∑ z∈P,bareDegree G z)=5*P.card+B ∧ D+P.card≤B+3 ∧ D≤21 ∧ (P.card=7 → D≤20) := by
  intro H x gx cases P D
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let J := bareRow G x
  have eq : P=H.filter (Bare G x) := by ext z; simp [P,bareRow,and_comm]
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have sz : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have xj : x∉J := fun h => (mem_filter.mp h).2.1.ne rfl
  have full : bareContacts G J x=10 := by
    unfold bareContacts
    rw [filter_eq_self.mpr (show ∀ y∈J, Bare G x y from fun _ h => (mem_filter.mp h).2),sz]
  have cost := retained_grade_cost c ha ji sz xj
  rw [full] at cost
  change 11+5*P.card+10≤∑ z∈P,bareDegree G z at cost
  let B := (∑ z∈P,bareDegree G z)-5*P.card
  have score : (∑ z∈P,bareDegree G z)=5*P.card+B := by unfold B; omega
  refine ⟨B,by omega,score,?_,?_⟩
  · have n : (J \ H).card+P.card=J.card := card_sdiff_add_card_inter J H
    have r := maximum_spoke_loss c hH (Or.inl ha) cut ji (sz.trans ha.symm)
    unfold spokeLoss at r
    have mark := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨xh,xj⟩)
    have all : bareContacts G (J \ H) x=(J \ H).card := by
      unfold bareContacts
      rw [filter_eq_self.mpr (show ∀ y∈J \ H, Bare G x y from fun y hy => (mem_filter.mp (mem_sdiff.mp hy).1).2)]
    have pt (v) (_ : v∈P) : 7+bareContacts G H v≤bareDegree G v+(7-spokes G H v) := by
      have := bare_row_cut (G:=G) (H:=H) v
      omega
    have a := sum_le_sum pt
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at a
    change P.card*7+D≤(∑ v∈P,bareDegree G v)+(∑ v∈J∩H,(7-spokes G H v)) at a
    omega
  have pc : P.card=bareContacts G H x := (bare_row_cut (G:=G) (H:=H) x).2
  unfold D
  rw [eq]
  rcases cases with six|seven
  · have r := (rank_ten_original_six_refined hG hc hn ha x gx six).2.2.2.2.2.1
    exact ⟨r,fun m => False.elim (by rw [←eq,pc] at m; omega)⟩
  have top : (∑ z∈H.filter (Bare G x),bareContacts G H z)≤12+bareHighExcess G H J :=
    (rank_ten_original_seven_neighbours_exact_contact_bound hG hc hn ha x gx seven).2.1
  have := show bareHighExcess G H J≤8 from seven_pivot_high_excess_le_eight hG hc hn ha x gx seven
  omega

#print axioms private_degree_budget
end Erdos151.Order67.TenSlack
