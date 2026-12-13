import Order67ThirteenHighTenFourCap
import Order67ThirteenHighTenSixWeightedRow

/-! Four-contact grade-nine pivots are excluded at a six-high centre. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {u : Fin 67}

theorem six_pivot_four_nine_impossible {x : Fin 67} (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=6)
    (uh : u∈H) (xu : Bare G x u) (du : bareContacts G H u=4)
    (caseU : bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u) : False := by
  obtain ⟨T,ti,ts,four,sub⟩ := four_seed c du (Or.inr caseU)
  have xt := sub (mem_filter.mpr ⟨mem_univ x,bare_symm xu⟩)
  have ut : u∉T := fun h => ti xt h xu.1.ne xu.1
  have keep : 9≤bareContacts G T u := by
    have ac := TwelveHighUpper.bare_row_card u (G:=G)
    have le : (bareRow G u).card≤bareContacts G T u := card_le_card
      fun v hv => mem_filter.mpr ⟨sub hv,(mem_filter.mp hv).2⟩
    omega
  have a := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,ut⟩)
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ti
    (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have b := cross_budget c hH ha cut ti
  unfold ElevenSlack.crossLoss ElevenSlack.excess at b
  have r := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,xh⟩)
  have q := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨uh,ut⟩)
  have := bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  omega

#print axioms six_pivot_four_nine_impossible

open RankTenJoint
theorem six_row_with_penalty {x : Fin 67} (c : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=10) (cut : SixSpokesAboveEight G) (high : ∀ v∈H,6≤bareDegree G v)
    (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=6)
    (uh : u∈H) (xu : Bare G x u) :
    7*(bareDegree G u-5)+2*(ordinaryContacts G (lows H) u-purity G u)≤
      35+bareContacts G H u+(if bareDegree G u=10 ∧ bareContacts G H u=5 then 3 else 0) := by
  have pos : 1≤bareContacts G H u := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,bare_symm xu⟩⟩
  obtain ⟨_,cap,thin,_,lo⟩ := initial_high_caps c hH ha uh
  have g := (le_min_iff.mp cap).1
  have gv := high u uh
  have sum := grade_budget c hH ha cut uh
  have split := bare_row_cut (G:=G) (H:=H) u
  have no : ¬(bareContacts G H u=4 ∧ bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u) :=
    fun h => six_pivot_four_nine_impossible c hH ha cut xh gx dx uh xu h.1 h.2
  by_cases big : 4≤bareContacts G H u
  · split_ifs at lo ⊢ <;> omega
  have small : bareContacts G H u≤3 := by omega
  have h := eight_exterior_physical_row c hH ha high uh pos (by omega) true true
    (fun _ => rfl) (fun _ _ => rfl)
  simp only [EightExterior.rowOK,decide_eq_true_eq] at h
  have a := h.2.2.2.2.2.2.2.2.2.2.1 small
  have b := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases nine : bareDegree G u=9
  · have := b nine small
    omega
  have := thin (by omega)
  by_cases one : bareContacts G H u=1
  · have := (one_high_low_score c ha uh gv (by omega) one).1
    omega
  omega

#print axioms six_row_with_penalty
end Erdos151.Order67.TenSlack
