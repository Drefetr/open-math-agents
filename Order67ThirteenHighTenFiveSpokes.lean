import Order67ThirteenHighSpokeBalance
import Order67ThirteenHighTenGrade23Scalar
import Order67ThirteenHighTenExteriorPhysicalRows

/-! Five high neighbours need at least 27 low spokes between them. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}

theorem five_spokes (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10)
    (dx : bareContacts G H x=5) :
    27≤∑ v∈H.filter (Bare G x),spokes G H v := by
  let J := bareRow G x
  have eq : J∩H=H.filter (Bare G x) := by ext z; simp [J,bareRow,and_comm]
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have sz : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have pc : (J∩H).card=5 := by rw [eq]; exact dx
  have n : (J \ H).card=5 := by have := card_sdiff_add_card_inter J H; omega
  have r := maximum_spoke_loss c hH (Or.inl ha) cut ji (sz.trans ha.symm)
  unfold spokeLoss at r
  have mark := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨xh,show x∉J from fun h => (mem_filter.mp h).2.1.ne rfl⟩)
  have full : bareContacts G (J \ H) x=5 := by
    unfold bareContacts
    rw [filter_eq_self.mpr (show ∀ y∈J \ H, Bare G x y from fun y hy => (mem_filter.mp (mem_sdiff.mp hy).1).2),n]
  have a := sum_le_sum (s:=J∩H) (fun v _ => (by omega : 7≤ spokes G H v+(7-spokes G H v)))
  rw [sum_const,smul_eq_mul,pc,sum_add_distrib] at a
  rw [←eq]
  omega

theorem tight_neighbour_low (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (high : ∀ v∈H,5≤bareDegree G v) (xh : x∈H) (d : 1≤bareContacts G H x)
    (tight : 15≤bareDegree G x+spokes G H x) :
    ordinaryContacts G (lows H) x≤ spokes G H x := by
  have split := bare_row_cut (G:=G) (H:=H) x
  obtain ⟨_,b,_,_,lo⟩ := initial_high_caps c hH ha xh
  have g := (le_min_iff.mp b).1
  by_cases pure : PureAt G x
  · exact (RankTenLowDegreeLuna.pure_low_contacts_eq_spokes pure).le
  have zero : purity G x=0 := by simp [purity,pure]
  by_cases ten : bareDegree G x=10
  · simp only [ten,if_true] at lo
    omega
  by_cases nine : bareDegree G x=9
  · exact (pure (grade_nine_pure_of_at_most_three_high_bare_contacts c ha high nine (by omega))).elim
  have a := (one_high_low_score c ha xh (by omega) (by omega) (by omega)).1
  omega

#print axioms five_spokes
#print axioms tight_neighbour_low
end Erdos151.Order67.TenSlack
