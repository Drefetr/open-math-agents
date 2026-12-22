import Order67ThirteenHighTwelveLocalEndpoint
import Order67OrdinaryTerminalBudget
import Order67NormalForm

/-! The centre of a local bare ten cannot have six pure grade-nine bare neighbours. -/
namespace Erdos151.Order67.RankElevenLastShape
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

theorem local_bare_ten_pure_nines_at_most_five {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo : ∀ T, Safe G T → T.card ≤ 13)
    {p : Fin 67} (hp : bareDegree G p = 10) (hl : OrdinaryLocal G (bareRow G p)) :
    ((bareRow G p).filter (fun z => PureAt G z ∧ bareDegree G z = 9)).card ≤ 5 := by
  let I := bareRow G p
  let R := I.filter (fun z => PureAt G z ∧ bareDegree G z = 9)
  have hNo14 : ¬ ∃ T, 14 ≤ T.card ∧ Safe G T := by
    rintro ⟨T,hT,hs⟩
    have := hNo T hs
    omega
  have hCap := ordinary_local_pure_ten_nine_excess_bound (D := ∅) (R := R) hG
    (TwelveHighUpper.bare_row_independent p) hl (empty_subset _) (filter_subset _ _)
    (by
      intro z hz
      rw [empty_union] at hz
      exact (mem_filter.mp hz).2.1)
    (by simp) (fun _ hz => (mem_filter.mp hz).2.2)
    (fun z _ => degree_le_thirteen_of_no_safe_fourteen hG hNo14 z)
  have hi : I.card = 10 := hp
  have hcenter : p ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _,fun hpI => (mem_filter.mp hpI).2.1.ne rfl⟩
  have hcc : bareContacts G I p = 10 := by
    change ((univ.filter (Bare G p)).filter (Bare G p)).card = 10
    simpa only [bareDegree,filter_filter,and_self] using hp
  have hSpend := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) hcenter
  change 2*67 + 4*(∅ : Finset (Fin 67)).card + 5*R.card +
      (∑ z ∈ univ \ I, (bareContacts G I z - 2)) ≤ 17*I.card at hCap
  simp only [card_empty,Nat.mul_zero,Nat.add_zero] at hCap
  change R.card ≤ 5
  omega

#print axioms local_bare_ten_pure_nines_at_most_five
end Erdos151.Order67.RankElevenLastShape
