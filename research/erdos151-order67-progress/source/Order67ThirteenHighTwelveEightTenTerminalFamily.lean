import Order67ThirteenHighTwelveEightTenFamilyBudget
import Order67ThirteenHighTwelveSevenElevenImpossible

/-! One actual local terminal per family high, with a joint low-supply budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

structure EightTenTerminalFamily (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  anchors : ↥(eightTenHighs G H) → Finset (Fin 67)
  indep : ∀ x, G.IsIndepSet (anchors x)
  card : ∀ x, (anchors x).card = 12
  width : ∀ x, (anchors x ∩ H).card = 6
  keep : ∀ x, bareRow G x.val ∩ H ⊆ anchors x
  retained : ∀ x, bareContacts G (anchors x \ H) x.val = 6
  total_contacts : ∀ x, 8 ≤ bareContacts G (anchors x) x.val

namespace EightTenTerminalFamily

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem exists_family (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    Nonempty (EightTenTerminalFamily G H) := by
  classical
  have hProbe (x : eightTenHighs G H) : ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧
      (J ∩ H).card = 6 ∧ bareRow G x.val ∩ H ⊆ J ∧
      bareContacts G (J \ H) x.val = 6 ∧ 8 ≤ bareContacts G J x.val := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp x.property
    obtain ⟨J,hJ,hn,hW,hK,hR,hT,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hxH hx10 hx8
    exact ⟨J,hJ,hn,hW,hK,hR,hT⟩
  choose J hJ hN hW hK hR hT using hProbe
  exact ⟨⟨J,hJ,hN,hW,hK,hR,hT⟩⟩

noncomputable def deficit (f : EightTenTerminalFamily G H) (x : eightTenHighs G H) : ℕ := spokeDeficit G H (f.anchors x)

theorem row_deficit_budget (f : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (x : eightTenHighs G H) :
    bareContacts G (H \ eightTenHighs G H) x.val ≤ f.deficit x ∧
    6 ≤ (f.anchors x ∩ eightTenHighs G H).card + f.deficit x ∧ f.deficit x ≤ 2 := by
  have hNoQ : ∀ y ∈ H, bareDegree G y = 11 → ElevenHighThirteen.spokes G H y ≠ 7 :=
    fun y hy hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hy hb hc
  have hxH := (filter_subset _ _) x.property
  obtain ⟨_,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hxH
    (f.indep x) (f.card x) (f.width x) (f.retained x).ge (f.total_contacts x)
  exact ⟨rank_twelve_eight_ten_terminal_outside_bound (f.keep x) (f.width x) hCount,hCount,hDef⟩

open Classical in
theorem family_supply (f : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    let P := eightTenHighs G H
    let F := P.biUnion (exclusiveLows G H)
    4 * P.card + (∑ x : P, f.deficit x) ≤ F.card := by
  intro P F
  have hP : P ⊆ H := filter_subset _ _
  have hDisj : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mpr fun l hlx hly => hxy.symm
      ((mem_filter.mp hlx).2.2 y (hP hy) (mem_filter.mp hly).2.1)
  have hEach (x : P) : 4 + f.deficit x ≤ (exclusiveLows G H x.val).card :=
    rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha (hP x.property) (f.indep x) (f.card x) (f.width x) (f.retained x).ge
  have hSum := sum_le_sum (s := (univ : Finset P)) (fun x _ => hEach x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at hSum
  have hTransport : (∑ x : P, (exclusiveLows G H x.val).card) = ∑ x ∈ P, (exclusiveLows G H x).card := by
    exact Finset.sum_attach P (fun x => (exclusiveLows G H x).card)
  rw [hTransport,← card_biUnion hDisj] at hSum
  simpa only [Nat.mul_comm P.card 4] using hSum

#print axioms family_supply
end EightTenTerminalFamily
end Erdos151.Order67
