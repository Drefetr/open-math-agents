import Order67G11TwelveClipBudget
import Order67G11TwelveClipPrices

/-! A common pair of anchors cannot supply both contact sums.
Even allowing both their bare degrees in each sum, the necessary
payment exceeds their combined degree budget. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical
open Generalisation12.Luna

variable {G : SimpleGraph (Fin 67)} {x z v : Fin 67} {R Q T : Finset (Fin 67)}

namespace Side
variable (D : Side G x z v R T)
include D

private theorem anchors_price (X : Family G) :
    (∑ a ∈ T, price G X z a) + visits G R T ≤ 22 + ∑ a ∈ T, bareDegree G a := by
  have each (a) (ha : a ∈ T) :
      price G X z a + (R.filter (G.Adj a)).card ≤ 11 + bareDegree G a := by
    obtain ⟨_,az,av⟩ := D.pair ha
    let U := R.filter (G.Adj a)
    have ztouch (q) (hq : q ∈ insert v U) : G.Adj z q := by
      rcases mem_insert.mp hq with rfl|r
      · exact D.edge
      · exact D.guards.touch _ (mem_filter.mp r).1
    have atouch (q) (hq : q ∈ insert v U) : G.Adj a q := by
      rcases mem_insert.mp hq with rfl|r
      · exact av
      · exact (mem_filter.mp r).2
    have h := priced_mark X (D.root.degree a) az.symm (insert_nonempty _ _) ztouch atouch
    rw [card_insert_of_notMem (fun e => D.guards.off D.hv (mem_filter.mp e).1)] at h
    change price G X z a + (R.filter (G.Adj a)).card ≤ 11 + bareDegree G a
    omega
  have upper := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,D.anchors] at upper
  exact upper

private theorem guard_price (X : Family G) :
    (∑ q ∈ R, price G X z q) + 8 * bareDegree G z ≤ 160 := by
  have upper := sum_le_sum (s := R) fun q hq =>
    low_price X D.root.degree (D.guards.touch q hq) (D.guards.low D.root hq)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    D.bare,D.guards.size] at upper
  omega

theorem needs : 4 + 7 * bareDegree G z ≤ bareDegree G v + ∑ a ∈ T, bareDegree G a := by
  let X : Family G := fun y => Classical.choice (shared_root_exists G y 13 D.root.h4 D.root.cap)
  have h := price_lower X D.root.h4 D.root.cap D.degree
  rw [D.nbr,sum_insert D.fresh,sum_union D.separate] at h
  have vz := priced_mark X (D.root.degree v) D.edge
    (card_pos.mp (show 0 < T.card by rw [D.anchors];decide))
    (fun a ha => (D.pair ha).2.1.symm) (fun a ha => (D.pair ha).2.2.symm)
  rw [D.anchors] at vz
  have := D.anchors_price X
  have := D.guard_price X
  have := D.demand
  omega

theorem impossible (E : Side G x v z Q T) : False := by
  have := D.needs
  have := E.needs
  have := D.budget E
  omega

end Side

theorem short_impossible (H : Short G x) : False := by
  obtain ⟨z,v,ne,eq⟩ := card_eq_two.mp H.stats.1
  have hz : z ∈ Z G x := by rw [eq];simp
  have hv : v ∈ Z G x := by rw [eq];simp
  obtain ⟨R,F⟩ := H.select hz
  obtain ⟨Q,K⟩ := H.select hv
  have shared := H.same hz hv
  have D : Side G x z v R (A G x z) := ⟨H,hz,hv,ne,F,rfl,shared.symm⟩
  exact D.impossible (Q := Q) ⟨H,hv,hz,ne.symm,K,shared.symm,rfl⟩

theorem twelve_clipped (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    166 ≤ (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x := by
  by_contra! bad
  exact short_impossible (G := G) (x := x) ⟨h4,cap,spare,pure,d,bad⟩

#print axioms Side.impossible
#print axioms twelve_clipped
end Erdos151.Order67.G11.PureAnchor.TwelveClip
