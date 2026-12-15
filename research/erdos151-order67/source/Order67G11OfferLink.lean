import Order67G11OfferCheck
import Order67G11SmallLinks

namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

theorem full_low_le {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n} (X : SharedRoot G v s) :
    fullLow (G.degree v-bareDegree G v) X.I.card X.low ≤ X.link.edgeFinset.card := by
  unfold fullLow
  split
  · next hk => exact max_le X.lower (retained_stronger_link_bound X hk)
  exact X.lower

#print axioms full_low_le
end Erdos151.Order67.G11
