import Order67G11TenRootConclusion
import Order67G11TenRootFinite

/-! Pure degree-ten contact bounds in the original graph. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem pure_ten (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    122 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v :=
  (contact_of_tested tested h4 cap spare pure d).1

theorem pure_ten_four (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (t : highBareContacts G x ≤ 4) :
    124 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v :=
  (contact_of_tested tested h4 cap spare pure d).2 t

#print axioms pure_ten
#print axioms pure_ten_four
end Erdos151.Order67.G11.PureAnchor.Ten
