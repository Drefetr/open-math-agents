import Order67G11EightTerms
import Order67G11SevenClip
import Order67G11SpokePrice

/-! The clipped improvements at pure degrees eleven and twelve are
unconditional under the safe-set cap. The two improvements at ten
are activated separately. -/
namespace Erdos151.Order67.G11.Eight
open Extended Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

theorem clipped (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    {a c : Nat}
    (strong : 0 < a → TenAt G a 126)
    (extra : 0 < c → TenAt G c 128) :
    Triple.Available G (clip a c) := by
  intro v pos
  by_cases paid : G.degree v = bareDegree G v ∧ bareDegree G v = 11 ∧ highBareContacts G v ≤ 6
  · have d := paid.1.trans paid.2.1
    refine ⟨by omega,?_⟩
    rw [cover_outsiders_eq_outsiderSet,show
      clip a c (G.degree v) (bareDegree G v) (highBareContacts G v) = 10 from if_pos paid,
      d,paid.2.1]
    exact Frontier.Transfer.stronger_eleven h4 cap paid.1 d paid.2.2
  unfold clip at pos ⊢
  rw [if_neg paid] at pos ⊢
  exact Seven.clipped G h4 cap strong extra v pos

#print axioms clipped
end Erdos151.Order67.G11.Eight
