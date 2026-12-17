import Order67G11SevenTerms
import Order67G11ExtendedClip

/-! The clipped improvements at pure degrees eleven and twelve are
unconditional under the safe-set cap. The two improvements at ten
are activated separately. -/
namespace Erdos151.Order67.G11.Seven
open Extended Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

theorem clipped (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    {a c : Nat}
    (strong : 0 < a → TenAt G a 126)
    (extra : 0 < c → TenAt G c 128) :
    Triple.Available G (clip a c) := by
  intro v pos
  have pure : G.degree v = bareDegree G v := by
    by_contra e
    exact pos (if_neg e)
  rw [cover_outsiders_eq_outsiderSet]
  by_cases ten : bareDegree G v = 10
  · have d := pure.trans ten
    refine ⟨by omega,?_⟩
    rw [d,ten]
    by_cases e : 0 < c ∧ highBareContacts G v ≤ c
    · rw [show clip a c 10 10 (highBareContacts G v) = 4 by
        simp only [clip,if_true,if_pos e]]
      exact extra e.1 v pure d e.2
    have b : 0 < a ∧ highBareContacts G v ≤ a := by
      by_contra h
      exact pos (by simp only [clip,d,ten,if_true,if_neg e,if_neg h])
    rw [show clip a c 10 10 (highBareContacts G v) = 2 by
      simp only [clip,if_true,if_neg e,if_pos b]]
    exact strong b.1 v pure d b.2
  by_cases eleven : bareDegree G v = 11
  · have d := pure.trans eleven
    refine ⟨by omega,?_⟩
    rw [d,eleven]
    exact Frontier.Transfer.clipped11 h4 cap pure d
  have twelve : bareDegree G v = 12 := by
    by_contra h
    exact pos (by simp [clip,pure,ten,eleven,h])
  have d := pure.trans twelve
  refine ⟨by omega,?_⟩
  rw [d,twelve]
  exact Frontier.Transfer.clipped12 h4 cap pure d

#print axioms clipped
end Erdos151.Order67.G11.Seven
