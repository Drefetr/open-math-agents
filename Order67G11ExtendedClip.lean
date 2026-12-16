import Order67G11ExtendedThresholds
import Order67G11TransferClip
import Order67G11TripleFunds

/-! The clipped improvements at pure degrees eleven and twelve are
unconditional under the safe-set cap. The two improvements at ten
are activated separately. -/
namespace Erdos151.Order67.G11.Extended
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

def TenAt (cut target : Nat) : Prop :=
  ∀ v, G.degree v = bareDegree G v → G.degree v = 10 → highBareContacts G v ≤ cut →
    target ≤ (∑ x ∈ outsiderSet G v, contactLambda2 G v x) + clipSlack G v

theorem clip_available (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    {strong10 extra10 : Bool}
    (strong : strong10 = true → TenAt G 6 126)
    (extra : extra10 = true → TenAt G 4 128) :
    Triple.Available G (clipPlus strong10 extra10) := by
  intro v pos
  have pure : G.degree v = bareDegree G v := by
    by_contra e
    exact pos (if_neg e)
  rw [cover_outsiders_eq_outsiderSet]
  by_cases ten : bareDegree G v = 10
  · have d := pure.trans ten
    refine ⟨by omega,?_⟩
    rw [d,ten]
    by_cases a : extra10 = true ∧ highBareContacts G v ≤ 4
    · rw [show clipPlus strong10 extra10 10 10 (highBareContacts G v) = 4 by
        simp only [clipPlus,if_true,if_pos a]]
      exact extra a.1 v pure d a.2
    have b : strong10 = true ∧ highBareContacts G v ≤ 6 := by
      by_contra h
      exact pos (by simp only [clipPlus,d,ten,if_true,if_neg a,if_neg h])
    rw [show clipPlus strong10 extra10 10 10 (highBareContacts G v) = 2 by
      simp only [clipPlus,if_true,if_neg a,if_pos b]]
    exact strong b.1 v pure d b.2
  by_cases eleven : bareDegree G v = 11
  · have d := pure.trans eleven
    refine ⟨by omega,?_⟩
    rw [d,eleven]
    exact Frontier.Transfer.clipped11 h4 cap pure d
  have twelve : bareDegree G v = 12 := by
    by_contra h
    exact pos (by simp [clipPlus,pure,ten,eleven,h])
  have d := pure.trans twelve
  refine ⟨by omega,?_⟩
  rw [d,twelve]
  exact Frontier.Transfer.clipped12 h4 cap pure d

#print axioms clip_available
end Erdos151.Order67.G11.Extended
