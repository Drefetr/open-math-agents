import Order67G11Rows
import Order67G11FifteenScans
import Order67G11SharpPhysical

/-! The two terminal exclusions for at most fifteen highs. The first uses
the ordinary high-root price. The second uses the ordered-pair correction. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
namespace G11.Fifteen
open Generalisation12.Luna

theorem table8_sound : table8.Sound 15 13 8 :=
  checked_table_sound empty_table_sound checked8

theorem table9_sound : table9.Sound 15 13 9 :=
  checked_table_sound table8_sound checked9

theorem table10_sound : table10.Sound 15 13 10 :=
  checked_table_sound table9_sound checked10

theorem table11_sound : table11.Sound 15 13 11 :=
  checked_table_sound table10_sound checked11

theorem table12_sound : table12.Sound 15 13 12 :=
  checked_table_sound table11_sound checked12

theorem exclude60 (G : SimpleGraph (Fin 60)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
    (hc : Erdos151.Order67.highCount G ≤ 15) : False :=
  stage_exclusion G table11 params60 valid60 table11_sound (Or.inl rfl) h4 cap hc

/-- Apply the order exclusion to a pruned restriction. The rows for the
smaller orders continue to refer to the unpruned hereditary graph. -/
theorem closed12_sound : closed12.Sound 15 13 12 := by
  intro V _ _ L _ _ h4 cap hc hb
  have hlt : Fintype.card V < 60 := labelled_card_lt_of_original_exclusion
    (fun G hG hcap hH _ => exclude60 G hG hcap hH) L h4 cap hc hb
  refine ⟨?_,(table12_sound L h4 cap hc hb).2⟩
  change (!true || decide (Fintype.card V < closed12.stop)) = true
  rw [show closed12.stop = 60 by decide,decide_eq_true hlt]
  rfl

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 15) : False :=
  stage_exclusion G closed12 params67 valid67 closed12_sound
    (Or.inr ⟨rfl,rfl,rfl⟩) h4 cap hc

#print axioms table12_sound
#print axioms exclude60
#print axioms closed12_sound
#print axioms exclude67
end G11.Fifteen

theorem safe_fourteen_of_at_most_fifteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 15) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact G11.Fifteen.exclude67 G h4 cap hc

theorem transversal_of_at_most_fifteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 15) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_fifteen_high h4 hc)

#check safe_fourteen_of_at_most_fifteen_high
#check transversal_of_at_most_fifteen_high
#print axioms safe_fourteen_of_at_most_fifteen_high
#print axioms transversal_of_at_most_fifteen_high
end Erdos151.Order67
