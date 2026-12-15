import Order67G11SixteenCeiling

/-! The cap-twelve order exclusion for sixteen highs applies whenever
the root and its bare neighbours account for enough of the high budget. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem order_after_loss {H : Nat} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ H) (v : Fin 67)
    (loss : H-16 ≤ highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0)) :
    66-G.degree v+(X v).I.card ≤ 59 := by
  let R := rootDeletionVertices G v (X v).I
  let L := labelOriginal G
  let J := induceLabelled L R
  have hh := (X v).budget
  change Generalisation12.Luna.highCount J + _ + _ ≤ _ at hh
  have hb (x : Fin 67) : bareDegree G x ≤ 13 := by
    have hd : G.degree x ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
    have := original_partition G x
    omega
  have hp := (Sixteen.closed12_sound J ((G.cliqueFree_induce_iff _ _).mpr (fun t _ => h4 t))
    (fun T ht => by have := (X v).drop T ht; omega) (by omega)
    (fun x => (forbidden_degree_le_of_induce L R x).trans
      (by rw [show L = labelOriginal G from rfl,forbidden_degree_of_original]; exact hb _))).1
  rw [Fintype.card_coe,show R.card = 66-G.degree v+(X v).I.card from (X v).order_eq] at hp
  change (!true || decide (66-G.degree v+(X v).I.card < 60)) = true at hp
  simpa only [Bool.not_true,Bool.false_or,decide_eq_true_eq,Nat.lt_succ_iff] using hp

theorem Eighteen.small_child (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 18) (v : Fin 67)
    (loss : 2 ≤ highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0)) :
    66-G.degree v+(X v).I.card ≤ 59 :=
  order_after_loss G X h4 cap hc v loss

#print axioms order_after_loss
end Erdos151.Order67.G11
