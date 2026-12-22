import Order67G11ColourTotal
import Order67G11SeventeenColourScan
import Order67G11SharpClipped
import Order67G11Pointwise
import Order67G11RootSums

/-! Compare the degree sum needed by two triangle-free comparisons with
the clipped all-root and high-root bounds. Only children that definitely
lose a high vertex use the safe-cap-twelve order exclusion. -/
namespace Erdos151.Order67.G11.Seventeen
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 17)

noncomputable def colourRoot (v : Fin 67) : Int :=
  colourScore (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) (X v).low

include h4 cap hc

theorem small_child {p : Table} (prev : p.Sound 16 13 12)
    (closed : p.closed = true) (stop : p.stop = 60)
    (v : Fin 67) (loss : 6 ≤ bareDegree G v ∨ 0 < highBareContacts G v) :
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
  have hp := (prev J ((G.cliqueFree_induce_iff _ _).mpr (fun t _ => h4 t))
    (fun T ht => by have := (X v).drop T ht; omega) (by split at hh <;> omega)
    (fun x => (forbidden_degree_le_of_induce L R x).trans
      (by rw [show L = labelOriginal G from rfl,forbidden_degree_of_original]; exact hb _))).1
  rw [Fintype.card_coe,show R.card = 66-G.degree v+(X v).I.card from (X v).order_eq] at hp
  simpa only [Table.supports,closed,stop,Bool.not_true,Bool.false_or,decide_eq_true_eq,
    Nat.lt_succ_iff] using hp

theorem colour_lower (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    33072 ≤ ∑ v, colourRoot G X v := by
  have degree := colour_degree_total67 G h4 cap good
  obtain ⟨r,all,high⟩ := sharp_clipped_lower G X h4 cap
  have E : (∑ v, ((highBareContacts G v : Int) -
      Int.ofNat (if 6 ≤ bareDegree G v then bareDegree G v else 0))) = 0 :=
    sum_highIncidence_eq_zero
  have H : (highSet G).card ≤ 17 := hc
  have B : contactPairBudget G ≤ 16*(highSet G).card := by
    rw [contactPairBudget,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have fix : (∑ v, (if 6 ≤ bareDegree G v then (448 : Int) else 0)) =
      (highSet G).card * (448 : Int) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  unfold colourRoot colourScore
  simp only [sum_add_distrib,← mul_sum]
  rw [fix,E]
  rw [sum_add_distrib] at degree
  omega

theorem colour_upper (small : ∀ v, 6 ≤ bareDegree G v ∨ 0 < highBareContacts G v →
    66-G.degree v+(X v).I.card ≤ 59) :
    (∑ v, colourRoot G X v) ≤ 32949 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have h (v : Fin 67) : colourRoot G X v ≤ 422 + if 6 ≤ bareDegree G v then 275 else 0 := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have bound := colourScore_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (small v) (X v).lookup cost
    exact bound.trans (by split <;> decide)
  have a := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at a
  have hc' : (univ.filter (fun v => 6 ≤ bareDegree G v)).card ≤ 17 := hc
  omega

theorem no_colour {p : Table} (prev : p.Sound 16 13 12)
    (closed : p.closed = true) (stop : p.stop = 60) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  let Y : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have h := (colour_lower G Y h4 cap hc good).trans
    (colour_upper G Y h4 cap hc (small_child G Y h4 cap hc prev closed stop))
  omega

#print axioms no_colour
end Erdos151.Order67.G11.Seventeen
