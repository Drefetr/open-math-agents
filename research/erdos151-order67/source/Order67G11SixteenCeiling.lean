import Order67G11Sixteen
import Order67G11SixteenCeilingScan

/-! Close the sixteen-high safe-cap-twelve column at order sixty.
The terminal scan reuses the cap-eleven table without any high-count
refinement or further restriction on the root's bare degree. -/
namespace Erdos151.Order67.G11.Sixteen
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

namespace Ceiling

variable (G : SimpleGraph (Fin 60)) (X : ∀ v, SharedRoot G v 12)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
  (hc : Erdos151.Order67.highCount G ≤ 16)

noncomputable def physicalRoot60 (v : Fin 60) : Int :=
  score60 (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (markedHighContacts G v) (X v).low (received (fun x => (X x).I) v)

include h4 cap hc

theorem total_lower60 : 0 ≤ ∑ v, physicalRoot60 G X v := by
  have hb (v : Fin 60) : bareDegree G v ≤ 13 := by
    have hd : G.degree v ≤ 12 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have del := physical_deletion G X (by decide : table11.j ≤ 100) table11_sound h4 hc hb
  have A := full_all_nonneg G X h4 cap (by decide) hc
  have O := offers_nonneg G offers60 pairs60 h4 cap (by decide) (by decide) hc
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physicalRoot60 score60
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Y,mul_zero,add_zero]
  exact add_nonneg (add_nonneg del (mul_nonneg (by decide : (0:Int) ≤ 409) A)) O

theorem total_upper60 : (∑ v, physicalRoot60 G X v) ≤ -28480 := by
  have hd (v : Fin 60) : G.degree v ≤ 12 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 60) : bareDegree G v ≤ G.degree v := by
    have := original_partition G v
    omega
  have localBound (v : Fin 60) : physicalRoot60 G X v ≤
      lo + if 6 ≤ bareDegree G v then hi-lo else 0 := by
    have point := (strongContactFloorAt_le_lambdaSum G v h4 cap (by decide : 12 ≤ 13)).trans (lambda_upper G hd v)
    have upper := score60_le scan60_valid (hd v) (hb v) (retention_le G X v)
      (highBareContacts_le G v) (markedHighContacts_le G v) (count_le G X v)
      (child_price G X table11_sound h4 hc (fun x => (hb x).trans ((hd x).trans (by decide))) v).1 (X v).lookup point
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := (univ : Finset (Fin 60))) (fun v _ => localBound v)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact h.trans (population60 (show (highSet G).card ≤ 16 from hc))

end Ceiling

theorem exclude60 (G : SimpleGraph (Fin 60)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
    (hc : Erdos151.Order67.highCount G ≤ 16) : False := by
  let X : ∀ v, SharedRoot G v 12 := fun v => Classical.choice (shared_root_exists G v 12 h4 cap)
  have bound := (Ceiling.total_lower60 G X h4 cap hc).trans (Ceiling.total_upper60 G X h4 cap hc)
  omega

theorem closed12_sound : closed12.Sound 16 13 12 := by
  intro V _ _ L _ _ h4 cap hc hb
  have hlt : Fintype.card V < 60 := labelled_card_lt_of_original_exclusion
    (fun G hG hcap hH _ => exclude60 G hG hcap hH) L h4 cap hc hb
  refine ⟨?_,(table12_sound L h4 cap hc hb).2⟩
  change (!true || decide (Fintype.card V < closed12.stop)) = true
  rw [show closed12.stop = 60 by decide,decide_eq_true hlt]
  rfl

#print axioms Ceiling.total_lower60
#print axioms Ceiling.total_upper60
#print axioms exclude60
#print axioms closed12_sound

end Erdos151.Order67.G11.Sixteen
