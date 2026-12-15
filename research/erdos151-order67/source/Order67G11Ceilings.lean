import Order67G11Thirteen

/-! Lower-order statements for the degree-ten subfamily of the original
two-stage reduction. Neither exclusion needs a case split by colouring. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

def cut53 : Dual := ⟨0,10100,40900,0,433,1732,1⟩

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem verified_cut53 : scanDual table10 cut53 10 11 53 31 = true := by decide +kernel

theorem exclude53 (G : SimpleGraph (Fin 53)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 11)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False := by
  have h := physical_bound G (by decide : 11 ≤ 13) (by decide : table10.j ≤ 100)
    (table10_sound.restrict (h := 13) (d := 10) (by decide) (by decide))
    verified_cut53 h4 cap hc hb (Or.inl rfl)
  rw [show total cut53 13 53 = 3600 by decide,show cut53.scale = 0 from rfl,
    Nat.cast_zero,mul_zero,zero_mul] at h
  exact (by decide : ¬ (3600 : Int) ≤ 0) h

theorem exclude60 (G : SimpleGraph (Fin 60)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
    (hc : Erdos151.Order67.highCount G ≤ 14) (hb : ∀ v, bareDegree G v ≤ 10) : False := by
  have h := physical_bound G (by decide : 12 ≤ 13) (by decide : table11.j ≤ 100)
    (table11_sound.restrict (h := 14) (d := 10) le_rfl (by decide))
    verified_cut60 h4 cap hc hb (Or.inl rfl)
  rw [show total cut60 14 60 = 16000 by decide,show cut60.scale = 0 from rfl,
    Nat.cast_zero,mul_zero,zero_mul] at h
  exact (by decide : ¬ (16000 : Int) ≤ 0) h

theorem ceiling52 : Ceiling 11 52 := by
  intro V _ _ L _ _ cls
  exact Nat.le_of_lt_succ
    (labelled_card_lt_of_original_exclusion exclude53 L cls.1 cls.2.1 cls.2.2.1 cls.2.2.2)

theorem ceiling59 : Ceiling 12 59 := by
  intro V _ _ L _ _ cls
  exact Nat.le_of_lt_succ (labelled_card_lt_of_original_exclusion exclude60 L
    cls.1 cls.2.1 (cls.2.2.1.trans (by decide)) cls.2.2.2)

/-- The six original P31 thresholds. They hold for all inherited labels. -/
theorem wide_weighted : WeightedRows wideStage67 55 60 := by
  intro V _ _ L _ _ cls lo hi _
  have price := (table31_sound L cls.1 cls.2.1 (cls.2.2.1.trans (by decide))
    (fun v => (cls.2.2.2 v).trans (by decide))).2
  refine le_trans ?_ price
  generalize Fintype.card V = n at lo hi ⊢
  interval_cases n <;> decide +kernel

#print axioms verified_cut53
#print axioms exclude53
#print axioms exclude60
#print axioms ceiling52
#print axioms ceiling59
#print axioms wide_weighted
end Erdos151.Order67.G11
