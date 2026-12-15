import Order67G11FrontierInsert
import Order67G11TwentyFiveBudget
import Order67G11AnchorWitness
import Order67G11Pointwise

/-! Both budget choices refer directly to the original graph. The degree
condition is weaker than bounding every independent subset of a
neighbourhood by ten when every degree is at most thirteen. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph G12 Generalisation12.Luna PureAnchor
open scoped Classical

variable (G : SimpleGraph (Fin 67))

def Meets (K : TwentyFive.Budget) : Prop :=
  ∀ v, K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ z ∈ coverOutsiders G v, contactLambda2 G v z) ∧
    K.clip (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ z ∈ coverOutsiders G v, contactLambda2 G v z) + clipSlack G v

theorem bare_le_ten (limits : ∀ v, G.degree v + bareDegree G v ≤ 21) (v) :
    bareDegree G v ≤ 10 := by
  have := limits v
  have := original_partition G v
  omega

private theorem profile_width {d b k m w : Nat} (hd : d ≤ 13)
    (hk : b + k ≤ 10) (prof : linkProfile (d-b) k = some (m,w)) : d+b ≤ 21 := by
  by_contra! bad
  by_cases z : k = 0
  · have pos : d-b ≠ 0 := by omega
    simp [linkProfile,z,pos] at prof
  have e : d-b = 4 := by omega
  rw [e,show k = 1 by omega] at prof
  rw [show linkProfile 4 1 = none by decide] at prof
  contradiction

theorem no_heavy (bd : ∀ v, bareDegree G v ≤ 10) : (Band.heavySet G).card = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro v hv
  have ge : 11 ≤ bareDegree G v := (mem_filter.mp hv).2
  exact (not_le_of_gt ge) (bd v)

variable (h4 : G.CliqueFree 4) (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13)
include h4 cap

theorem local_width
    (localCap : ∀ v (I : Finset (Fin 67)), I ⊆ G.neighborFinset v → G.IsIndepSet I → I.card ≤ 10)
    (v : Fin 67) : G.degree v + bareDegree G v ≤ 21 := by
  have hd : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨Y : SharedRoot G v 13⟩ := shared_root_exists G v 13 h4 cap
  obtain ⟨I,_,ind,_,_,_,_,num,_,near,_⟩ := retained_witness Y
  have h := localCap v I (fun a ha => (G.mem_neighborFinset _ _).mpr (near a ha)) ind
  rw [num] at h
  exact profile_width hd h Y.lookup

theorem contact_one (few : (Band.heavySet G).card ≤ 1) (i : Nat) : Meets G ⟨i,26,false⟩ := by
  intro v
  have old := strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl
  simp only [TwentyFive.Budget.raw,TwentyFive.Budget.clip,Bool.false_eq_true,if_false,
    show ¬ (26 : Nat) ≤ 21 by decide,false_or]
  split
  · next h =>
    rw [cover_outsiders_eq_outsiderSet]
    have pure := h.1.trans h.2.symm
    have clip := ten_clip h4 cap pure h.1
    exact ⟨ten_one h4 cap pure h.1 few, by split <;> omega⟩
  exact ⟨old,old.trans (Nat.le_add_right _ _)⟩

theorem ten_bound (bd : ∀ v, bareDegree G v ≤ 10) (v : Fin 67)
    (d : G.degree v = 10) (b : bareDegree G v = 10) :
    124 ≤ ∑ z ∈ coverOutsiders G v, contactLambda2 G v z := by
  rw [cover_outsiders_eq_outsiderSet]
  exact ten_none h4 cap (d.trans b.symm) d (no_heavy G bd)

theorem contact_rank (bd : ∀ v, bareDegree G v ≤ 10) (i : Nat) : Meets G ⟨i,21,false⟩ := by
  intro v
  have old := strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl
  simp only [TwentyFive.Budget.raw,TwentyFive.Budget.clip,Bool.false_eq_true,if_false,
    Nat.le_refl, true_or,if_true]
  split
  · next h =>
    have raw := ten_bound G h4 cap bd v h.1 h.2
    exact ⟨raw,raw.trans (Nat.le_add_right _ _)⟩
  exact ⟨old,old.trans (Nat.le_add_right _ _)⟩

#print axioms local_width
#print axioms ten_bound
#print axioms contact_one
#print axioms contact_rank
end Erdos151.Order67.G11.Frontier
