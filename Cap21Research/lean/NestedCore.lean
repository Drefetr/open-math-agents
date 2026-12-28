import NestedTwenty

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27 Component
open scoped Classical
noncomputable section

variable {n p : ℕ} {G : SimpleGraph (Fin n)} {x z : Fin n} {T P : Finset (Fin n)}

def core (G : SimpleGraph (Fin n)) (x : Fin n) := outer G univ x ∩ activeSet G

theorem separate : Disjoint (core G x) (link G x) := disjoint_left.mpr
  fun y hy hz => (mem_outer.mp (mem_inter.mp hy).1).2.2 (link_near y hz)

theorem parts {B W : Finset (Fin n)} (h : Disjoint B W) :
    (B ∪ W) \ B = W := by
  ext z
  simp only [mem_sdiff,mem_union]
  have : z ∈ B → z ∈ W → False := fun a b => disjoint_left.mp h a b
  tauto

theorem join (F : SimpleGraph (Fin n)) {B W : Finset (Fin n)} (h : Disjoint B W) (y : Fin n) :
    into F (B ∪ W) y = into F B y + into F W y := by
  rw [partition_in F (subset_union_left (s₁:=B) (s₂:=W)),parts h]

def Stuck (G : SimpleGraph (Fin n)) (x : Fin n) (p : ℕ) : Prop :=
  ∀ T ⊆ link G x, T.card = p → G.IsIndepSet (T : Set (Fin n)) →
    176 ≤ mass (markedGraph G) (core G x ∪ T) ∧
    ∀ y ∈ core G x ∪ T, 8 ≤ into (markedGraph G) (core G x ∪ T) y

theorem inside (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G) (hp : 1 ≤ p)
    (lp : p ≤ 3) (h : Stuck G x p) (zL : z ∈ link G x) :
    8 ≤ into (markedGraph G) (core G x) z := by
  obtain ⟨T,sub,hz,eq,ind⟩ := through h4 xa zL hp lp
  have j := (h T sub eq ind).2 z (mem_union_right _ hz)
  have d : into (markedGraph G) T z = 0 := by
    apply sum_eq_zero
    intro y hy
    have nn : ¬ (markedGraph G).Adj z y := fun a => ind hz hy a.1.ne a.1
    simp [incidence,nn]
  rwa [join _ (separate.mono_right sub),d,add_zero] at j

theorem full_core (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G) (hp : 1 ≤ p)
    (lp : p ≤ 3) (h : Stuck G x p) (high : ∀ y ∈ activeSet G, (cutRow G y).q ≤ (cutRow G x).q)
    (lo : 9 ≤ (cutRow G x).q) (y) (hy : y ∈ core G x) :
    8 + into (markedGraph G) (link G x) y ≤ (link G x).card := by
  let W := link G x
  let F := markedGraph G
  let B := core G x
  let D := W.filter (F.Adj y)
  have dd : D ⊆ W := filter_subset ..
  have inc : B ∪ W ⊆ activeSet G := union_subset inter_subset_right (filter_subset ..)
  have sum := into_mono F inc y
  rw [join _ separate,into_card F (activeSet G),into_card F (link G x)] at sum
  have u : into F B y + (D.card:ℤ) ≤ W.card := sum.trans
    (Int.ofNat_le.mpr (high y (mem_inter.mp hy).2))
  suffices 8 ≤ into F B y by rw [into_card]; change 8+(D.card:ℤ) ≤ W.card;omega
  have need (T) (sub : T ⊆ W) (eq : T.card = p) (ind : G.IsIndepSet (T : Set (Fin n))) :
      8 ≤ into F B y + ((T.filter (F.Adj y)).card:ℤ) := by
    have a := (h T sub eq ind).2 y (mem_union_left _ hy)
    rwa [join _ (separate.mono_right sub),into_card _ T] at a
  by_contra! small
  by_cases ge : 6 ≤ into F B y
  · have len := card_sdiff_of_subset dd
    have lim : limit (p-1) ≤ 5 := by
      rcases (show p-1=0 ∨ p-1=1 ∨ p-1=2 by omega) with e|e|e <;> rw [e] <;> decide
    obtain ⟨T,sub,eq,ind⟩ := retain h4 (S:=W \ D)
      (fun i hi => link_near i (mem_sdiff.mp hi).1) (by omega : p ≤ 5) (Or.inr (by omega))
    have a := need T (sub.trans sdiff_subset) eq ind
    have emp : T.filter (F.Adj y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨t,e⟩ := mem_filter.mp hi
      obtain ⟨w,n⟩ := mem_sdiff.mp (sub t)
      exact n (mem_filter.mpr ⟨w,e⟩)
    rw [emp,card_empty] at a
    omega
  have all : W ⊆ D := by
    intro z hz
    obtain ⟨T,sub,t,eq,ind⟩ := through h4 xa hz hp lp
    have a := need T sub eq ind
    have same := eq_of_subset_of_card_le (filter_subset (F.Adj y) T) (by omega)
    exact mem_filter.mpr ⟨hz,(mem_filter.mp (same.symm ▸ t : z ∈ T.filter (F.Adj y))).2⟩
  have b := card_le_card all
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (link G x).card by rw [link_card];omega)
  obtain ⟨T,sub,t,eq,ind⟩ := through h4 xa hz hp lp
  have a := need T sub eq ind
  have := card_le_card (filter_subset (F.Adj y) T)
  omega

#print axioms full_core
end
end Erdos151.Cap21.Nested
