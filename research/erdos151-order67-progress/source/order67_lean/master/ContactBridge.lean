import order67_lean.adapters.Graph
import order67_lean.master.FuelTight
import Order67Generalisation12ContactBounds
import Order67Generalisation12ChargeGeneral

/-! The historical contact lemmas and the reduced-host price use the same
ordered pairs. The equalities below also preserve the casts into signed sums. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Adapters Finset
open scoped Classical

theorem contactB_eq (G : Host) (v x : V) : G12.contactB (toSimple G) v x = Pay.B G v x := by
  symm
  apply count_eq_card
  intro y
  rw [mem_filter, SimpleGraph.mem_neighborFinset]
  rfl

theorem contactU_eq (G : Host) (v x : V) : G12.contactU (toSimple G) v x = Pay.U G v x := by
  symm
  apply count_eq_card
  intro y
  simp only [G12.commonNeighbours,mem_filter,mem_univ,true_and,toSimple_adj]
  simp only [and_assoc]

theorem contact_target (G : Host) (v x y : V) :
    y ∈ G12.contactUTarget (toSimple G) v x ↔ central G v x y := by
  simp only [G12.contactUTarget,G12.commonNeighbours,mem_filter,mem_univ,true_and,
    toSimple_adj,central,and_assoc]

theorem contact_total (G : Host) (v : V) (f : V → Nat) :
    ((∑ x ∈ G12.coverOutsiders (toSimple G) v, f x : Nat) : Int) =
      Exterior41.total (fun x => keep (Pay.outsider G v x) (f x : Int)) := by
  rw [G12.cover_outsiders_eq_outsiderSet,G12.outsiderSet,Nat.cast_sum,sum_filter]
  change (∑ a : V, if a ≠ v ∧ ¬ (toSimple G).Adj v a then (f a : Int) else 0) =
    ∑ x : V, keep (Pay.outsider G v x) (f x : Int)
  apply sum_congr rfl
  intro x _
  unfold keep
  split <;> split <;> first | rfl | contradiction

end Erdos151.Order67.Master

namespace Erdos151.Order67.Master
open Exterior41 LowerPrices Adapters Finset
open scoped Classical
variable {G : Host}

theorem simple_k4 (h : Reduction.K4Free G) : (toSimple G).CliqueFree 4 :=
  (k4free_iff _).mp (by rwa [ofSimple_toSimple])

theorem simple_cap (h : Reduction.Cap G) :
    ∀ T, Safe (toSimple G) T → T.card ≤ 13 :=
  (cap_iff _).mp (by rwa [ofSimple_toSimple])

theorem simple_degree (G : Host) (v : V) :
    (toSimple G).degree v = Reduction.degree G v :=
  (degree_eq _ v).symm.trans (by rw [ofSimple_toSimple])

theorem simple_bare (G : Host) (v : V) :
    bareDegree (toSimple G) v = Reduction.bareDegree G v :=
  (bareDegree_eq _ v).symm.trans (by rw [ofSimple_toSimple])

theorem simple_cost (G : Host) (v : V) :
    ((∑ x ∈ G12.coverOutsiders (toSimple G) v,
        (2 * G12.contactB (toSimple G) v x + G12.contactU (toSimple G) v x) : Nat) : Int) =
      Exterior41.total (fun x => keep (Pay.outsider G v x) (Pay.cost G v x)) := by
  rw [contact_total]
  simp only [contactB_eq,contactU_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Pay.cost]

theorem simple_repair (k : Reduction.K4Free G) (cap : Reduction.Cap G) {v x y : V}
    (d : Reduction.degree G v = 13) (h : repair G v x y) :
    x ∈ G12.repairGroup (toSimple G) v y := by
  have out : x ∈ G12.coverOutsiders (toSimple G) v := G12.mem_coverOutsiders.mpr h.1
  refine G12.mem_repairGroup.mpr ⟨out,?_,?_⟩
  · intro he
    have bad := simple_cap cap _ (mem_filter.mp he).2
    have miss : x ∉ (toSimple G).neighborFinset v :=
      fun e => h.1.2 (((toSimple G).mem_neighborFinset v x).mp e)
    rw [card_insert_of_notMem miss,SimpleGraph.card_neighborFinset_eq_degree,simple_degree,d] at bad
    omega
  let S := fun z => G.adj v z ∧ z ≠ y
  have safe : Reduction.Safe G S := ⟨fun i p j q l r => k v i j l p.1 q.1 r.1,
    fun _ p _ q e => e.2 ⟨v,p.1,q.1⟩⟩
  apply (safe_iff (toSimple G) _).mp
  rw [ofSimple_toSimple]
  have e : predOf (insert x (((toSimple G).neighborFinset v).erase y)) =
      fun z => z = x ∨ S z := by
    funext z
    exact propext (by simp [predOf,S,and_comm])
  rw [e]
  exact safe_fit safe h.2.2.2

end Erdos151.Order67.Master
