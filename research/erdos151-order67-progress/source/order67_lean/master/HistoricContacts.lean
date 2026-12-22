import Order67G11PureAnchorBase
import order67_lean.master.ContactBridge
import order67_lean.master.PureTwelve

/-! Transport the contact objectives of the historical pure-root estimates.
The inequalities keep the actual root, all bare-adjacency tests and the
entire high set fixed throughout. -/
namespace Erdos151.Order67.Master
open Exterior41 LowerPrices Adapters
open scoped Classical
variable {G : Host} {v : V}

private theorem all_bare (pure : Reduction.degree G v = Reduction.bareDegree G v)
    {x : V} (a : G.adj v x) : Reduction.Bare G v x := by
  have z : Reduction.degree (Reduction.marked G) v = 0 := by
    have := Reduction.degree_split G v
    omega
  refine ⟨a,fun h => ?_⟩
  have := WitnessCore.support_iff_degree_pos.mp
    (show WitnessCore.support (Reduction.marked G) v from ⟨x,a,h⟩)
  omega

private theorem highSet_iff (G : Host) (x : V) :
    x ∈ G12.highSet (toSimple G) ↔ high G x := by
  rw [G12.highSet,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact (Adapters.high_iff (toSimple G) x).symm

theorem historic_highBare (G : Host) (v : V) :
    G12.highBareContacts (toSimple G) v = highBare G v := by
  symm
  apply count_eq_card
  intro x
  rw [Finset.mem_filter,highSet_iff,and_comm]
  rfl

theorem historic_zero (pure : Reduction.degree G v = Reduction.bareDegree G v) :
    (G11.PureAnchor.Z (toSimple G) v).card = noContact G v := by
  symm
  apply count_eq_card
  intro x
  simp only [G11.PureAnchor.Z,Finset.mem_filter,G12.outsiderSet,G11.PureAnchor.S,
    SimpleGraph.mem_neighborFinset,Finset.mem_univ,true_and,toSimple_adj]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,fun ⟨y,e,f⟩ => c y e.1 f⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,fun y e f => c ⟨y,all_bare pure e,f⟩⟩

private theorem lambda_eq (pure : Reduction.degree G v = Reduction.bareDegree G v) (x : V) :
    G12.contactLambda2 (toSimple G) v x = min 4 (2 * Pay.B G v x) := by
  have z : Pay.U G v x = 0 := Reduction.count_empty (by
    rintro y ⟨vy,_,z,vz,_,yz⟩
    exact (all_bare pure vy).2 ⟨z,G.symm vz,G.symm yz⟩)
  rw [G12.contactLambda2,contactB_eq,contactU_eq,z,Nat.add_zero]

theorem historic_raw (pure : Reduction.degree G v = Reduction.bareDegree G v) :
    ((∑ x ∈ G12.outsiderSet (toSimple G) v, G12.contactLambda2 (toSimple G) v x : Nat) : Int) ≤
      2 * Pay.rawBare G v := by
  rw [← G12.cover_outsiders_eq_outsiderSet,contact_total,Pay.rawBare_eq,← total_mul]
  apply Exterior41.total_le
  intro x
  rw [lambda_eq pure]
  by_cases h : Pay.outsider G v x <;> simp [keep,h]

private theorem slack_eq (G : Host) (v : V) :
    (∑ x ∈ G12.outsiderSet (toSimple G) v, G12.contactLambda2 (toSimple G) v x) +
      G11.clipSlack (toSimple G) v =
    ∑ x ∈ G12.coverOutsiders (toSimple G) v, (G12.contactLambda2 (toSimple G) v x +
      if high G x then 4 - G12.contactLambda2 (toSimple G) v x else 0) := by
  rw [G12.cover_outsiders_eq_outsiderSet,Finset.sum_add_distrib,← Finset.sum_filter]
  have eq : (G12.outsiderSet (toSimple G) v).filter (high G) =
      G12.outsiderSet (toSimple G) v ∩ G12.highSet (toSimple G) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_filter,highSet_iff]
  rw [eq]
  rfl

private theorem private_eq (pure : Reduction.degree G v = Reduction.bareDegree G v)
    (large : 9 ≤ Reduction.bareDegree G v) :
    privateContact G v = 4 * (Reduction.count (Pay.highOut G v) : Int) + 2 * Pay.clipBare G v := by
  have h : high G v := by unfold high; omega
  have z : Pay.highMarked G v = 0 :=
    Reduction.count_empty (fun _ e => (all_bare pure e.1.1).2 e.1.2)
  have a : (Reduction.count (Pay.highOut G v) : Int) =
      Reduction.highCount G - (highBare G v : Int) - 1 := by
    rw [Pay.highOut_eq,z,keep,if_pos h]
    change _ = _ - (Pay.highBare G v : Int) - 1
    omega
  rw [a,privateContact,Pay.clipBare,← total_mul]
  apply congrArg (fun q : Int => 4 * ((Reduction.highCount G : Int) - highBare G v - 1) + q)
  apply total_congr
  intro y
  by_cases e : G.adj v y
  · simp only [keep,h,e,all_bare pure e,not_true_eq_false,and_false,if_false,if_true,Int.sub_zero]; rfl
  · simp [keep,e,show ¬ Reduction.Bare G v y from fun b => e b.1]

theorem historic_clip (pure : Reduction.degree G v = Reduction.bareDegree G v)
    (large : 9 ≤ Reduction.bareDegree G v) :
    (((∑ x ∈ G12.outsiderSet (toSimple G) v, G12.contactLambda2 (toSimple G) v x) +
       G11.clipSlack (toSimple G) v : Nat) : Int) ≤ privateContact G v := by
  rw [slack_eq,contact_total,private_eq pure large,Pay.clipBare_eq,← indicator,
    ← total_mul,← total_mul,← total_add]
  apply Exterior41.total_le
  intro x
  rw [lambda_eq pure]
  by_cases o : Pay.outsider G v x <;> by_cases h : high G x <;>
    simp [keep,Pay.lowOut,Pay.highOut,o,h]

end Erdos151.Order67.Master
