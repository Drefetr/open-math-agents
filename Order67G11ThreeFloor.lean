import Order67G11ThreeFour
import Order67G11ThreePaths
import Order67G11FrontierTrianglePath

/-! Contact lower bound for degree thirteen and at most four marked
neighbours. Both sizes of the set of private representatives are ruled
out using the same family of assigned endpoints. -/
namespace Erdos151.Order67.G11.Three
open Finset SimpleGraph G12
open scoped Classical

theorem contact_floor (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (d : G.degree v = 13) (b : 9 ≤ bareDegree G v) :
    190 ≤ ∑ x ∈ coverOutsiders G v, (2*contactB G v x + contactU G v x) := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  obtain ⟨ends,F⟩ := exists_assignment_four G v h4 cap d b
  by_contra! bad
  obtain ⟨A,X,p,count,R⟩ := F.of_small h4 cap d (by omega)
  have size : (G.neighborFinset v).card = 13 := by rw [card_neighborFinset_eq_degree,d]
  obtain ⟨top,small⟩ := Frontier.triangle_path_bound h4 hd (G.neighborFinset v) X size
    A R.inside R.large p R.private_inj R.private_disjoint R.double_disjoint
    (Repairs.not_anchor X R.out) R.private_adj ends R.sub R.two R.unique
    (fun x hx i ix j jx => R.private_edge hx ix jx)
    (fun x hx y hy i j k => R.path hx hy (i:=i) (j:=j) (k:=k))
    (fun x hx y hy z hz i j k => R.triangle hx hy hz (i:=i) (j:=j) (k:=k))
  have := card_le_card R.inside
  omega

#print axioms contact_floor
end Erdos151.Order67.G11.Three
