import Order67Generalisation12DegreeTwoLink
import Order67TenAnchorResidueBudget

/-! Count the baseline spokes and the complete bipartite graph in a degree-two saturated link. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

theorem induced_edges_of_complete_sides {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O X Y : Finset V) (hX : X⊆O) (hY : Y⊆O) (dis : Disjoint X Y)
    (cross : ∀ x∈X, ∀ y∈Y, G.Adj x y) :
    X.card*Y.card≤(G.induce (O : Set V)).edgeFinset.card := by
  classical
  have part := residue_induced_edge_partition (G:=G) hX
  have Ysub : Y⊆O \ X := fun y hy => mem_sdiff.mpr ⟨hY hy,fun hx => disjoint_left.mp dis hx hy⟩
  have rows (y : V) (hy : y∈Y) : (X.filter (G.Adj y)).card=X.card := by
    rw [filter_eq_self.mpr (fun x hx => (cross x hx y hy).symm)]
  have sumY := sum_le_sum_of_subset_of_nonneg (f:=fun y => (X.filter (G.Adj y)).card) Ysub (fun _ _ _ => Nat.zero_le _)
  rw [sum_congr rfl rows,sum_const,smul_eq_mul,Nat.mul_comm] at sumY
  omega

theorem degree_two_link_edge_floor {n : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (h2 : DiameterTwo G)
    (r a b : Fin n) (ab : a≠b) (row : ∀ z, G.Adj r z ↔ z=a ∨ z=b) :
    let O := univ \ ({r,a,b} : Finset (Fin n))
    let X := O.filter (fun x => ¬G.Adj b x)
    let Y := O.filter (fun y => ¬G.Adj a y)
    let Z := O.filter (fun z => G.Adj a z ∧ G.Adj b z)
    n-1+Z.card+X.card*Y.card ≤ G.edgeFinset.card := by
  classical
  intro O X Y Z
  let T : Finset (Fin n) := {r,a,b}
  have ra := (row a).mpr (Or.inl rfl)
  have rb := (row b).mpr (Or.inr rfl)
  have sides := degree_two_sides ht h2 r a b row
  have out (x : Fin n) (hx : x∈O) : x≠r ∧ x≠a ∧ x≠b := by simpa [O] using hx
  have cover (x : Fin n) (hx : x∈O) := sides.1 x (out x hx).1 (out x hx).2.1 (out x hx).2.2
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨ho,nb⟩ := mem_filter.mp hx
    exact (cover x ho).elim (mem_filter.mp hy).2 nb
  have cross (x : Fin n) (hx : x∈X) (y : Fin n) (hy : y∈Y) : G.Adj x y := by
    obtain ⟨ho,nb⟩ := mem_filter.mp hx
    obtain ⟨hp,na⟩ := mem_filter.mp hy
    have ox := out x ho
    have oy := out y hp
    exact sides.2 x y ox.1 ox.2.1 ox.2.2 oy.1 oy.2.1 oy.2.2 ((cover x ho).resolve_right nb) nb na ((cover y hp).resolve_left na)
  have products := induced_edges_of_complete_sides G O X Y (filter_subset _ _) (filter_subset _ _) dis cross
  have base := (G.induce (T : Set (Fin n))).degree_le_card_edgeFinset (v:=⟨r,by simp [T]⟩)
  rw [induced_degree_eq_card_filter] at base
  have hr : ¬G.Adj r r := fun h => G.irrefl h
  have tc : T.card=3 := by simp [T,ra.ne,rb.ne,ab]
  have tc2 : (T.filter (G.Adj r)).card=2 := by simp [T,filter_insert,filter_singleton,hr,ra,rb,ab]
  rw [tc2] at base
  have part := residue_induced_edge_partition (G:=G) (R:=univ) (T:=T) (subset_univ T)
  have iso : G.induce ((univ : Finset (Fin n)) : Set (Fin n)) ≃g G := by rw [coe_univ]; exact G.induceUnivIso
  have whole : (G.induce ((univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card=G.edgeFinset.card := iso.card_edgeFinset_eq
  rw [whole] at part
  change G.edgeFinset.card = _ + (G.induce (O : Set (Fin n))).edgeFinset.card + ∑ x∈O,(T.filter (G.Adj x)).card at part
  have contacts (x : Fin n) (hx : x∈O) : 1 + (if G.Adj a x ∧ G.Adj b x then 1 else 0) ≤ (T.filter (G.Adj x)).card := by
    have o := out x hx
    have nr : ¬G.Adj x r := fun h => ((row _).mp h.symm).elim o.2.1 o.2.2
    by_cases ax : G.Adj a x <;> by_cases bx : G.Adj b x <;>
      first | exact False.elim ((cover x hx).elim ax bx) | simp [T,filter_insert,filter_singleton,G.adj_comm x a,G.adj_comm x b,ax,bx,nr,ab]
  have lower := sum_le_sum contacts
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←card_filter] at lower
  have sizes := card_sdiff_add_card_eq_card (subset_univ T)
  change O.card+T.card=(univ : Finset (Fin n)).card at sizes
  rw [tc,card_univ,Fintype.card_fin] at sizes
  change O.card+Z.card≤_ at lower
  omega

#print axioms induced_edges_of_complete_sides
#print axioms degree_two_link_edge_floor
end Erdos151.Order67.LinkBounds