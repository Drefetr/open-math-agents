import Order67G11LeafPlan

/-! On each representative triangle discard one private edge. Its two
opposite edges have unequal colours and will not be changed. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n}

namespace LeafPlan
variable {c : V → V → Bool} (P : LeafPlan G e c)

def points (x y : V) : Prop := x ∈ P.A ∧ P.pick x = y
def dropPair (x y : V) : Prop := P.points x y ∨ P.points y x

theorem source {x y : V} (a : P.points x y) :
    (nonbareGraph G e).Adj x y ∧ e x ∉ stars G ∧ e y ∉ stars G ∧ y ∉ P.A := by
  obtain ⟨hx,rfl⟩ := a
  obtain ⟨hl,sep⟩ := mem_filter.mp (P.sub hx)
  have adj := P.adj x hx
  exact ⟨adj,leaves_not_stars (mem_filter.mp hl).2.1,sep _ adj,fun hy => P.ind hx hy adj.ne adj⟩

noncomputable def dye (keep : Bool) (x y : V) : Bool :=
  if P.dropPair x y then !keep else paint G e c keep x y

theorem dye_sym (sym : ∀ x y, c x y = c y x) (keep : Bool) (x y : V) :
    P.dye keep x y = P.dye keep y x := by
  unfold dye dropPair
  rw [or_comm, paint_symm G e c keep x y sym]

theorem unchanged {x y : V} (hx : e x ∉ stars G) (hy : e y ∉ stars G)
    (no : ¬P.dropPair x y) (keep : Bool) : P.dye keep x y = c x y := by
  simp [dye,no,paint,hx,hy]

theorem split_point {x y z : V} (h : P.points x y) (xz : (nonbareGraph G e).Adj x z)
    (yz : (nonbareGraph G e).Adj y z) (keep : Bool) : P.dye keep x z ≠ P.dye keep y z := by
  obtain ⟨adj,hx,hy,ny⟩ := P.source h
  obtain ⟨hA,rfl⟩ := h
  have nz : z ∉ P.A := fun hz => P.ind hA hz xz.ne xz
  have hz := (mem_filter.mp (P.sub hA)).2 _ xz
  have no1 : ¬P.dropPair x z := fun a =>
    a.elim (fun b => yz.ne b.2) (fun b => nz b.1)
  have no2 : ¬P.dropPair (P.pick x) z := fun a =>
    a.elim (fun b => ny b.1) (fun b => nz b.1)
  rw [P.unchanged hx hz no1,P.unchanged hy hz no2]
  exact P.split x hA z xz yz

theorem dye_good (hc : GoodEdgeColoring (nonbareGraph G e) c) (keep : Bool) :
    GoodEdgeColoring (nonbareGraph G e) (P.dye keep) := by
  have s := P.dye_sym hc.1 keep
  have sep (x y z : V) (h : P.dropPair x y) (xz : (nonbareGraph G e).Adj x z)
      (yz : (nonbareGraph G e).Adj y z) : P.dye keep x z ≠ P.dye keep y z :=
    h.elim (fun a => P.split_point a xz yz keep) (fun a => Ne.symm (P.split_point a yz xz keep))
  refine ⟨s,?_⟩
  rintro x y z xy yz zx ⟨p,q⟩
  by_cases a : P.dropPair x y
  · exact sep x y z a zx.symm yz ((s x z).trans q.symm)
  by_cases b : P.dropPair y z
  · exact sep y z x b xy.symm zx ((s y x).trans (p.trans q))
  by_cases d : P.dropPair z x
  · exact sep z x y d yz.symm xy ((s z y).trans p.symm)
  simp only [dye,if_neg a,if_neg b,if_neg d] at p q
  exact (paint_good G e c hc keep).2 x y z xy yz zx ⟨p,q⟩

noncomputable def comparison (keep : Bool) (sym : ∀ x y, c x y = c y x) :=
  comparisonGraph G e (P.dye keep) (P.dye_sym sym keep) keep

#print axioms dye_good
end LeafPlan
end Erdos151.Order67.G11Core
