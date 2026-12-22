import order67_lean.r13survival.Endpoint
import order67_lean.failure65.Local

/-! Two outside centres may be recoloured simultaneously. All projected
words are tested against the same prescribed exterior colouring. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41 R13.Endpoint

variable {K : Host} {X : Set67} {v u : V}

/-- Delete the joining edge. Each unchanged star belongs to its family,
and every prescribed edge is present with its required colour. -/
theorem Critical.fixed_pair (m : Critical K X) (hv : free K X v) (hu : free K X u)
    (e : K.adj v u) :
    ∃ c, Fixed K (pair v u) c ∧ ∀ i j, X i → X j → K.adj i j → c i j = true := by
  obtain ⟨c,good,blue⟩ := m.minimal (withoutEdge K v u) (fun _ _ h => h.1)
    (fun sub => (sub e).2 (.inl ⟨rfl,rfl⟩))
  have edge {i j} (ij : K.adj i j) (out : ¬ pair v u j) : (withoutEdge K v u).adj i j := by
    refine ⟨ij,?_⟩
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact out (.inr h)
    · exact out (.inl h)
  refine ⟨c,⟨⟨good.1,fun i j k ij jk ki => good.2 i j k
    (edge ij.1 ij.2.2) (edge jk.1 jk.2.2) (edge ki.1 ki.2.2)⟩,?_⟩,?_⟩
  · intro x _
    refine ⟨c x,?_,fun _ _ _ _ _ _ _ => rfl⟩
    rintro i j hi hj xi xj ij ⟨p,q⟩
    exact good.2 x i j (edge xi hi) (edge ij hj) ((withoutEdge K v u).symm (edge xj hj))
      ⟨p,q.trans (good.1 x j)⟩
  · intro i j xi xj ij
    exact blue i j xi xj (edge ij (fun h =>
      h.elim (fun a => hv.2 (a ▸ xj)) (fun b => hu.2 (b ▸ xj))))

/-- The endpoint obstruction applies to any two free endpoints. In
particular it applies to a light neighbour with four common positions.
For both colours every pair of projected words agrees somewhere on
a common position. -/
theorem Critical.endpoint (m : Critical K X) (hv : free K X v) (hu : free K X u)
    (e : K.adj v u) :
    ∃ c, Fixed K (pair v u) c ∧
      ∀ a b, Family K (pair v u) c v a → Family K (pair v u) c u b →
        ∀ t : Bool, ∃ i, K.adj v i ∧ K.adj u i ∧ a i = t ∧ b i = t := by
  obtain ⟨c,old,blue⟩ := m.fixed_pair hv hu e
  refine ⟨c,old,?_⟩
  rintro a b ⟨f,vf,pa⟩ ⟨g,ug,pb⟩ t
  apply Classical.byContradiction
  intro none
  obtain ⟨d,good,_,_,away⟩ := restore_pair e old.1 vf ug (t := t) (by
    rintro i out vi ui ⟨p,q⟩
    exact none ⟨i,vi,ui,(pa u (.inr rfl) (ne e).symm i out vi ui).symm.trans p,
      (pb v (.inl rfl) (ne e) i out ui vi).symm.trans q⟩)
  have outside (i) (hi : X i) : ¬ pair v u i := fun h =>
    h.elim (fun a => hv.2 (a ▸ hi)) (fun b => hu.2 (b ▸ hi))
  exact m.bad ⟨d,good,fun i j xi xj ij =>
    (away i j (outside i xi) (outside j xj)).trans (blue i j xi xj ij)⟩

end Erdos151.Order67.Failure
