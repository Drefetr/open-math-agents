import order67_lean.selection32.BipConflict

namespace Erdos151.Order67.Master
open Reduction Exterior41 Selection32 Selection32.Conflict

def inner {G : Host} (d : Labels (Cross G)) : Host where
  adj i j := d.right i = d.right j ∧ G.adj (d.left i) (d.left j)
  symm e := ⟨e.1.symm,G.symm e.2⟩
  loopless _ e := G.loopless _ e.2

variable {G : Host} {d : Labels (Cross G)}

/-- A conflict pentagon is confined to one coordinate. With both coordinates
changing, the counts must be two and three. Two consecutive changes in the
latter coordinate then give a triangle of conflicts. -/
private theorem inner_no_five (k : K4Free G) (bip : Link.Bip (inner d) d.L)
    (i j : V) (hi : d.L i) (hj : d.L j) (ij : (inner d).adj i j) :
    Link.NoFive (graph d) d.L i j := by
  intro x y z hx hy hz ix xy yz jz
  have tf := triangleFree k d
  have diag (a b c) (ha : d.L a) (hb : d.L b) (hc : d.L c)
      (ab : (graph d).adj a b) (bc : (graph d).adj b c) :
      ¬ ((d.left c = d.left a ∧ G.adj (d.right c) (d.right a)) ∨
        (d.right c = d.right a ∧ G.adj (d.left c) (d.left a))) :=
    fun ca => tf a b c ha hb hc ⟨ab,bc,ca⟩
  have d1 := diag i j z hi hj hz (.inr ij) jz
  have d2 := diag j z y hj hz hy jz ((graph d).symm yz)
  have d3 := diag z y x hz hy hx ((graph d).symm yz) ((graph d).symm xy)
  have d4 := diag y x i hy hx hi ((graph d).symm xy) ((graph d).symm ix)
  have d5 := diag x i j hx hi hj ((graph d).symm ix) (.inr ij)
  have a := ij.1
  have b := ij.2
  rcases Or.symm ix with e1|e1 <;> rcases Or.symm xy with e2|e2 <;>
    rcases Or.symm yz with e3|e3 <;> rcases Or.symm jz with e4|e4
  · obtain ⟨q,g⟩ := bip
    have r1 := g i j hi hj ij
    have r2 := g i x hi hx e1
    have r3 := g x y hx hy e2
    have r4 := g y z hy hz e3
    have r5 := g j z hj hz e4
    have five : ∀ u v w t s : Bool, u ≠ v → u ≠ w → w ≠ t → t ≠ s → v ≠ s → False :=
      by intro u v w t s; cases u <;> cases v <;> cases w <;> cases t <;> cases s <;> simp
    exact five _ _ _ _ _ r1 r2 r3 r4 r5
  · have e := a.symm.trans (e1.1.trans (e2.1.trans e3.1))
    exact G.loopless _ (e ▸ e4.2)
  · have e := (e1.1.trans e2.1).symm.trans (a.trans e4.1)
    exact G.loopless _ (e ▸ e3.2)
  · exact d4 (.inr ⟨e1.1.trans e2.1,(e4.1.trans e3.1.symm) ▸ b⟩)
  · have e := e1.1.symm.trans (a.trans (e4.1.trans e3.1.symm))
    exact G.loopless _ (e ▸ e2.2)
  · exact d5 (.inr ⟨a.symm.trans e1.1,by rw [e4.1,e2.1]; exact G.symm e3.2⟩)
  · exact d1 (.inr ⟨(a.trans e4.1).symm,(e2.1.trans e3.1) ▸ G.symm e1.2⟩)
  · exact d2 (.inl ⟨e3.1.trans e4.1.symm,(e1.1.symm.trans a) ▸ G.symm e2.2⟩)
  · have e := (a.trans e4.1).trans (e2.1.trans e3.1).symm
    exact G.loopless _ (e ▸ e1.2)
  · exact d3 (.inr ⟨e2.1.trans e3.1,by rw [← e1.1,← e4.1]; exact b⟩)
  · exact d1 (.inr ⟨(a.trans e4.1).symm,by rw [← e3.1,e1.1]; exact G.symm e2.2⟩)
  · exact d2 (.inl ⟨e3.1.trans e4.1.symm,by rw [← e2.1,← a]; exact G.symm e1.2⟩)
  · exact d1 (.inr ⟨(a.trans e4.1).symm,(e1.1.trans e2.1).symm ▸ G.symm e3.2⟩)
  · exact d4 (.inl ⟨e1.1.trans e2.1,by rw [a,e3.1]; exact e4.2⟩)
  · exact d3 (.inl ⟨e2.1.trans e3.1,(a.trans e4.1) ▸ G.symm e1.2⟩)
  · have e := e1.1.trans (e2.1.trans (e3.1.trans e4.1.symm))
    exact G.loopless _ (e ▸ b)

/-- Orient the conflict graph once for a fixed exterior paint. The
only monochromatic conflicts can then be in the exterior coordinate. -/
theorem flip_pair {G : Host} {d : Labels (Cross G)} (k : K4Free G) (seven : count d.L ≤ 7)
    (bip : Selection32.Link.Bip (inner d) d.L) (b : Paint) (sym : ∀ i j, b i j = b j i) :
    ∃ p : V → Bool, ∀ i j, d.L i → d.L j → (graph d).adj i j → p i = p j →
      d.left i = d.left j ∧ p i ≠ b (d.right i) (d.right j) := by
  by_cases h : Link.Bip (graph d) d.L
  · obtain ⟨q,g⟩ := h
    exact ⟨q,fun x y hx hy xy e => (g _ _ hx hy xy e).elim⟩
  obtain ⟨i,j,⟨p,D⟩,miss⟩ :=
    Link.exceptional_edge (triangleFree k d) seven h bip (inner_no_five k bip)
  have sameLeft : d.left i = d.left j := (D.edge.resolve_right miss).1
  let t := b (d.right i) (d.right j)
  let q := fun x => if p x then !t else t
  refine ⟨q,?_⟩
  intro x y hx hy xy eq
  have same : p x = p y := by
    cases px : p x <;> cases py : p y <;> cases ht : t <;> simp [q,px,py,ht] at eq ⊢
  rcases D.unique x y hx hy xy same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨sameLeft,by simp [q,D.pi',t]⟩
  · exact ⟨sameLeft.symm,by simp [q,D.pj',t,sym (d.right x) (d.right y)]⟩

end Erdos151.Order67.Master
