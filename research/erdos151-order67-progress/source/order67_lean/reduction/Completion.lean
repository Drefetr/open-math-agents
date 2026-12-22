import order67_lean.reduction.Signing

/-! A single completion step adds one bare edge and no triangles. -/

namespace Erdos151.Order67.Reduction

variable {V : Type} {G : Graph V} {x y z : V}

/-- Every edge of a four-clique lies in a triangle of that clique. -/
theorem k4free_marked_iff : K4Free (marked G) ↔ K4Free G := by
  refine ⟨?_,fun h => h.mono (marked_sub G)⟩
  intro h v i j k vi vj vk t
  exact h v i j k ⟨vi,j,G.symm vj,G.symm t.1⟩
    ⟨vj,k,G.symm vk,G.symm t.2.1⟩ ⟨vk,i,G.symm vi,G.symm t.2.2⟩ t.marked_tri

structure Gap (G : Graph V) (x y : V) : Prop where
  ne : x ≠ y
  missing : ¬ G.adj x y
  apart : ¬ Common G x y

namespace Gap

variable (p : Gap G x y)

def fill (p : Gap G x y) : Graph V where
  adj i j := G.adj i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  symm := by
    rintro i j (h|⟨a,b⟩|⟨a,b⟩)
    · exact .inl (G.symm h)
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inr (.inl ⟨b,a⟩)
  loopless := by
    rintro i (h|⟨a,b⟩|⟨a,b⟩)
    · exact G.loopless i h
    · exact p.ne (a.symm.trans b)
    · exact p.ne (b.symm.trans a)

theorem sub_fill : Sub G p.fill := fun _ _ e => .inl e

theorem fill_bare : Bare p.fill x y := by
  refine ⟨.inr (.inl ⟨rfl,rfl⟩),?_⟩
  rintro ⟨w,wx,wy⟩
  have nx : w ≠ x := fun h => p.fill.loopless x (h ▸ wx)
  have ny : w ≠ y := fun h => p.fill.loopless y (h ▸ wy)
  have old {i : V} (e : p.fill.adj w i) : G.adj w i := by
    rcases e with e|e|e
    · exact e
    · exact (nx e.1).elim
    · exact (ny e.1).elim
  exact p.apart ⟨w,old wx,old wy⟩

private theorem old_edge {i j k : V} (t : Tri p.fill i j k) : G.adj i j := by
  rcases t.1 with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (p.fill_bare.2 t.mark.2).elim
  · obtain ⟨w,a,b⟩ := t.mark.2
    exact (p.fill_bare.2 ⟨w,b,a⟩).elim

theorem fill_tri_iff {i j k : V} : Tri p.fill i j k ↔ Tri G i j k :=
  ⟨fun t => ⟨p.old_edge t,p.old_edge t.rotate,p.old_edge t.rotate.rotate⟩,
    fun t => t.mono p.sub_fill⟩

theorem fill_marked : marked p.fill = marked G := by
  refine Graph.ext ?_ p.sub_fill.marked_mono
  rintro i j ⟨e,k,ki,kj⟩
  exact (p.fill_tri_iff.mp ⟨e,p.fill.symm kj,ki⟩).mark

theorem keep_bare {i j : V} (h : Bare G i j) : Bare p.fill i j := by
  refine ⟨p.sub_fill h.1,fun w => ?_⟩
  have m : (marked p.fill).adj i j := ⟨p.sub_fill h.1,w⟩
  rw [p.fill_marked] at m
  exact h.2 m.2

theorem fill_k4free (h : K4Free G) : K4Free p.fill := by
  rw [← k4free_marked_iff,p.fill_marked,k4free_marked_iff]
  exact h

theorem fill_safe {S : V → Prop} (h : Safe p.fill S) : Safe G S :=
  ⟨fun i hi j hj k hk t => h.1 i hi j hj k hk (t.mono p.sub_fill),
    fun i hi j hj b => h.2 i hi j hj (p.keep_bare b)⟩

theorem fill_noSigning_iff : NoSigning p.fill ↔ NoSigning G := by
  unfold NoSigning
  rw [p.fill_marked]

end Gap
end Erdos151.Order67.Reduction
