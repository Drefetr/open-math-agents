import order67_lean.reduction.Signing
import order67_lean.reduction.TwoTriangles

/-! A single signing step removes exactly the negative edges. -/

namespace Erdos151.Order67.Reduction

variable {V : Type} {G Q : Graph V} {s : Sign V} {x y z : V}

/-- A minimal graph inside a host is automatically inside its ambient marks. -/
theorem Minimal.witness (m : Minimal Q) (le : Sub Q G) : Witness G Q := by
  refine ⟨?_,m⟩
  intro i j e
  obtain ⟨k,_,_,ki,kj,_⟩ := m.two_triangles e
  exact ⟨le e,k,G.symm (le ki),G.symm (le kj)⟩

namespace Admissible

variable (a : Admissible (marked G) s)

def trim (a : Admissible (marked G) s) : Graph V where
  adj i j := G.adj i j ∧ s i j ≠ some false
  symm := fun {i j} h => ⟨G.symm h.1,fun e => h.2 ((a.symm i j).trans e)⟩
  loopless := fun i e => G.loopless i e.1

theorem trim_sub : Sub a.trim G := fun _ _ e => e.1

theorem trim_marked : Sub (marked a.trim) (marked G) := a.trim_sub.marked_mono

theorem trim_bare (h : Bare G x y) : Bare a.trim x y := by
  refine ⟨⟨h.1,fun f => h.2 (a.support f).2⟩,?_⟩
  rintro ⟨w,wx,wy⟩
  exact h.2 ⟨w,wx.1,wy.1⟩

theorem untouched (t : Tri G x y z) (hn : ¬ Has s false x y z) :
    Tri a.trim x y z :=
  ⟨⟨t.1,fun e => hn (.inl e)⟩,⟨t.2.1,fun e => hn (.inr (.inl e))⟩,
    ⟨t.2.2,fun e => hn (.inr (.inr e))⟩⟩

theorem no_negative (t : Tri a.trim x y z) : ¬ Has s false x y z := by
  rintro (h|h|h)
  · exact t.1.2 h
  · exact t.2.1.2 h
  · exact t.2.2.2 h

theorem positive_bare (e : s x y = some true) : Bare a.trim x y := by
  have keep : a.trim.adj x y := ⟨(a.support e).1,by simp [e]⟩
  refine ⟨keep,?_⟩
  rintro ⟨w,wx,wy⟩
  have t : Tri a.trim x y w := ⟨keep,a.trim.symm wy,wx⟩
  exact a.no_negative t ((a.mixed x y w (t.mono a.trim_sub).marked_tri).mpr (.inl e))

theorem destroyed (t : Tri G x y z) (gone : ¬ Tri a.trim x y z) :
    (s x y = some true ∧ Bare a.trim x y) ∨
    (s y z = some true ∧ Bare a.trim y z) ∨
    (s z x = some true ∧ Bare a.trim z x) := by
  have neg : Has s false x y z := Classical.byContradiction (fun no => gone (a.untouched t no))
  rcases (a.mixed x y z t.marked_tri).mp neg with h|h|h
  · exact .inl ⟨h,a.positive_bare h⟩
  · exact .inr (.inl ⟨h,a.positive_bare h⟩)
  · exact .inr (.inr ⟨h,a.positive_bare h⟩)

theorem trim_safe {S : V → Prop} (h : Safe a.trim S) : Safe G S := by
  refine ⟨?_,fun i hi j hj e => h.2 i hi j hj (a.trim_bare e)⟩
  intro i hi j hj k hk t
  rcases a.destroyed t (h.1 i hi j hj k hk) with p|p|p
  · exact h.2 i hi j hj p.2
  · exact h.2 j hj k hk p.2
  · exact h.2 k hk i hi p.2

theorem trim_strict : ∃ i j, G.adj i j ∧ ¬ a.trim.adj i j := by
  obtain ⟨i,j,b,h⟩ := a.nonempty
  obtain ⟨ij,k,ki,kj⟩ := a.support h
  have t : Tri G i j k := ⟨ij,G.symm kj,ki⟩
  have neg : Has s false i j k := by
    cases b
    · exact .inl h
    · exact (a.mixed i j k t.marked_tri).mpr (.inl h)
  rcases neg with f|f|f
  · exact ⟨i,j,ij,fun e => e.2 f⟩
  · exact ⟨j,k,G.symm kj,fun e => e.2 f⟩
  · exact ⟨k,i,ki,fun e => e.2 f⟩

/-- The same labelled minimal subgraphs in both directions. -/
theorem trim_witness_iff : Witness a.trim Q ↔ Witness G Q := by
  refine ⟨fun h => h.mono a.trim_marked,?_⟩
  intro h
  apply h.2.witness
  intro i j e
  exact ⟨(h.1 e).1,by rw [h.2.avoids h.1 a e]; simp⟩

end Admissible
end Erdos151.Order67.Reduction
