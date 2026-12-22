import order67_lean.reduction.NormalForm

/-! Concrete checks on two disjoint triangles. The general proofs do not use
these examples. Only the three-element facts are decided by kernel reduction. -/

namespace Erdos151.Order67.Reduction.Sanity

abbrev Vertex := Bool × Fin 3

def host : Graph Vertex where
  adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := fun h => ⟨h.1.symm,Ne.symm h.2⟩
  loopless := fun _ h => h.2 rfl

private def colour (i j : Fin 3) : Bool := decide (i = 0 ∨ j = 0)

def signs (u v : Vertex) : Option Bool :=
  if u.1 = true ∧ v.1 = true ∧ u.2 ≠ v.2 then some (colour u.2 v.2) else none

private theorem mixed_three : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
    ((colour i j = false ∨ colour j k = false ∨ colour k i = false) ↔
     (colour i j = true ∨ colour j k = true ∨ colour k i = true)) := by decide

theorem admissible : Admissible (marked host) signs := by
  refine ⟨?_,?_,?_,(true,1),(true,2),false,rfl⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    have comm : ∀ i j, colour i j = colour j i := by decide
    cases a <;> cases b <;> simp [signs,ne_comm,comm i j]
  · rintro ⟨a,i⟩ ⟨b,j⟩ d h
    have third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    unfold signs at h
    split at h
    · rename_i valid
      obtain ⟨k,ki,kj⟩ := third i j valid.2.2
      exact ⟨⟨valid.1.trans valid.2.1.symm,valid.2.2⟩,(true,k),
        ⟨valid.1.symm,ki⟩,⟨valid.2.1.symm,kj⟩⟩
    · contradiction
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩ t
    obtain ⟨⟨ab,ij⟩,⟨bc,jk⟩,_,ki⟩ := t.mono (marked_sub host)
    change a = b at ab
    change b = c at bc
    subst b c
    cases a
    · simp [Has,signs]
    · simpa [Has,signs,ij,jk,ki] using mixed_three i j k ij jk ki

theorem untouched : Tri admissible.trim (false,0) (false,1) (false,2) :=
  admissible.untouched ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩
    (by simp [Has,signs])

theorem destroyed :
    Tri host (true,0) (true,1) (true,2) ∧
    ¬ Tri admissible.trim (true,0) (true,1) (true,2) ∧
    Bare admissible.trim (true,0) (true,1) ∧ Bare admissible.trim (true,2) (true,0) :=
  ⟨⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩,fun t => t.2.1.2 rfl,
    admissible.positive_bare rfl,admissible.positive_bare rfl⟩

theorem gap : Gap host (false,0) (true,0) :=
  ⟨by decide,fun e => Bool.false_ne_true e.1,
    fun ⟨_,a,b⟩ => Bool.false_ne_true (a.1.symm.trans b.1)⟩

theorem bare_addition : Bare gap.fill (false,0) (true,0) ∧
    marked gap.fill = marked host ∧
    (∀ i j k, Tri gap.fill i j k ↔ Tri host i j k) :=
  ⟨gap.fill_bare,gap.fill_marked,fun _ _ _ => gap.fill_tri_iff⟩

def twoVertices (b : Bool) : Vertex := (true,if b then 2 else 1)

theorem inherited_only :
    (pull (marked host) twoVertices).adj false true ∧
    ¬ (marked (pull host twoVertices)).adj false true := by
  refine ⟨admissible.support (b := false) rfl,?_⟩
  rintro ⟨_,b,h,k⟩
  cases b
  · exact (pull host twoVertices).loopless false h
  · exact (pull host twoVertices).loopless true k

end Erdos151.Order67.Reduction.Sanity
