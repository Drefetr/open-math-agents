import order67_lean.reduction.Basic

/-! Colouring an edge with at most one triangle, on an arbitrary spanning graph.
All common neighbours in these lemmas belong to the witness graph itself. -/

namespace Erdos151.Order67.Reduction

variable {V : Type} {Q : Graph V} {x y : V}

private def samePair (x y i j : V) : Prop :=
  (i = x ∧ j = y) ∨ (i = y ∧ j = x)

private theorem samePair.flip {i j : V} : samePair x y i j → samePair x y j i
  | .inl ⟨a,b⟩ => .inr ⟨b,a⟩
  | .inr ⟨a,b⟩ => .inl ⟨b,a⟩

/-- Remove both orientations of a single edge, keeping all vertices. -/
def withoutEdge (Q : Graph V) (x y : V) : Graph V where
  adj i j := Q.adj i j ∧ ¬ samePair x y i j
  symm := fun h => ⟨Q.symm h.1, fun e => h.2 e.flip⟩
  loopless := fun i h => Q.loopless i h.1

/-- With at most one common neighbour, choose the opposite colour to its spoke
at `x`. This leaves the colouring of every remaining edge unchanged. -/
theorem Good.restore_edge {c : V → V → Bool} (h : Good (withoutEdge Q x y) c)
    (one : ∀ u v, Q.adj x u → Q.adj y u → Q.adj x v → Q.adj y v → u = v) :
    ∃ f, Good Q f ∧ ∀ i j, (withoutEdge Q x y).adj i j → f i j = c i j := by
  classical
  have choose : ∃ b : Bool, ∀ z, Q.adj x z → Q.adj y z → c x z ≠ b := by
    by_cases t : Common Q x y
    · obtain ⟨u,ux,uy⟩ := t
      refine ⟨!(c x u), fun z xz yz => ?_⟩
      rw [one z u xz yz (Q.symm ux) (Q.symm uy)]
      cases c x u <;> decide
    · exact ⟨false, fun z xz yz => (t ⟨z,Q.symm xz,Q.symm yz⟩).elim⟩
  obtain ⟨b,opp⟩ := choose
  let f (i j : V) := if samePair x y i j then b else c i j
  have keep (i j : V) (e : (withoutEdge Q x y).adj i j) : f i j = c i j :=
    if_neg e.2
  have fs (i j : V) : f i j = f j i := by
    by_cases p : samePair x y i j
    · exact (if_pos p).trans (if_pos p.flip).symm
    · exact (if_neg p).trans ((h.1 i j).trans (if_neg (mt samePair.flip p)).symm)
  have spoke (k : V) (xk : Q.adj x k) (yk : Q.adj y k) : f x k ≠ b := by
    have diff : ¬ samePair x y x k := by
      rintro (⟨_,rfl⟩ | ⟨_,rfl⟩)
      · exact Q.loopless _ yk
      · exact Q.loopless _ xk
    rw [keep x k ⟨xk,diff⟩]
    exact opp k xk yk
  have bad (i j k : V) (jk : Q.adj j k) (ki : Q.adj k i)
      (p : samePair x y i j) (a : f i j = f j k) (d : f j k = f k i) : False := by
    have col : f i j = b := if_pos p
    rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact spoke k (Q.symm ki) jk ((fs _ _).trans ((a.trans d).symm.trans col))
    · exact spoke k jk (Q.symm ki) (a.symm.trans col)
  refine ⟨f,⟨fs,?_⟩,keep⟩
  rintro i j k ij jk ki ⟨a,d⟩
  by_cases p : samePair x y i j
  · exact bad i j k jk ki p a d
  by_cases q : samePair x y j k
  · exact bad j k i ki ij q d (a.trans d).symm
  by_cases r : samePair x y k i
  · exact bad k i j ij jk r (a.trans d).symm a
  rw [keep i j ⟨ij,p⟩, keep j k ⟨jk,q⟩] at a
  rw [keep j k ⟨jk,q⟩, keep k i ⟨ki,r⟩] at d
  exact h.2 i j k ⟨ij,p⟩ ⟨jk,q⟩ ⟨ki,r⟩ ⟨a,d⟩

/-- Every edge of a minimal noncolourable graph has two distinct triangle
completions in that graph, without any high-count or clique hypothesis. -/
theorem Minimal.two_triangles (m : Minimal Q) {x y : V} (e : Q.adj x y) :
    ∃ u v, u ≠ v ∧ Q.adj x u ∧ Q.adj y u ∧ Q.adj x v ∧ Q.adj y v := by
  obtain ⟨c,h⟩ := m.2 (withoutEdge Q x y) (fun _ _ t => t.1)
    (fun s => (s e).2 (.inl ⟨rfl,rfl⟩))
  apply Classical.byContradiction
  intro few
  obtain ⟨f,hf,_⟩ := h.restore_edge (fun u v xu yu xv yv =>
    Classical.byContradiction fun ne => few ⟨u,v,ne,xu,yu,xv,yv⟩)
  exact m.1 ⟨f,hf⟩

end Erdos151.Order67.Reduction
