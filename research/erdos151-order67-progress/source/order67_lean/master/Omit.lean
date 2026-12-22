import order67_lean.master.OmitConflict

/-! Simultaneous omission on an inherited restriction. The comparison
graphs use the original marked edges and the same good colouring on all
surviving triangles, including edges whose marking witness was deleted. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Omit
open scoped Classical
set_option maxRecDepth 10000

variable {G Q : Host} {S : Set67} {c : Paint} {L : Int}

private def retain (Q : Host) (A : Finset Edge) : Host where
  adj x y := Q.adj x y ∧ key x y ∉ A
  symm := fun {x y} h => ⟨Q.symm h.1,by rw [key_swap]; exact h.2⟩
  loopless := fun x h => Q.loopless x h.1

private theorem retain_count (A : Finset Edge) (sub : A ⊆ edgeSet Q) :
    edges (retain Q A) + A.card = edges Q := by
  have eq : edgeSet (retain Q A) = edgeSet Q \ A := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [edgeSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,retain]
    by_cases lt : x < y <;> simp [key,lt]
  rw [← edge_count,← edge_count,eq]
  exact_mod_cast Finset.card_sdiff_add_card_eq_card sub

private theorem internal_mass (Q : Host) (S : Set67)
    (closed : ∀ {x y}, Q.adj x y → S x ∧ S y) : mass Q S S = 2 * edges Q := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro x
  by_cases sx : S x
  · have same : into Q S x = degree Q x :=
      Nat.le_antisymm (count_mono fun _ e => e.2) (count_mono fun _ e => ⟨(closed e).2,e⟩)
    simp [keep,sx,same]
  · have zero : degree Q x = 0 := count_empty fun _ e => sx (closed e).1
    simp [keep,sx,zero]

theorem inherited_mass_eq (G : Host) (S : Set67) :
    mass (inherited G S) S S = mass (marked G) S S := by
  rw [internal_mass (inherited G S) S (fun h => h.2),← twice_edges,← sum_degree]
  apply total_congr
  intro x
  by_cases sx : S x
  · have same : degree (inherited G S) x = into (marked G) S x := inside_degree sx
    simp [keep,sx,same]
  · have zero : degree (inherited G S) x = 0 := count_empty fun _ e => sx e.2.1
    simp [keep,sx,zero]

private theorem remaining_pair (good : Good Q c) {A : Finset Edge} (sub : A ⊆ eligible Q c)
    (ind : ∀ p ∈ A, ∀ q ∈ A, ¬ conflict Q p q)
    {x y z : V} (t : Tri Q x y z) (h : key x y ∈ A) (b : Bool) :
    ((retain Q A).adj y z ∧ c y z = b) ∨ ((retain Q A).adj z x ∧ c z x = b) := by
  have diff := safe_edge good t (sub h)
  have first : (retain Q A).adj y z :=
    ⟨t.2.1,fun w => ind _ h _ w ⟨y,x,z,⟨Q.symm t.1,Q.symm t.2.2,Q.symm t.2.1⟩,
      key_swap x y,rfl⟩⟩
  have second : (retain Q A).adj z x :=
    ⟨t.2.2,fun w => ind _ h _ w ⟨x,y,z,t,rfl,key_swap z x⟩⟩
  have eq : c y z = b ∨ c z x = b :=
    (show ∀ i j d : Bool, i ≠ j → i = d ∨ j = d by decide) _ _ _ diff
  exact eq.imp (fun e => ⟨first,e⟩) (fun e => ⟨second,e⟩)

private theorem trim_omissions (good : Good (inherited G S) c) {A : Finset Edge}
    (sub : A ⊆ eligible (inherited G S) c)
    (ind : ∀ p ∈ A, ∀ q ∈ A, ¬ conflict (inherited G S) p q) :
    Trim.Valid G S (retain (inherited G S) A) c := by
  refine ⟨fun _ _ h => h.1.1,good.1,?_⟩
  intro x y z sx sy sz t b
  have inside : Tri (inherited G S) x y z :=
    ⟨⟨t.mark,sx,sy⟩,⟨t.rotate.mark,sy,sz⟩,⟨t.rotate.rotate.mark,sz,sx⟩⟩
  by_cases xy : key x y ∈ A
  · exact .inr (remaining_pair good sub ind inside xy b)
  by_cases yz : key y z ∈ A
  · rcases remaining_pair good sub ind inside.rotate yz b with a|a
    · exact .inr (.inr a)
    exact .inl a
  by_cases zx : key z x ∈ A
  · rcases remaining_pair good sub ind inside.rotate.rotate zx b with a|a
    · exact .inl a
    exact .inr (.inl a)
  rcases (Trim.untrimmed good).both x y z sx sy sz t b with a|a|a
  · exact .inl ⟨⟨inside.1,xy⟩,a.2⟩
  · exact .inr (.inl ⟨⟨inside.2.1,yz⟩,a.2⟩)
  exact .inr (.inr ⟨⟨inside.2.2,zx⟩,a.2⟩)

/-- At surplus thresholds 1, 3, 6 and 9 one may omit at least
one, two, three and four edges respectively, simultaneously. -/
theorem simultaneous_omit (k : K4Free G) (good : Good (inherited G S) c)
    (h : L ≤ edges (inherited G S) - triangles (inherited G S)) :
    ∃ D : Host, Trim.Valid G S D c ∧
      2 * omitGain L ≤ mass (inherited G S) S S - mass D S S := by
  have free : K4Free (inherited G S) := k.mono fun _ _ e => e.1.1
  obtain ⟨A,sub,big,ind⟩ := choose_omissions free good h
  refine ⟨retain (inherited G S) A,trim_omissions good sub ind,?_⟩
  have inc : A ⊆ edgeSet (inherited G S) := fun _ w => (Finset.mem_sdiff.mp (sub w)).1
  have count := retain_count A inc
  rw [internal_mass (inherited G S) S (fun e => e.2),
    internal_mass (retain (inherited G S) A) S (fun e => e.1.2)]
  omega

theorem simultaneous_omit_marked (k : K4Free G) (good : Good (inherited G S) c)
    (h : L ≤ edges (inherited G S) - triangles (inherited G S)) :
    ∃ D : Host, Trim.Valid G S D c ∧
      2 * omitGain L ≤ mass (marked G) S S - mass D S S := by
  rw [← inherited_mass_eq]
  exact simultaneous_omit k good h

end Erdos151.Order67.Master
