import Three92

namespace Erdos151.RamseyRelative.Gap.Return92
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
variable {α : Type} {d : Enumeration α} {P : α → α → Prop} {p : Nat}

def rows3 (A B C : α → Prop) : Fin 3 → α → Prop
  | 0 => A
  | 1 => B
  | 2 => C

/-- On three independent new sites, the only nontrivial tests are
the three pairs and the whole set. -/
theorem three_rows (g : Good d p P) {A B C : α → Prop}
    (a : Independent P A) (b : Independent P B) (c : Independent P C)
    (test : ∀ I, Independent P I →
      (Apart I A → Apart I B → d.card I + 1 ≤ p) ∧
      (Apart I A → Apart I C → d.card I + 1 ≤ p) ∧
      (Apart I B → Apart I C → d.card I + 1 ≤ p) ∧
      (Apart I A → Apart I B → Apart I C → d.card I + 2 ≤ p)) :
    Raised d P p (rows3 A B C) := by
  refine ⟨graph_host g.1 ⟨fun _ _ e => e, fun _ e => e⟩, triangle_iff.mpr
    ⟨g.2.1, fun _ _ _ _ _ _ e => False.elim e, ?_, fun _ _ e => False.elim e⟩,
    cap_iff.mpr ?_⟩
  · intro i
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
  · intro S I _ hi miss
    obtain ⟨ab,ac,bc,abc⟩ := test I hi
    have base := g.2.2 I (fun _ _ => trivial) hi
    have pab (x : S 0) (y : S 1) := ab (miss 0 x) (miss 1 y)
    have pac (x : S 0) (z : S 2) := ac (miss 0 x) (miss 2 z)
    have pbc (y : S 1) (z : S 2) := bc (miss 1 y) (miss 2 z)
    have pall (x : S 0) (y : S 1) (z : S 2) := abc (miss 0 x) (miss 1 y) (miss 2 z)
    have labels : (indices 3).labels = [0,1,2] := by decide
    unfold Enumeration.card
    rw [labels]
    simp only [Direct.weight_cons, Direct.weight_nil]
    change d.card I + _ ≤ _
    by_cases x : S 0 <;> by_cases y : S 1 <;> by_cases z : S 2 <;>
      simp [x,y,z] at pab pac pbc pall ⊢ <;> omega

private theorem more (g : Good d p P) (v : α) {I : α → Prop}
    (hi : Independent P I) (miss : Apart I (P v)) (out : ¬ I v) :
    d.card I + 1 ≤ p := by
  rw [← d.counts v I out]
  exact g.2.2 _ (fun _ _ => trivial) (ind_insert g.1.symm v (g.1.irr v) hi miss)

/-- The two open neighbourhoods can both be enlarged independently.
A common top avoiding both enlarged rows is compulsory. -/
theorem common_top (g : Good d p P)
    (ban : ∀ R : Fin 3 → α → Prop, ¬ Raised d P p R)
    {x y : α} (ne : x ≠ y) (xy : ¬ P x y)
    {A B : α → Prop} (a : Independent P A) (b : Independent P B)
    (ax : Inside (P x) A) (by' : Inside (P y) B) :
    ∃ I, Independent P I ∧ d.card I = p ∧ I x ∧ I y ∧ Apart I A ∧ Apart I B := by
  let C := fun z => z = x ∨ z = y
  have c : Independent P C := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact g.1.irr _
    · exact xy
    · exact fun e => xy (g.1.symm _ _ e)
    · exact g.1.irr _
  apply Classical.byContradiction
  intro none
  apply ban (rows3 A B C)
  apply three_rows g a b c
  intro I hi
  have clearX (ha : Apart I A) : Apart I (P x) := fun u iu e => ha u iu (ax u e)
  have clearY (hb : Apart I B) : Apart I (P y) := fun u iu e => hb u iu (by' u e)
  have noX (hc : Apart I C) : ¬ I x := fun k => hc _ k (.inl rfl)
  have noY (hc : Apart I C) : ¬ I y := fun k => hc _ k (.inr rfl)
  refine ⟨?_, fun ha hc => more g x hi (clearX ha) (noX hc),
    fun hb hc => more g y hi (clearY hb) (noY hc), ?_⟩
  · intro ha hb
    by_cases h : d.card I + 1 ≤ p
    · exact h
    have := g.2.2 _ (fun _ _ => trivial) hi
    exact (none ⟨I,hi,by omega,
      Classical.byContradiction (fun nx => h (more g x hi (clearX ha) nx)),
      Classical.byContradiction (fun ny => h (more g y hi (clearY hb) ny)), ha,hb⟩).elim
  · intro ha hb hc
    have added := ind_insert g.1.symm x (g.1.irr x) hi (clearX ha)
    have h := more g y added (by
      rintro _ (rfl|iu)
      · exact fun e => xy (g.1.symm _ _ e)
      · exact clearY hb _ iu) (by
      rintro (e|iy)
      · exact ne e.symm
      · exact noY hc iy)
    rwa [d.counts x I (noX hc)] at h

theorem pair_rigidity (g : Good d p P) (crit : Critical d p P)
    (size : d.card allV = M p) (large : 4*p < M p) (hp : 3 ≤ p)
    (tight : M (2*p+1) = 2*M p + p + 5)
    {x y : α} (ne : x ≠ y) (xy : ¬ P x y) :
    (∃ z, P x z ∧ P y z) ∧
    (∃ I, Independent P I ∧ d.card I = p ∧ I x ∧ I y) := by
  have ban := no_triple g crit size large hp tight
  have row (v : α) : Independent P (P v) :=
    fun a b va vb ab => g.2.1 v a b trivial trivial trivial va ab (g.1.symm _ _ vb)
  have sub (v : α) : Inside (P v) (P v) := fun _ h => h
  constructor
  · apply Classical.byContradiction
    intro none
    have plus := ind_insert g.1.symm y (g.1.irr y) (row x) (fun z xz yz => none ⟨z,xz,yz⟩)
    obtain ⟨_,_,_,_,iy,ha,_⟩ := common_top g ban ne xy plus (row y)
      (fun _ h => .inr h) (sub y)
    exact ha _ iy (.inl rfl)
  · obtain ⟨I,hi,sz,ix,iy,_⟩ := common_top g ban ne xy (row x) (row y) (sub x) (sub y)
    exact ⟨I,hi,sz,ix,iy⟩

end Erdos151.RamseyRelative.Gap.Return92
