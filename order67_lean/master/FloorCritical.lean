import order67_lean.selection32.ReducedFloors
import order67_lean.comparisonfloors.Terminal
import order67_lean.reduction.TwoTriangles

/-! Edge-minimal witnesses for a failed Ramsey comparison. Deleting any
edge gives a large independent set. Removing its endpoints gives a set
of size s−1 that misses both of their neighbourhoods and dominates
every other vertex. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey

variable {F : Host} {P : Set67} {s : Nat} {x y : V}

/-- An independent set certifying the necessity of one edge. -/
def FloorPair (F : Host) (P : Set67) (s : Nat) (x y : V) : Prop :=
  ∃ I : Set67, count I + 1 = s ∧ Independent F I ∧
    (∀ v, I v → far F P x v ∧ far F P y v) ∧
    (∀ v, P v → v ≠ x → v ≠ y → ¬ I v → ∃ u, I u ∧ F.adj v u)

structure FloorCore (F : Host) (P : Set67) (s : Nat) : Prop where
  triangleFree : TF F
  bound : Bound F P s
  onSet : ∀ x y, F.adj x y → P x ∧ P y
  pair : ∀ x y, F.adj x y → FloorPair F P s x y

private theorem floor_add (cap : Bound F P s) {A : Set67} (sub : ∀ v, A v → P v)
    (ind : Independent F A) (hx : P x) (off : ¬ A x) (miss : ∀ i, A i → ¬ F.adj x i) :
    count A < s := by
  let B := fun i => A i ∨ i = x
  have ok : Independent F B := by
    rintro i j (a|rfl) (b|rfl)
    · exact ind i j a b
    · exact fun e => miss i a (F.symm e)
    · exact miss j b
    · exact F.loopless _
  have hi := cap B (fun i h => h.elim (sub i) (fun e => e.symm ▸ hx)) ok
  have le := count_disjoint_le (U := B) (S := A) (T := fun i => i = x)
    (fun _ a => .inl a) (fun _ a => .inr a) (fun _ a e => off (e ▸ a))
  rw [count_singleton] at le
  omega

private theorem pair_from_critical (tf : TF F) (cap : Bound F P s) (e : F.adj x y)
    (crit : ¬ Bound (withoutEdge F x y) P s) : FloorPair F P s x y := by
  obtain ⟨A,u⟩ := Classical.not_forall.mp crit
  obtain ⟨sub,u⟩ := Classical.not_imp.mp u
  obtain ⟨ind,size⟩ := Classical.not_imp.mp u
  have xy : x ≠ y := fun h => F.loopless _ (h ▸ e)
  have hit {i j : V} (hi : A i) (hj : A j) (adj : F.adj i j) :
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
    Classical.byContradiction fun a => ind _ _ hi hj ⟨adj,a⟩
  have both : A x ∧ A y := by
    apply Classical.byContradiction
    intro bad
    apply size
    apply cap A sub
    intro i j a b f
    rcases hit a b f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bad ⟨a,b⟩
    · exact bad ⟨b,a⟩
  let I := without (without A x) y
  have len : count I = s - 1 ∧ count I + 1 = s := by
    have u := (erase_identity both.1 F).1
    have v := (erase_identity (P := without A x) ⟨both.2,Ne.symm xy⟩ F).1
    have le := cap (without A x) (fun i t => sub i t.1) (by
      intro i j a b f
      exact (hit a.1 b.1 f).elim (fun p => a.2 p.1) (fun p => b.2 p.2))
    unfold I
    omega
  have independent : Independent F I := fun _ _ a b f =>
    (hit a.1.1 b.1.1 f).elim (fun p => a.1.2 p.1) (fun p => a.2 p.1)
  have inside (v : V) (t : I v) : far F P x v ∧ far F P y v :=
    ⟨⟨sub _ t.1.1,t.1.2,fun f => (hit both.1 t.1.1 f).elim (fun p => t.2 p.2) (fun p => t.1.2 p.2)⟩,
     ⟨sub _ t.1.1,t.2,fun f => (hit both.2 t.1.1 f).elim (fun p => t.2 p.2) (fun p => t.1.2 p.2)⟩⟩
  refine ⟨I,len.2,independent,inside,?_⟩
  intro v hv vx vy out
  apply Classical.byContradiction
  intro no
  have block (z : V) (hz : P z) (vz : v ≠ z) (ne : ¬ F.adj v z)
      (farz : ∀ i, I i → far F P z i) : False := by
    let B := fun i => I i ∨ i = z
    have ok : Independent F B := by
      rintro i j (a|rfl) (b|rfl)
      · exact independent _ _ a b
      · exact fun f => (farz _ a).2.2 (F.symm f)
      · exact (farz _ b).2.2
      · exact F.loopless _
    have lt := floor_add (A := B) cap
      (fun i h => h.elim (fun t => (farz _ t).1) (fun t => t.symm ▸ hz))
      ok hv (fun h => h.elim out vz)
      (fun i h f => h.elim (fun t => no ⟨i,t,f⟩) (fun t => ne (t ▸ f)))
    have le := count_disjoint_le (U := B) (S := I) (T := fun i => i = z)
      (fun _ a => .inl a) (fun _ a => .inr a) (fun _ a => (farz _ a).2.1)
    rw [count_singleton] at le
    omega
  by_cases adj : F.adj v x
  · exact block y (sub y both.2) vy (fun f => tf v x y ⟨adj,e,F.symm f⟩) (fun i h => (inside i h).2)
  exact block x (sub x both.1) vx adj (fun i h => (inside i h).1)

theorem floor_minimise (tf : TF F) (cap : Bound F P s) :
    ∃ H, FloorCore H P s ∧ mass H P P ≤ mass F P P := by
  have ok : Bound (cut F P) P s := fun S sub ind =>
    cap S sub fun i j a b e => ind i j a b ⟨e,sub _ a,sub _ b⟩
  obtain ⟨H,⟨sub,b⟩,least⟩ := minimise (fun J => pairs J.adj)
    (fun J => Sub J (cut F P) ∧ Bound J P s) (cut F P) ⟨fun _ _ e => e,ok⟩
  have inc : Sub H F := fun _ _ e => (sub e).1
  have free : TF H := fun i j k t => tf i j k (t.mono inc)
  refine ⟨H,⟨free,b,fun _ _ e => (sub e).2,?_⟩,?_⟩
  · intro x y e
    apply pair_from_critical free b e
    intro h
    have le : Sub (withoutEdge H x y) H := fun _ _ t => t.1
    exact least _ ⟨le.trans sub,h⟩ (le.proper_iff.mp fun back =>
      (back e).2 (.inl ⟨rfl,rfl⟩))
  apply Exterior41.total_le
  intro i
  have le : into H P i ≤ into F P i := count_mono fun _ h => ⟨h.1,inc h.2⟩
  by_cases hi : P i <;> simp [keep,hi,le]

end Erdos151.Order67.Master
