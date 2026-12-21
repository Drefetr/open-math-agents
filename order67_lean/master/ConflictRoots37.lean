import order67_lean.master.Conflict37
import order67_lean.master.ConflictSwap37

/-! At degree twelve each zero or double supports a nonempty disjoint
group of outsiders. Two such groups would gain two vertices in a
simultaneous exchange unless they have a conflict. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x i j u : V}

theorem zero_low (done : Complete G) (pure : degree G x = Reduction.bareDegree G x)
    (off : ∀ y, high G y → degree G y = Reduction.bareDegree G y)
    (u : V) (hu : Pure.zeros G x u) : low G x u := by
  refine ⟨⟨hu.1,hu.2.1⟩,?_⟩
  intro hi
  obtain ⟨y,xy,uy⟩ := done x u hu.1.symm hu.2.1
  exact hu.2.2 ⟨y,Pure.anchor pure (G.symm xy),Pure.bare_rev
    (Pure.anchor (off u hi) (G.symm uy))⟩

def roots (G : Host) (x : V) : Set67 :=
  fun i => Pure.zeros G x i ∨ doubles G x i

def clan (G : Host) (x i : V) : Set67 :=
  fun u => (Pure.zeros G x i ∧ u = i) ∨ (doubles G x i ∧ Pure.single G x i u)

theorem card_roots (G : Host) (x : V) :
    count (roots G x) = noContact G x + count (doubles G x) := by
  apply Nat.le_antisymm
  · exact count_cover_le (fun _ h => h)
  exact count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ a b => a.2.1 b.1.1)

theorem clan_low (zero : ∀ u, Pure.zeros G x u → low G x u)
    (h : clan G x i u) : low G x u :=
  h.elim (fun z => z.2.symm ▸ zero _ z.1) (fun s => s.2.1)

theorem clan_apart (a : clan G x i u) (b : clan G x j u) : i = j := by
  rcases a with ⟨z,rfl⟩|⟨d,s⟩ <;> rcases b with ⟨w,rfl⟩|⟨e,t⟩
  · rfl
  · exact False.elim (z.2.2 ⟨_,e.1,Pure.bare_rev t.2.2.2⟩)
  · exact False.elim (w.2.2 ⟨_,d.1,Pure.bare_rev s.2.2.2⟩)
  exact single_only t d.1.1 s.2.2.2

private theorem clan_ind (h : roots G x i) : Independent G (clan G x i) := by
  rcases h with z|d
  · have eq (v) (q : clan G x i v) : v = i :=
      q.elim (fun e => e.2) (fun t => False.elim (z.2.1 t.1.1.1))
    intro u v a b
    rw [eq u a,eq v b]
    exact G.loopless i
  exact single_ind (y := i) fun _ q =>
    q.elim (fun z => False.elim (z.1.2.1 d.1.1)) (fun t => t.2)

private theorem clan_only (h : clan G x i u) (e : Reduction.Bare G x j)
    (b : Reduction.Bare G u j) : j = i := by
  rcases h with ⟨z,rfl⟩|⟨_,s⟩
  · exact False.elim (z.2.2 ⟨_,e,Pure.bare_rev b⟩)
  exact single_only s e.1 b

private theorem gain {S : Set67} (h : roots G x i) (sub : ∀ v, S v → Reduction.Bare G x v) :
    count S + 1 ≤ count (fun v => S v ∧ v ≠ i) + count (clan G x i) := by
  rcases h with z|d
  · have a : count S ≤ count (fun v => S v ∧ v ≠ i) :=
      count_mono fun v q => ⟨q,fun e => z.2.1 (e ▸ (sub v q).1)⟩
    have b : count (fun v => v = i) ≤ count (clan G x i) :=
      count_mono fun _ e => Or.inl ⟨z,e⟩
    rw [count_singleton] at b
    omega
  have a : count S ≤ count (fun v => S v ∧ v ≠ i) + count (fun v => v = i) := by
    refine count_cover_le fun v q => ?_
    by_cases e : v = i
    · exact Or.inr e
    exact Or.inl ⟨q,e⟩
  rw [count_singleton] at a
  have b : count (Pure.single G x i) ≤ count (clan G x i) :=
    count_mono fun _ e => Or.inr ⟨d,e⟩
  rw [d.2] at b
  omega

theorem clan_hit (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (a : roots G x i) (b : roots G x j) (ne : i ≠ j) :
    ∃ u, clan G x i u ∧ ∃ v, clan G x j v ∧ pair G x u v := by
  apply Classical.byContradiction
  intro absent
  let S := fun v => Reduction.Bare G x v ∧ v ≠ i
  let A := fun v => S v ∧ v ≠ j
  have out {l v : V} (q : clan G x l v) : ¬ G.adj x v := by
    rcases q with ⟨z,rfl⟩|⟨_,s⟩
    · exact z.2.1
    exact s.1.1.2
  have large : Reduction.bareDegree G x + 1 ≤ count S + count (clan G x i) :=
    gain a (fun _ q => q)
  have more : count S + 1 ≤ count A + count (clan G x j) := gain b (fun _ q => q.1)
  have small := exchange cap (A := A) (x := x) (fun _ q => q.1.1) (clan_ind b) (clan_ind a)
    (fun _ q => out q) (fun _ q => out q) (fun _ l r => ne (clan_apart l r))
    (fun _ q _ e t => e.2 (clan_only q e.1.1 t))
    (fun _ q _ e t => e.1.2 (clan_only q e.1.1 t))
    (fun u q v r t => absent ⟨u,q,v,r,t⟩)
  omega

end Erdos151.Order67.Master.Conflict37
