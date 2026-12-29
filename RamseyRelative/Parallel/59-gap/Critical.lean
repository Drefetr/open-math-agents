import Threshold

/-! Minimise edge count at a fixed order and cap. Erasing any surviving
edge then produces an independent set using both endpoints. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)

def Critical {α : Type} (d : Enumeration α) (p : Nat) (P : α → α → Prop) : Prop :=
  ∀ a b, P a b → ∃ S : α → Prop, Independent P S ∧ p-1 ≤ d.card S ∧
    ∀ x, S x → off a b x ∧ ¬ P a x ∧ ¬ P b x

variable {α : Type} {d : Enumeration α} {p : Nat} {P Q : α → α → Prop}

private noncomputable def total (d : Enumeration α) (P : α → α → Prop)
    (xs : List α) : Nat := (xs.map fun x => d.card (P x)).sum

private theorem decrease (d : Enumeration α) (sub : ∀ x y, Q x y → P x y)
    {a b : α} (old : P a b) (gone : ¬ Q a b) :
    total d Q d.labels < total d P d.labels := by
  have strict := d.mono (DegreeThree.Insert b (Q a)) (P a)
    (by rintro y (rfl|h); exact old; exact sub a y h)
  rw [d.counts b _ gone] at strict
  have step (xs : List α) : total d Q xs ≤ total d P xs ∧
      (a ∈ xs → total d Q xs < total d P xs) := by
    induction xs with
    | nil => exact ⟨Nat.le_refl _, by simp⟩
    | cons x xs ih =>
      have row := d.mono (Q x) (P x) (sub x)
      obtain ⟨le, lt⟩ := ih
      simp only [total, List.map_cons, List.sum_cons, List.mem_cons] at le lt ⊢
      refine ⟨Nat.add_le_add row le, ?_⟩
      rintro (rfl|mem)
      · omega
      · have := lt mem
        omega
  exact (step d.labels).2 (d.covers a)

private theorem minimize (n : Nat) (h : Good d p P) (bound : total d P d.labels ≤ n) :
    ∃ K, Good d p K ∧ ∀ L, Good d p L → total d K d.labels ≤ total d L d.labels := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases best : ∀ L, Good d p L → total d P d.labels ≤ total d L d.labels
    · exact ⟨P, h, best⟩
    have smaller : ∃ L, Good d p L ∧ total d L d.labels < total d P d.labels := by
      apply Classical.byContradiction
      intro none
      exact best (fun L hl => Nat.le_of_not_gt (fun lt => none ⟨L, hl, lt⟩))
    obtain ⟨L, hl, lt⟩ := smaller
    exact ih _ (Nat.lt_of_lt_of_le lt bound) hl (Nat.le_refl _)

private theorem anchors (g : Good d p P)
    (best : ∀ L, Good d p L → total d P d.labels ≤ total d L d.labels) :
    Critical d p P := by
  intro a b ab
  let L := fun x y => P x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
  have host : Host L :=
    ⟨fun x y e => ⟨g.1.symm x y e.1, fun k => e.2.2 k.symm, fun k => e.2.1 k.symm⟩,
     fun x e => g.1.irr x e.1⟩
  have tf : TriangleFreeOn L allV := fun x y z i j k e f h => g.2.1 x y z i j k e.1 f.1 h.1
  have lt := decrease d (Q := L) (fun _ _ h => h.1) ab (fun h => h.2.1 ⟨rfl, rfl⟩)
  have witness : ∃ I, Independent L I ∧ p < d.card I := by
    apply Classical.byContradiction
    intro none
    exact Nat.not_le_of_gt lt (best L ⟨host, tf,
      fun I _ hi => Nat.le_of_not_gt (fun big => none ⟨I, hi, big⟩)⟩)
  obtain ⟨I, ind, big⟩ := witness
  have ends : I a ∧ I b := by
    apply Classical.byContradiction
    intro miss
    apply Nat.not_le_of_gt big
    apply g.2.2 I (fun _ _ => trivial)
    intro x y ix iy e
    exact ind x y ix iy ⟨e, fun k => miss ⟨k.1 ▸ ix, k.2 ▸ iy⟩,
      fun k => miss ⟨k.2 ▸ iy, k.1 ▸ ix⟩⟩
  let S := fun x => I x ∧ off a b x
  have sub : Inside I (DegreeThree.Insert a (DegreeThree.Insert b S)) := by
    intro x ix
    by_cases xa : x = a
    · exact .inl xa
    by_cases xb : x = b
    · exact .inr (.inl xb)
    exact .inr (.inr ⟨ix, xa, xb⟩)
  have clean (x y : α) (ix : I x) (sy : S y) : ¬ P x y :=
    fun e => ind x y ix sy.1 ⟨e, fun k => sy.2.2 k.2, fun k => sy.2.1 k.2⟩
  refine ⟨S, fun x y sx => clean x y sx.1, ?_,
    fun x sx => ⟨sx.2, clean _ _ ends.1 sx, clean _ _ ends.2 sx⟩⟩
  have bound := d.mono _ _ sub
  have one := card_insert_le d b S
  have two := card_insert_le d a (DegreeThree.Insert b S)
  omega

theorem critical_maximum {p : Nat} :
    ∃ (α : Type) (d : Enumeration α) (P : α → α → Prop),
      Good d p P ∧ d.card allV = M p ∧ Critical d p P := by
  obtain ⟨α, d, Q, h, size⟩ := (maximum p).1
  obtain ⟨P, g, best⟩ := minimize _ h (Nat.le_refl _)
  exact ⟨α, d, P, g, size, anchors g best⟩

end Erdos151.RamseyRelative.Gap
