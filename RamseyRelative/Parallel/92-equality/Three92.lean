import Return92

/-! A triple of independent new vertices on the first input of the
balanced construction buys a strict point at rank 2p+1. -/
namespace Erdos151.RamseyRelative.Gap.Return92
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four
open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {P : α → α → Prop} {p q r k : Nat}

def Raised (d : Enumeration α) (P : α → α → Prop) (p : Nat) {r : Nat}
    (R : Fin r → α → Prop) :=
  Good (d.sum (indices r)) (p+1) (graph P (fun _ _ => False) R)

/-- Expose an edge of the enlarged graph, retaining the old anchors.
The r new vertices will be the independent set D in Return92. -/
theorem raise_block (g : Good d p P) {R : Fin r → α → Prop} (t : Raised d P p R)
    {a b : α} (ab : P a b) (avoid : ∀ i, ¬ R i a ∧ ¬ R i b)
    {S : α → Prop} (ind : Independent P S) (size : k ≤ d.card S)
    (free : ∀ x, S x → off a b x ∧ ¬ P a x ∧ ¬ P b x) :
    ∃ A : Block (p+1) (d.card allV + r) k, ∃ D, Drop A D := by
  let K := graph P (fun _ _ => False) R
  let e := d.sum (indices r)
  let u : Sum α (Fin r) := .inl a
  let v : Sum α (Fin r) := .inl b
  have edge : K u v := ab
  have ne : u ≠ v := fun h => t.1.irr v (h ▸ edge)
  obtain ⟨o, eq⟩ := expose t edge
  have total : e.card allV = d.card allV + r := by
    rw [Enumeration.card_sum]
    change d.card allV + (indices r).card allV = _
    rw [card_indices]
  obtain ⟨f, inj, mem⟩ := index_set size
  have h (i : Fin k) := free _ (mem i)
  let x (i : Fin k) : Rest u v := ⟨.inl (f i),
    fun z => (h i).1.1 (Sum.inl.inj z), fun z => (h i).1.2 (Sum.inl.inj z)⟩
  let A : Block (p+1) (d.card allV + r) k :=
    ⟨Rest u v, select e (off u v), exterior K u v, incidence K u v, o, eq.trans total, x,
     fun _ _ he => inj (Sum.inl.inj (congrArg Subtype.val he)),
     fun i j => ind _ _ (mem i) (mem j), by
       intro i z
       cases z
       · exact (h i).2.1
       · exact (h i).2.2⟩
  let D (y : A.V) := ∃ i, y.val = Sum.inr i
  have erased (I : Sum A.V Bool → Prop)
      (hi : Independent (graph A.K pair A.U) I)
      (dis : ∀ y, I (.inl y) → ¬ D y) :
      (A.d.sum ends).card I ≤ p := by
    let L := image (label u v) I
    have il : Independent K L := (independent_image (expose_adj t.1 edge) I).mpr hi
    have empty : (fun i => L (.inr i)) = (fun _ => False) := by
      funext i
      apply propext
      refine iff_of_false ?_ id
      rintro ⟨y,iy,hy⟩
      cases y with
      | inl y => exact dis y iy ⟨i,hy⟩
      | inr z => cases z <;> cases hy
    have old := g.2.2 (fun z => L (.inl z)) (fun _ _ => trivial) ((independent_iff _).mp il).2.1
    rw [← card_image e _ (labels_injective ne) I]
    change (d.sum (indices r)).card L ≤ p
    rw [Enumeration.card_sum, empty, card_empty, Nat.add_zero]
    exact old
  refine ⟨A, D, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y z ⟨i,hy⟩ ⟨j,hz⟩
    change ¬ K y.val z.val
    rw [hy, hz]
    exact id
  · rintro i ⟨j, eq'⟩
    cases eq'
  · rintro z y ⟨i,eq'⟩
    change ¬ K (label u v (.inr z)) y.val
    rw [eq']
    cases z
    · exact (avoid i).1
    · exact (avoid i).2
  · intro I hi miss
    have bnd := erased (Sum.elim I (fun _ => False))
      ((independent_iff _).mpr ⟨fun _ _ h => False.elim h, hi, fun _ h => False.elim h⟩) miss
    rw [Enumeration.card_sum] at bnd
    exact Nat.le_trans (Nat.le_add_right _ _) bnd
  · intro I hi miss b' away
    have bnd := erased (Sum.elim I (fun z => z = b'))
      ((independent_iff _).mpr ⟨by rintro _ _ rfl rfl; exact fun e' => e' rfl,
        hi, by rintro _ rfl; exact away⟩) miss
    rw [Enumeration.card_sum] at bnd
    change A.d.card I + ends.card (fun z => z = b') ≤ p at bnd
    have one : ends.card (fun z => z = b') = 1 := by
      cases b' <;> simp [ends, Enumeration.card]
    rwa [one] at bnd

theorem raised_merge (g : Good d p P) {R : Fin r → α → Prop} (t : Raised d P p R)
    {a b : α} (ab : P a b) (avoid : ∀ i, ¬ R i a ∧ ¬ R i b)
    {S : α → Prop} (ind : Independent P S) (size : k ≤ d.card S)
    (free : ∀ x, S x → off a b x ∧ ¬ P a x ∧ ¬ P b x)
    (hq : 3 ≤ q) (le : k ≤ q-1) :
    d.card allV + r + M q + k + 4 ≤ M (p+q+1) := by
  obtain ⟨A,D,h⟩ := raise_block g t ab avoid ind size free
  obtain ⟨B,⟨W⟩⟩ := second_block hq le
  exact realized_iff.mp (return_merge A B W D h)

private theorem outside (g : Good d p P) (large : 4*p < d.card allV)
    {R : Fin 3 → α → Prop} (t : Raised d P p R) :
    ∃ a b, P a b ∧ ∀ i, ¬ R i a ∧ ¬ R i b := by
  let U := BothRows (R 0) (BothRows (R 1) (R 2))
  have row (i : Fin 3) := g.2.2 (R i) (fun _ _ => trivial) ((triangle_iff.mp t.2.1).2.2.1 i)
  have ub : d.card U ≤ 3*p := by
    have := d.union_le (R 0) (BothRows (R 1) (R 2))
    have := d.union_le (R 1) (R 2)
    have := row 0
    have := row 1
    have := row 2
    unfold U
    omega
  have miss (a : α) (h : ¬ U a) (i : Fin 3) : ¬ R i a := by
    intro ha
    apply h
    match i with
    | 0 => exact .inl ha
    | 1 => exact .inr (.inl ha)
    | 2 => exact .inr (.inr ha)
  apply Classical.byContradiction
  intro none
  have small := g.2.2 (fun a => ¬ U a) (fun _ _ => trivial)
    (fun a b ma mb ab => none ⟨a,b,ab,fun i => ⟨miss a ma i, miss b mb i⟩⟩)
  have := card_comp d U
  omega

/-- A triangle-free extension by three mutually nonadjacent vertices
at cost one buys the extra point, whenever the first input is critical
and has order greater than four times its cap. -/
theorem triple_merge (g : Good d p P) (crit : Critical d p P)
    (large : 4*p < d.card allV) (hp : 3 ≤ p)
    {R : Fin 3 → α → Prop} (t : Raised d P p R) :
    d.card allV + M p + p + 6 ≤ M (2*p+1) := by
  obtain ⟨a,b,ab,avoid⟩ := outside g large t
  obtain ⟨S,hi,sz,free⟩ := crit a b ab
  have bound := raised_merge g t ab avoid hi sz free hp (Nat.le_refl _)
  rw [show p+p+1 = 2*p+1 by omega] at bound
  omega

theorem no_triple (g : Good d p P) (crit : Critical d p P)
    (size : d.card allV = M p) (large : 4*p < M p) (hp : 3 ≤ p)
    (tight : M (2*p+1) = 2*M p + p + 5) (R : Fin 3 → α → Prop) :
    ¬ Raised d P p R := by
  intro t
  have := triple_merge g crit (by omega) hp t
  omega

end Erdos151.RamseyRelative.Gap.Return92
