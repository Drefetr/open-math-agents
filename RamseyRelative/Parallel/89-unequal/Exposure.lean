import Strengthened

/-! Exposure of two induced edges in the triangle-free input.
The input graph, cardinalities and Ramsey maximum use the 59 interfaces. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {P : α → α → Prop} {b k : Nat}

def clear89 (P : α → α → Prop) (x y z : α) : Prop :=
  off x y z ∧ ¬ P x z ∧ ¬ P y z

/-- An induced matching of size two with k distinct independent anchors
outside the four closed neighbourhoods. -/
def exposed89 (P : α → α → Prop) (x y : α) (k : Nat) : Prop :=
  P x y ∧ ∃ z w, P z w ∧ clear89 P x y z ∧ clear89 P x y w ∧
    ∃ f : Fin k → α, Function.Injective f ∧ (∀ i j, ¬ P (f i) (f j)) ∧
      ∀ i, clear89 P x y (f i) ∧ clear89 P z w (f i)

def exposedMaximum89 (b k : Nat) : Prop :=
  ∃ (V : Type) (t : Enumeration V) (Q : V → V → Prop), Good t b Q ∧
    t.card allV = M b ∧ Critical t b Q ∧ ∃ x y, exposed89 Q x y k

private theorem degree89 (g : Good d b P) (x : α) : d.card (P x) ≤ b :=
  g.2.2 _ (fun _ _ => trivial)
    (fun y z a c e => g.2.1 x y z trivial trivial trivial a e (g.1.symm _ _ c))

/-- Count incidences in the order "vertex first", bounding the same count
by summing the anchor degrees. -/
private theorem upper89 (g : Good d b P) (I : α → Prop) :
    (d.labels.map fun z => d.card (fun w => I w ∧ P z w)).sum ≤ d.card I * b := by
  have step (xs : List α) :
      (d.labels.map fun z => weight (fun w => I w ∧ P z w) xs).sum ≤ weight I xs * b := by
    induction xs with
    | nil =>
      simp
      induction d.labels with
      | nil => rfl
      | cons a xs ih => simp [ih]
    | cons a xs ih =>
      have split (ys : List α) :
          (ys.map fun z => weight (fun w => I w ∧ P z w) (a :: xs)).sum =
            weight (fun z => I a ∧ P z a) ys +
            (ys.map fun z => weight (fun w => I w ∧ P z w) xs).sum := by
        induction ys with
        | nil => rfl
        | cons y ys rec =>
          rw [List.map_cons, List.sum_cons, rec, List.map_cons, List.sum_cons, weight_cons, weight_cons]
          omega
      rw [split, weight_cons, Nat.add_mul]
      refine Nat.add_le_add ?_ ih
      by_cases h : I a
      · rw [if_pos h, Nat.one_mul]
        exact Nat.le_trans (d.mono _ _ (fun z hz => g.1.symm _ _ hz.2)) (degree89 g a)
      · rw [if_neg h, Nat.zero_mul]
        have zero := d.mono (fun z => I a ∧ P z a) (fun _ => False) (fun _ hz => h hz.1)
        rw [card_empty] at zero
        exact zero
  exact step d.labels

private theorem lower89 (R T : α → Prop) (f : α → Nat) (sub : Inside T R)
    (one : ∀ z, R z → 1 ≤ f z) (many : ∀ z, T z → k+1 ≤ f z) :
    d.card R + d.card T * k ≤ (d.labels.map f).sum := by
  unfold Enumeration.card
  induction d.labels with
  | nil => simp
  | cons z xs ih =>
    rw [weight_cons, weight_cons, Nat.add_mul, List.map_cons, List.sum_cons]
    by_cases hz : T z
    · rw [if_pos hz, if_pos (sub z hz), Nat.one_mul]
      have := many z hz
      omega
    rw [if_neg hz, Nat.zero_mul]
    by_cases hr : R z
    · rw [if_pos hr]
      have := one z hr
      omega
    rw [if_neg hr]
    omega

private theorem hit89 (g : Good d b P) {x y : α} (xy : P x y)
    {I : α → Prop} (ind : Independent P I) (big : b-1 ≤ d.card I)
    (clean : ∀ z, I z → clear89 P x y z) (z : α) (nz : ¬ I z) (oz : off x y z) :
    ∃ w, I w ∧ P z w := by
  apply Classical.byContradiction
  intro none
  have grow := ind_insert g.1.symm z (g.1.irr z) ind (fun w iw zw => none ⟨w, iw, zw⟩)
  have more (v : α) (ne : v ≠ z) (out : ¬ I v) (vz : ¬ P v z)
      (free : ∀ w, I w → ¬ P v w) : False := by
    have top := ind_insert g.1.symm v (g.1.irr v) grow (by
      rintro w (rfl|iw)
      · exact vz
      · exact free w iw)
    have over := g.2.2 _ (fun _ _ => trivial) top
    rw [d.counts v _ (fun h => h.elim ne out), d.counts z I nz] at over
    omega
  by_cases hx : P x z
  · exact more y (Ne.symm oz.2) (fun h => (clean y h).1.2 rfl)
      (fun yz => g.2.1 x y z trivial trivial trivial xy yz (g.1.symm _ _ hx))
      (fun w iw => (clean w iw).2.2)
  exact more x (Ne.symm oz.1) (fun h => (clean x h).1.1 rfl) hx
    (fun w iw => (clean w iw).2.1)

private theorem finish89 (g : Good d b P) {x y : α} (xy : P x y)
    {I : α → Prop} (ind : Independent P I) (big : b-1 ≤ d.card I)
    (clean : ∀ z, I z → clear89 P x y z) (z : α) (nz : ¬ I z) (cz : clear89 P x y z)
    (low : d.card (fun w => I w ∧ P z w) + k ≤ b-1) :
    exposed89 P x y k := by
  obtain ⟨w, iw, zw⟩ := hit89 g xy ind big clean z nz cz.1
  let J := fun v => I v ∧ ¬ P z v
  have cover := Nat.le_trans (d.mono I _ (by
    intro v iv
    by_cases vz : P z v
    · exact .inl ⟨iv, vz⟩
    · exact .inr ⟨iv, vz⟩)) (d.union_le (fun w => I w ∧ P z w) J)
  obtain ⟨f, inj, mem⟩ := index_set (show k ≤ d.card J by omega)
  refine ⟨xy, z, w, zw, cz, clean w iw, f, inj, fun i j =>
    ind _ _ (mem i).1 (mem j).1, ?_⟩
  intro i
  refine ⟨clean _ (mem i).1, ⟨?_, ?_⟩, (mem i).2, ind _ _ iw (mem i).1⟩
  · intro e
    exact nz (e ▸ (mem i).1)
  · intro e
    exact (mem i).2 (e.symm ▸ zw)

/-- With no exposure, every point outside the endpoint rows, the endpoints
and I sees at least b-k anchors. Keep the actual endpoint degree sum. -/
theorem no_exposure89 (g : Good d b P) {x y : α} (xy : P x y)
    {I : α → Prop} (ind : Independent P I) (big : b-1 ≤ d.card I)
    (clean : ∀ z, I z → clear89 P x y z) (hk : k < b)
    (no : ¬ exposed89 P x y k) :
    let n := d.card allV
    let D := d.card (P x) + d.card (P y)
    n + (n + 1 - b - D) * (b-k-1) ≤ (b-1) * b + b + 1 := by
  have nx : ¬ I x := fun h => (clean x h).1.1 rfl
  have size : d.card I = b-1 := by
    have cap := g.2.2 _ (fun _ _ => trivial)
      (ind_insert g.1.symm x (g.1.irr x) ind (fun z h => (clean z h).2.1))
    rw [d.counts x I nx] at cap
    omega
  let R := fun z => ¬ I z ∧ off x y z
  let T := fun z => ¬ I z ∧ clear89 P x y z
  let f := fun z => d.card (fun w => I w ∧ P z w)
  have lower : d.card R + d.card T * (b-k-1) ≤ (d.labels.map f).sum := by
    refine lower89 R T f (fun _ h => ⟨h.1, h.2.1⟩) ?_ ?_
    · intro z hz
      obtain ⟨w, iw, zw⟩ := hit89 g xy ind big clean z hz.1 hz.2
      have one := d.mono (DegreeThree.Insert w (fun _ => False)) (fun v => I v ∧ P z v)
        (by rintro v (rfl|h); exact ⟨iw, zw⟩; exact h.elim)
      rw [d.counts w _ (fun h => h), card_empty] at one
      exact one
    · intro z hz
      have small : ¬ (f z + k ≤ b-1) := fun h =>
        no (finish89 g xy ind big clean z hz.1 hz.2 h)
      omega
  have upper := upper89 g I
  rw [size] at upper
  have ub : d.card R + d.card T * (b-k-1) ≤ (b-1) * b := Nat.le_trans lower upper
  have nr : d.card allV ≤ d.card R + b + 1 := by
    let E := DegreeThree.Insert x (DegreeThree.Insert y I)
    have first := card_insert_le d y I
    have second : d.card E ≤ d.card (DegreeThree.Insert y I) + 1 :=
      card_insert_le d x (DegreeThree.Insert y I)
    have cov := Nat.le_trans (d.mono allV _ (by
      intro z _
      by_cases zx : z = x
      · exact .inl (.inl zx)
      by_cases zy : z = y
      · exact .inl (.inr (.inl zy))
      by_cases iz : I z
      · exact .inl (.inr (.inr iz))
      exact .inr ⟨iz, zx, zy⟩)) (d.union_le E R)
    omega
  have nt : d.card allV + 1 - b - (d.card (P x) + d.card (P y)) ≤ d.card T := by
    have sides := d.union_le (P x) (P y)
    have other := d.union_le I T
    have cov := Nat.le_trans (d.mono allV _ (by
      intro z _
      by_cases xz : P x z
      · exact .inl (.inl xz)
      by_cases yz : P y z
      · exact .inl (.inr yz)
      by_cases iz : I z
      · exact .inr (.inl iz)
      have zx : z ≠ x := by rintro rfl; exact yz (g.1.symm _ _ xy)
      have zy : z ≠ y := by rintro rfl; exact xz xy
      exact .inr (.inr ⟨iz, ⟨zx, zy⟩, xz, yz⟩)))
      (d.union_le (BothRows (P x) (P y)) (BothRows I T))
    omega
  have prod := Nat.mul_le_mul_right (b-k-1) nt
  dsimp only
  omega

/-- The degree-free counting criterion applies at every critical edge
and only needs the cap and one set of b-1 independent anchors. -/
theorem second_edge89 (g : Good d b P) {x y : α} (xy : P x y)
    {I : α → Prop} (ind : Independent P I) (big : b-1 ≤ d.card I)
    (clean : ∀ z, I z → clear89 P x y z) (hb : 2 ≤ b) (hk : k < b)
    (test : (b-1) * (b-2) < (d.card allV + 1 - 3*b) * (b-k)) :
    exposed89 P x y k := by
  apply Classical.byContradiction
  intro no
  have ub := no_exposure89 g xy ind big clean hk no
  dsimp only at ub
  have low : d.card allV + 1 - 3*b ≤
      d.card allV + 1 - b - (d.card (P x) + d.card (P y)) := by
    have := degree89 g x
    have := degree89 g y
    omega
  have le := Nat.mul_le_mul_right (b-k-1) low
  have pos : 3*b ≤ d.card allV + 1 := by
    apply Nat.le_of_not_gt
    intro small
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt small), Nat.zero_mul] at test
    omega
  rw [show b-k = (b-k-1)+1 by omega, Nat.mul_add, Nat.mul_one] at test
  have eq : (b-1)*b = (b-1)*(b-2) + (b-1)*2 := by
    rw [← Nat.mul_add, show b-2+2 = b by omega]
  omega

theorem exposed_maximum89 (hb : 2 ≤ b) (hk : k < b)
    (test : (b-1) * (b-2) < (M b + 1 - 3*b) * (b-k)) :
    exposedMaximum89 b k := by
  obtain ⟨V, t, Q, g, size, crit⟩ := critical_maximum (p := b)
  have edge : ∃ x y, Q x y := by
    apply Classical.byContradiction
    intro none
    have ub := g.2.2 allV (fun _ h => h) (fun x y _ _ e => none ⟨x, y, e⟩)
    have := double_lower b
    omega
  obtain ⟨x, y, xy⟩ := edge
  obtain ⟨I, ind, big, clean⟩ := crit x y xy
  exact ⟨V, t, Q, g, size, crit, x, y, second_edge89 g xy ind big clean hb hk
    (by rw [size]; exact test)⟩

private theorem m16_89 : 79 ≤ M 16 := by
  have : M 8 + 44 ≤ M 16 := gap_eight (C := 16) (by decide)
  have := thirtyFive_lower
  omega

/-- At a=11 use k=9, from the eight-rank gap at 16 and the four-point step. -/
theorem nine_anchors89 (hb : 16 ≤ b) : exposedMaximum89 b 9 := by
  have loss := iterated_gap (q := 16) (by decide) (b-16)
  rw [show 16+(b-16) = b by omega] at loss
  have := m16_89
  have lb : b+16 ≤ M b + 1 - 3*b := by omega
  apply exposed_maximum89 (by omega) (by omega)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right (b-9) lb)
  let c := b-16
  have sub : b = c+16 := by omega
  rw [sub, show c+16-1 = c+15 by omega, show c+16-2 = c+14 by omega,
    show c+16-9 = c+7 by omega]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#check no_exposure89
#print axioms no_exposure89
#check second_edge89
#print axioms second_edge89
#check exposed_maximum89
#print axioms exposed_maximum89
#check nine_anchors89
#print axioms nine_anchors89
end Erdos151.RamseyRelative.Gap
