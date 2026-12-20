import order67_lean.hall27.Base

/-! The overlap at one exterior vertex. The host H selects the allowed
contacts. We use G and its ambient marked graph for H, keeping both
labels on the edges from a contact to an inner centre in either case. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
open scoped Classical

theorem contact_mass (G H : Host) (S : Set67) (y : V) :
    total (fun v => keep (S v) (into H (L G S v) y : Int)) =
      mass G (L H S y) S := by
  rw [mass_symm]
  refine total_congr fun v => ?_
  have eq : (fun x => (S x ∧ G.adj v x) ∧ H.adj y x) =
      (fun x => (S x ∧ H.adj y x) ∧ G.adj v x) := by
    funext x
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  unfold into L
  rw [eq]

def coveredCentres (G : Host) (S : Set67) (y v : V) : Prop :=
  S v ∧ 0 < into G (L G S v) y

/-- A bare contact is absent from the union, even when some other
contacts of y are marked. -/
theorem bare_excluded (G : Host) (S : Set67) (y : V) :
    count (coveredCentres G S y) + into G S y ≤ count S + into (marked G) S y := by
  let U : Set67 := fun x => S x ∧ Bare G y x
  have split : into G S y ≤ count U + into (marked G) S y := by
    apply count_cover_le
    intro x h
    by_cases t : Common G y x
    · exact .inr ⟨h.1,h.2,t⟩
    · exact .inl ⟨h.1,h.2,t⟩
  have avoid : count (coveredCentres G S y) + count U ≤ count S := by
    refine count_disjoint_le (fun _ h => h.1) (fun _ h => h.1) ?_
    intro v hv u
    have zero : into G (L G S v) y = 0 :=
      count_empty fun x hx => u.2.2 ⟨x,G.symm hx.2,G.symm hx.1.2⟩
    exact (Nat.ne_of_gt hv.2) zero
  omega

theorem overlap_nonneg (G : Host) (S : Set67) (y : V) : 0 ≤ overlap G S y := by
  unfold overlap
  change _ ≤ mass G (L G S y) S - (count (coveredCentres G S y) : Int)
  rw [← contact_mass,← indicator]
  apply Int.sub_nonneg_of_le
  apply total_le
  intro v
  by_cases h : S v
  · simp only [coveredCentres,keep,h,if_true,true_and]
    split <;> omega
  · simp [coveredCentres,keep,h]

theorem common_bound (G : Host) (S : Set67) (y a b : V)
    (ha : L G S y a) (hb : L G S y b) (ne : a ≠ b) :
    (count (fun v => L G S a v ∧ L G S b v) : Int) ≤ overlap G S y := by
  unfold overlap
  change _ ≤ mass G (L G S y) S - (count (coveredCentres G S y) : Int)
  rw [← contact_mass,← indicator,← indicator,← total_sub]
  apply total_le
  intro v
  by_cases h : S v
  · have pair (p : G.adj a v ∧ G.adj b v) :
        2 ≤ into G (L G S v) y := by
      apply Nat.le_of_not_lt
      intro lt
      exact ne (one (A := fun x => (S x ∧ G.adj v x) ∧ G.adj y x)
        (Nat.le_of_lt_succ lt) ⟨⟨ha.1,G.symm p.1⟩,ha.2⟩ ⟨⟨hb.1,G.symm p.2⟩,hb.2⟩)
    have both : (L G S a v ∧ L G S b v) ↔ (G.adj a v ∧ G.adj b v) :=
      ⟨fun t => ⟨t.1.2,t.2.2⟩,fun t => ⟨⟨h,t.1⟩,h,t.2⟩⟩
    simp only [coveredCentres,keep,h,if_true,true_and,both]
    split
    · have := pair (by assumption)
      split <;> omega
    · split <;> omega
  · simp [coveredCentres,keep,h,L]

theorem overlap_bounds {G : Host} {S : Set67} (h : Local27 G S) (y : V) :
    0 ≤ overlap G S y ∧ Dsum G S y - 27 +
      (into G S y : Int) - into (marked G) S y ≤ overlap G S y := by
  have := bare_excluded G S y
  rw [h.size] at this
  have hn := overlap_nonneg G S y
  unfold overlap at hn ⊢
  change count (fun x => S x ∧ 0 < into G (L G S x) y) + into G S y ≤ 27 + into (marked G) S y at this
  omega

/-- A lower bound for either argument suffices. Each lost repeated
position can hide two incidences, at cost 48 against revenue 60. -/
theorem loss_mono {e f m n : Int} (le : e ≤ f) (lm : m ≤ n) :
    60 * e + 24 * max 0 (m - 2 * e) ≤ 60 * f + 24 * max 0 (n - 2 * f) := by
  omega

/-- The number of marked hits is at most the total number of hits.
The column pays 60 fifths per repeat, and a further 24 for each
single whose edge carries an ambient mark. -/
private theorem point_bound (G : Host) (A : Set67) (y : V) :
    let n : Int := into G A y
    let m : Int := into (marked G) A y
    let r := n - keep (0 < into G A y) 1
    point G A y + 60 * r + 24 * max 0 (m - 2 * r) ≤ 120 * n := by
  have sub : into (marked G) A y ≤ into G A y :=
    count_mono fun _ h => ⟨h.1,h.2.1⟩
  simp only [point,keep]
  split <;> split <;> omega

theorem loss_bound (G : Host) (S : Set67) (y : V) :
    col G S y + 60 * overlap G S y + 24 * max 0 (Jsum G S y - 2 * overlap G S y)
      ≤ 120 * Dsum G S y := by
  let r := fun x => keep (S x) (into G (L G S x) y : Int) -
    keep (coveredCentres G S y x) 1
  let m := fun x => keep (S x) (into (marked G) (L G S x) y : Int)
  have er : total r = overlap G S y := by
    unfold r
    rw [total_sub,contact_mass,indicator]
    rfl
  have em : total m = Jsum G S y := contact_mass ..
  have lower : max 0 (Jsum G S y - 2 * overlap G S y) ≤
      total (fun x => max 0 (m x - 2 * r x)) := by
    rw [← er,← em,← total_mul,← total_sub]
    have zero : 0 ≤ total (fun x => max 0 (m x - 2 * r x)) :=
      Int.le_trans (Int.le_of_eq total_zero.symm) (total_le fun _ => by omega)
    have raw : total (fun x => m x - 2 * r x) ≤
        total (fun x => max 0 (m x - 2 * r x)) := total_le fun _ => by omega
    omega
  suffices col G S y + 60 * total r +
      24 * total (fun x => max 0 (m x - 2 * r x)) ≤ 120 * Dsum G S y by
    rw [er] at this
    omega
  have ed : Dsum G S y = total (fun x => keep (S x) (into G (L G S x) y : Int)) :=
    (contact_mass G G S y).symm
  unfold col
  rw [ed,← total_mul,← total_mul,← total_mul,← total_add,← total_add]
  apply total_le
  intro x
  by_cases hx : S x
  · by_cases hit : 0 < into G (L G S x) y <;>
      simpa only [r,m,coveredCentres,hx,true_and,keep,hit,if_true,if_false] using
        point_bound G (L G S x) y
  · simp [r,m,coveredCentres,keep,hx]

end Erdos151.Order67.LocalHall
