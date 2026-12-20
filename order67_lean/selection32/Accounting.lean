import order67_lean.selection32.Profiles
import order67_lean.selection32.Start

/-! Count marked edges in the ambient and insertion orders. The last
endpoint pays for each new spoke, including any spoke left uncovered. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41

variable {G : Host} {r : V → Nat} {c : Triple}

private theorem pairedSum (f : V → V → Int) :
    2 * total (fun x => total (f x)) =
      total (fun x => total (fun y => f x y + f y x)) := by
  simp only [total_add]
  rw [Int.two_mul, transpose f]

private theorem flip_lt {x y : V} (ne : x ≠ y) : x < y ↔ ¬ y < x :=
  ⟨fun a b => Nat.lt_irrefl _ (Nat.lt_trans a b),fun h =>
    Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e => ne (Fin.ext e))⟩

private theorem countBy (Q : Host) (R : V → V → Prop)
    (ord : ∀ x y, Q.adj x y → (R x y ↔ ¬ R y x)) (mask : V → V → Bool)
    (sym : ∀ x y, mask x y = mask y x) :
    total (fun x => total (fun y => keep (Q.adj x y ∧ mask x y = true ∧ x < y) 1)) =
    total (fun x => total (fun y => keep (Q.adj x y ∧ mask x y = true ∧ R x y) 1)) := by
  suffices h : 2 * total (fun x =>
      total (fun y => keep (Q.adj x y ∧ mask x y = true ∧ x < y) 1)) =
      2 * total (fun x =>
        total (fun y => keep (Q.adj x y ∧ mask x y = true ∧ R x y) 1)) by omega
  rw [pairedSum,pairedSum]
  refine total_congr fun x => total_congr fun y => ?_
  by_cases e : Q.adj x y
  · have lt := flip_lt (show x ≠ y from fun h => Q.loopless y (h ▸ e))
    have rot := ord x y e
    rw [sym y x]
    by_cases h : mask x y = true
    · by_cases a : y < x <;> by_cases b : R y x <;>
        simp [keep,e,Q.symm e,h,lt,rot,a,b]
    · simp [keep,h]
  · have rev : ¬ Q.adj y x := fun a => e (Q.symm a)
    simp [keep,e,rev]

/-- Charge the high-high mark just to its earlier endpoint. -/
theorem hh_count (k : K4Free G) (cap : Cap G) (ord : Ordered G r) :
    highSum G (fun v => (j G v : Int) - s G r v) = MHH G := by
  let Q := inherited G (highs G)
  have orient (x y : V) (e : Q.adj x y) : r x < r y ↔ ¬ r y < r x := by
    have ne : r x ≠ r y := fun h => Q.loopless y (ord x y e.2.1 e.2.2 h ▸ e)
    omega
  have h := countBy Q (fun x y => r x < r y) orient (fun _ _ => true) (fun _ _ => rfl)
  simp only [true_and] at h
  unfold MHH highSum
  rw [edge_total,h]
  apply total_congr
  intro v
  by_cases hv : highs G v
  · let A := fun u => link G (highs G) v u ∧ r u < r v
    let B := fun u => Q.adj v u ∧ r v < r u
    have lo : count A + count B ≤ into (marked G) (highs G) v :=
      count_disjoint_le (fun _ a => a.1) (fun _ b => ⟨b.1.2.2,b.1.1⟩)
        (fun _ a b => Nat.lt_irrefl _ (Nat.lt_trans a.2 b.2))
    have hi : into (marked G) (highs G) v ≤ count A + count B := by
      apply count_cover_le
      intro u a
      by_cases lt : r u < r v
      · exact .inl ⟨a,lt⟩
      · have e : Q.adj v u := ⟨a.2,hv,a.1⟩
        exact .inr ⟨e,(orient _ _ e).mpr lt⟩
    rw [show keep (highs G v) ((j G v : Int) - s G r v) = _ from if_pos hv]
    change (j G v : Int) - s G r v = total (fun u => keep (B u) 1)
    rw [indicator,marked_partition k cap,earlier_partition]
    change ((ell G v + into (marked G) (highs G) v : Nat) : Int) -
      ((ell G v + count A : Nat) : Int) = count B
    omega
  · have off : ∀ y, ¬ Q.adj v y := fun _ e => hv e.2.1
    simp [keep,hv,off]

private def charges (G : Host) (r : V → Nat) (x y : V) : Prop :=
  (highs G x ∧ past G r (r x) y) ∨ (inactive G x ∧ inactive G y ∧ x < y)

private theorem charged_once (ord : Ordered G r) (x y : V)
    (e : (inherited G (outside G)).adj x y) :
    charges G r x y ↔ ¬ charges G r y x := by
  have ne : x ≠ y := fun h => G.loopless y (h ▸ e.1.1)
  by_cases hx : highs G x
  · by_cases hy : highs G y
    · have rne : r x ≠ r y := fun eq => ne (ord _ _ hx hy eq)
      simp [charges,past,inactive,hx,hy]
      omega
    · simp [charges,past,inactive,hx,hy,e.2.2]
  · by_cases hy : highs G y
    · simp [charges,past,inactive,hx,hy,e.2.1]
    · simpa [charges,past,inactive,hx,hy,e.2.1,e.2.2] using flip_lt ne

theorem picked_count (k : K4Free G) (cap : Cap G) (ord : Ordered G r)
    (f : V → V → Bool) (sym : ∀ x y, f x y = f y x) :
    picked G (outside G) f = picked G (inactive G) f +
      highSum G (fun x => count (fun y => earlier G r x y ∧ f x y = true)) := by
  unfold picked highSum
  rw [countBy _ _ (charged_once ord) f sym,← total_add]
  apply total_congr
  intro x
  simp only [← indicator,take_out,← total_add]
  apply total_congr
  intro y
  by_cases hx : highs G x
  · have ni : ¬ (inherited G (inactive G)).adj x y := fun e => e.2.1.2 hx
    have nx : ¬ inactive G x := fun a => a.2 hx
    have eq : ((inherited G (outside G)).adj x y ∧ f x y = true ∧ charges G r x y) ↔
        (earlier G r x y ∧ f x y = true) := by
      refine ⟨fun h => ⟨⟨(h.2.2.resolve_right fun a => nx a.1).2,h.1.1⟩,h.2.1⟩, ?_⟩
      exact fun h => ⟨⟨h.1.2,high_out k cap hx,past_out k cap h.1.1⟩,
        h.2,.inl ⟨hx,h.1.1⟩⟩
    rw [eq]
    simp [keep,hx,ni]
  · have eq : ((inherited G (outside G)).adj x y ∧ f x y = true ∧ charges G r x y) ↔
        ((inherited G (inactive G)).adj x y ∧ f x y = true ∧ x < y) := by
      constructor
      · intro h
        obtain ⟨ix,iy,lt⟩ := h.2.2.resolve_left (fun a => hx a.1)
        exact ⟨⟨h.1.1,ix,iy⟩,h.2.1,lt⟩
      · exact fun h => ⟨⟨h.1.1,h.1.2.1.1,h.1.2.2.1⟩,h.2.1,
          .inr ⟨h.1.2.1,h.1.2.2,h.2.2⟩⟩
    rw [eq]
    simp [keep,hx]

private theorem count_all_picked (G : Host) (S : Set67) :
    picked G S (fun _ _ => true) = edges (inherited G S) := by
  simp only [picked,edge_total,true_and]

theorem M_count (k : K4Free G) (cap : Cap G) (ord : Ordered G r) :
    M G = edges (inherited G (inactive G)) + highSum G (fun v => s G r v) := by
  have h := picked_count k cap ord (fun _ _ => true) (fun _ _ => rfl)
  simp only [count_all_picked,and_true] at h
  exact h

theorem size_unique {S : Set67} (one : UniqueCopy G S c) :
    size3 G S c = edges (inherited G S) := by
  unfold size3 picked
  rw [← total_add,← total_add,edge_total]
  apply total_congr
  intro x
  rw [← total_add,← total_add]
  apply total_congr
  intro y
  by_cases h : (inherited G S).adj x y
  · have t := one x y h
    by_cases e : x < y
    · simp only [keep,h,e,true_and,and_true,if_true]
      split <;> split <;> split <;> simp_all
    · simp [keep,e]
  · simp [keep,h]

private theorem highPlus (G : Host) (f g : V → Int) :
    highSum G (fun v => f v + g v) = highSum G f + highSum G g := by
  unfold highSum
  rw [← total_add]
  apply total_congr
  intro v
  by_cases h : highs G v <;> simp [keep,h]

private theorem highMinus (G : Host) (f g : V → Int) :
    highSum G (fun v => f v - g v) = highSum G f - highSum G g := by
  unfold highSum
  rw [← total_sub]
  apply total_congr
  intro v
  by_cases h : highs G v <;> simp [keep,h]

/-- Separate out the initial surplus, including the possible extra copy
in the order-eleven inactive start. -/
theorem size_split (k : K4Free G) (cap : Cap G) (ord : Ordered G r)
    (good : Admissible G (outside G) c) :
    size3 G (outside G) c - M G = size3 G (inactive G) c - edges (inherited G (inactive G)) +
      highSum G (surplus (s G r) (z G r c)) := by
  unfold size3
  have each (i : Fin 3) : picked G (outside G) (c i) =
      picked G (inactive G) (c i) + highSum G (fun v => z G r c v i) :=
    picked_count k cap ord _ (good i).1
  rw [each,each,each,M_count k cap ord]
  unfold surplus
  rw [highMinus,highPlus,highPlus]
  omega

/-- The exact accounting with a partition of the inactive edges. No coverage
premise is imposed on the final triple. -/
theorem size_count (k : K4Free G) (cap : Cap G) (ord : Ordered G r)
    (good : Admissible G (outside G) c) (one : UniqueCopy G (inactive G) c) :
    size3 G (outside G) c = M G + highSum G (surplus (s G r) (z G r c)) := by
  have h := size_split k cap ord good
  rw [size_unique one] at h
  omega

end Erdos151.Order67.Selection32
