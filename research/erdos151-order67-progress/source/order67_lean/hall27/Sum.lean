import order67_lean.hall27.Columns
import order67_lean.hall27.Groups

/-! Transpose the two sums on the same sets and cancel the actual root
scores. An ordered inner bare incidence costs 60 fifths, hence an unordered
bare edge costs at most 24 points. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {G : Host} {S : Set67}

theorem inner_total (G : Host) (S : Set67) :
    total (fun x => keep (S x) (into G S x : Int)) = twice (cut G S) := by
  rw [← sum_degree]
  apply total_congr
  intro x
  by_cases sx : S x
  · simp [keep,sx,inside_degree sx]
  · have off : degree (cut G S) x = 0 := count_empty fun _ e => sx e.2.1
    simp [keep,sx,off]

theorem degree_split (G : Host) (S : Set67) (x : V) :
    into G S x = into (marked G) S x + bareCount G S x := by
  apply Nat.le_antisymm
  · apply count_cover_le
    intro y hy
    by_cases c : Common G x y
    · exact .inl ⟨hy.1,hy.2,c⟩
    · exact .inr ⟨hy.1,hy.2,c⟩
  · exact count_disjoint_le (fun _ a => ⟨a.1,a.2.1⟩) (fun _ b => ⟨b.1,b.2.1⟩)
      (fun _ a b => b.2.2 a.2.2)

theorem bare_total (G : Host) (S : Set67) :
    total (fun x => keep (S x) (bareCount G S x : Int)) = barePairs G S := by
  unfold barePairs markedPairs
  change _ = twice (cut G S) - twice (cut (marked G) S)
  rw [← inner_total,← inner_total,← total_sub]
  apply total_congr
  intro x
  have := degree_split G S x
  by_cases sx : S x <;> simp [keep,sx] <;> omega

theorem degree_excess (h : Local27 G S) :
    total (fun x => keep (S x) ((into G S x : Int) - 8)) =
      markedPairs G S - 216 + barePairs G S := by
  have eq : total (fun x => keep (S x) ((into G S x : Int) - 8)) =
      total (fun x => keep (S x) (into G S x : Int)) - total (fun x => keep (S x) 8) := by
    rw [← total_sub]
    exact total_congr fun x => by by_cases sx : S x <;> simp [keep,sx]
  rw [eq,inner_total,total_keep,h.size]
  unfold barePairs
  omega

/-- This is the same score matrix in the two orientations. -/
theorem score_transpose (G : Host) (S : Set67) :
    total (fun y => keep (complement S y) (col G S y)) =
      total (fun x => keep (S x) (score G S (L G S x))) := by
  simp only [col,score,take_out]
  rw [transpose]
  refine total_congr fun x => total_congr fun y => ?_
  by_cases sx : S x <;> by_cases oy : complement S y <;> simp [keep,sx,oy]

/-- Sum an arbitrary signed amount at each genuine exterior edge. -/
theorem contact_transpose (G : Host) (S : Set67) (f : V → Int) :
    total (fun y => keep (complement S y) (total (fun x => keep (L G S y x) (f x)))) =
      total (fun x => keep (S x) ((into G (complement S) x : Int) * f x)) := by
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro x
  unfold into
  rw [← total_keep,take_out]
  apply total_congr
  intro y
  have e := propext (show G.adj y x ↔ G.adj x y from ⟨fun a => G.symm a,fun a => G.symm a⟩)
  unfold L
  by_cases sx : S x <;> by_cases oy : complement S y <;> simp only [sx,oy,e,true_and,false_and] <;> simp [keep]

noncomputable def amount (G : Host) (S : Set67) (x : V) : Int :=
  120 * (into G S x : Int) - 5 * price (into G S x) + credit G S x

theorem all_columns (h : Local27 G S) (f : Floors G S) :
    total (fun x => keep (S x) (score G S (L G S x))) ≤ 40 * 150 +
    total (fun x => keep (S x) ((into G (complement S) x : Int) * amount G S x)) := by
  rw [← score_transpose,← contact_transpose]
  have size : (40 : Int) = count (complement S) := by rw [forty h]; rfl
  rw [size,← total_keep,← total_add]
  apply total_le
  intro y
  by_cases out : complement S y
  · have bound := column_bound h f (y := y) out
    have eq : total (fun x => keep (L G S y x) (amount G S x)) =
        120 * Dsum G S y - 5 * prices G S y + credits G S y := by
      unfold Dsum prices credits
      rw [← total_mul,← total_mul,← total_sub,← total_add]
      exact total_congr fun x => by by_cases a : L G S y x <;> simp [amount,keep,a]
    rw [eq]
    simpa only [keep,if_pos out] using bound
  · simp [keep,out]

/-- The per-root inequality includes d=13, where price is taken to be zero. -/
theorem root_price {d : Nat} {σ : Int} (bounds : 8 ≤ d ∧ d ≤ 13) (nn : 0 ≤ σ) :
    (13 - (d : Int) - σ) * (24 * (d : Int) - price d) - floorAt d ≤
      349 - 269 * ((d : Int) - 8) - 185 * σ := by
  have : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [floorAt,price] <;> omega

theorem root_cancel (h : Local27 G S) (f : Floors G S) {x : V} (sx : S x) :
    (into G (complement S) x : Int) * amount G S x - score G S (L G S x) ≤
      5 * (349 - 269 * ((into G S x : Int) - 8) - 185 * (13 - (degree G x : Int))) +
      60 * (bareCount G S x : Int) := by
  have pay := credit_budget h f sx
  have bound := degree_le h.four h.cap x
  have pr := root_price (σ := 13 - (degree G x : Int)) (degree_range h sx) (by omega)
  have eq : 13 - (into G S x : Int) - (13 - (degree G x : Int)) =
      (into G (complement S) x : Int) := by
    have := partition_degree G S x
    omega
  rw [eq] at pr
  have fac : amount G S x = 5 * (24 * (into G S x : Int) - price (into G S x)) +
      credit G S x := by unfold amount; omega
  rw [fac,Int.mul_add,Int.mul_left_comm (into G (complement S) x : Int) 5]
  omega

/-- The total floor is offset by the same genuine scores on both sides.
Here the two orientations of an internal bare edge are still separate. -/
theorem hall_of_floors (h : Local27 G S) (f : Floors G S) :
    269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S ≤ 10623 := by
  have rows :
      total (fun x => keep (S x) ((into G (complement S) x : Int) * amount G S x)) -
      total (fun x => keep (S x) (score G S (L G S x))) ≤
      5 * (total (fun x => keep (S x) 349) -
        269 * total (fun x => keep (S x) ((into G S x : Int) - 8)) -
        185 * shortfall G S) + 60 * total (fun x => keep (S x) (bareCount G S x : Int)) := by
    unfold shortfall
    simp only [← total_mul,← total_sub,← total_add]
    apply total_le
    intro x
    by_cases sx : S x
    · simpa only [keep,if_pos sx] using root_cancel h f sx
    · simp [keep,sx]
  rw [total_keep,h.size,degree_excess h,bare_total] at rows
  have cols := all_columns h f
  omega

end Erdos151.Order67.LocalHall
