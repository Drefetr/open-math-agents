import order67_lean.hall27.Exceptions

/-! A failing safe set must be inclusion-maximal inside S. A first hit
can earn 120 only for a new bare contact. Such contacts are independent
and miss every old anchor, so their number is bounded by 13 - d. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
open scoped Classical

variable {G : Host} {S A : Set67} {x y : V}

def unusedBare (G : Host) (S A : Set67) (x y : V) : Prop :=
  complement S y ∧ into G A y = 0 ∧ Bare G y x

theorem unused_cap (h : Local27 G S) (sub : ∀ i, A i → S i) (safe : Safe G A) (x : V) :
    count (unusedBare G S A x) ≤ 13 - count A := by
  obtain ⟨c,good⟩ := h.exterior
  let F := comparison G (complement S) c good
  have inc : Sub F G := fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1)
  have groups := make_groups (J := fun _ _ => False) h sub safe (comparison_ok good) inc
    (fun _ _ _ f => f.elim) (fun _ _ _ _ f => f.elim)
  apply base_alpha groups (unusedBare G S A x) (fun _ a => .inl ⟨a.1,a.2.1⟩)
  exact fun i j a b e => a.2.2.2 ⟨j,G.symm (inc e),b.2.2.1⟩

theorem first_price (out : complement S y) (edge : G.adj x y)
    (miss : ¬ unusedBare G S A x y) :
    point G (fun z => z = x ∨ A z) y ≤ point G A y + 96 := by
  have upper := enlarged_into G A x y
  by_cases zero : into G A y = 0
  · have common : Common G y x := Classical.byContradiction
      (fun n => miss ⟨out,zero,G.symm edge,n⟩)
    have le : count (fun z => z = x) ≤ into (marked G) (fun z => z = x ∨ A z) y :=
      count_mono (fun z eq => ⟨.inl eq,eq.symm ▸ And.intro (G.symm edge) common⟩)
    rw [count_singleton] at le
    have hi : into (marked G) (fun z => z = x ∨ A z) y ≤ into G (fun z => z = x ∨ A z) y :=
      count_mono (fun _ a => ⟨a.1,a.2.1⟩)
    have eq : into G (fun z => z = x ∨ A z) y = 1 := by omega
    simp [point,keep,zero,eq,show 0 < into (marked G) (fun z => z = x ∨ A z) y by omega]
    <;> decide
  · have low : 96 ≤ point G A y := by
      simp only [point,keep]
      split <;> split <;> omega
    have hi : point G (fun z => z = x ∨ A z) y ≤ 180 := by
      simp only [point,keep]
      split <;> split <;> omega
    omega

theorem insert_cap (h : Local27 G S) (sub : ∀ i, A i → S i) (safe : Safe G A)
    (sx : S x) : score G S (fun z => z = x ∨ A z) ≤
      score G S A + 96 * 5 + 24 * ((13 - count A : Nat) : Int) := by
  have cap := unused_cap h sub safe x
  have upper : score G S (fun z => z = x ∨ A z) ≤ score G S A +
      total (fun y => keep (complement S y ∧ G.adj x y) 96) +
      total (fun y => keep (unusedBare G S A x y) 24) := by
    unfold score
    rw [← total_add,← total_add]
    apply total_le
    intro y
    by_cases out : complement S y
    · by_cases e : G.adj x y
      · by_cases u : unusedBare G S A x y
        · have old := point_insert G A x y
          simp [keep,e,out,u] at old ⊢
          omega
        · simpa [keep,out,e,u] using first_price out e u
      · have u : ¬ unusedBare G S A x y := fun t => e (G.symm t.2.2.1)
        simpa [keep,e,out,u] using point_insert G A x y
    · have u : ¬ unusedBare G S A x y := fun t => out t.1
      simp [keep,out,u]
  rw [total_keep,total_keep] at upper
  change _ ≤ _ + (into G (complement S) x : Int) * 96 + _ at upper
  have := partition_degree G S x
  have := degree_le h.four h.cap x
  have := degree_range h sx
  omega

theorem failed_maximal (h : Local27 G S) (sub : ∀ i, A i → S i) (safe : Safe G A)
    (lo : 8 ≤ count A) (bad : score G S A < 5 * floorAt (count A))
    (sx : S x) (fresh : ¬ A x) : ¬ Safe G (fun z => z = x ∨ A z) := by
  intro larger
  obtain ⟨c,good⟩ := h.exterior
  obtain ⟨J,_,_,_,row⟩ := failed_floor h good sub safe lo bad
  have cases : count A = 8 ∨ count A = 10 := row.imp And.left And.left
  have sz := enlarged_size fresh
  have floor : 5 * floorAt (count A + 1) ≤ score G S (fun z => z = x ∨ A z) := by
    rw [← sz]
    apply Int.le_of_not_gt
    intro gap
    obtain ⟨K,_,_,_,fail⟩ := failed_floor h good
      (fun i t => t.elim (fun eq => eq.symm ▸ sx) (sub i)) larger (by rw [sz]; omega) gap
    rcases fail with ⟨d,_⟩ | ⟨d,_⟩ <;> rw [sz] at d <;> omega
  have upper := insert_cap h sub safe sx
  rcases cases with d|d
  · rw [d] at bad floor upper
    change _ < 5 * 576 at bad
    change 5 * 696 ≤ _ at floor
    omega
  · have exactScore : score G S A = 4080 := by
      rw [score_eq]
      rcases row with ⟨d',_⟩ | ⟨_,_,r,w,_,l,_⟩ <;> omega
    rw [d] at floor upper
    change 5 * 936 ≤ _ at floor
    omega

/-- A different sufficient condition on the host. It only concerns the
number of bare singles at maximal safe subsets of the inner set. -/
theorem hall_of_maximal_singles (G : Host)
    (few : ∀ S, Local27 G S → 125 ≤ edges (inherited G S) →
      ∀ A : Set67, (∀ i, A i → S i) → Safe G A →
      (∀ i, S i → ¬ A i → ¬ Safe G (fun z => z = i ∨ A z)) →
      (count A = 8 → gSum A (singB G S A) ≤ 21) ∧
      (count A = 10 → gSum A (singB G S A) ≤ 33)) : Exterior41.Hall27 G := by
  intro S h many
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨c,good⟩ := h.exterior
  obtain ⟨A,J,sub,safe,gap,_,_,_,row⟩ := failed_cut h good bad
  have lo : 8 ≤ count A := by
    rcases row with ⟨d,_⟩ | ⟨d,_⟩ <;> omega
  have pair := few S h many A sub safe (fun _ => failed_maximal h sub safe lo gap)
  rcases row with ⟨d,_,a⟩ | ⟨d,_,_,_,_,_,p⟩
  · have := pair.1 d
    omega
  · have := pair.2 d
    omega

end Erdos151.Order67.LocalHall
