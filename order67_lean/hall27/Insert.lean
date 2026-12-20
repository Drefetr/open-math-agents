import order67_lean.hall27.Base

/-! Safe insertions and payments at genuine exterior incidences.
All scores, payments and credits use units of one fifth. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
open scoped Classical

variable {G : Host} {S A : Set67} {v x y : V}

theorem enlarged_size (hx : ¬ A x) :
    count (fun z => z = x ∨ A z) = count A + 1 := by
  have upper := count_cover_le (S := A) (T := fun z => z = x)
    (U := fun z => z = x ∨ A z) (fun _ h => h.symm)
  rw [count_singleton] at upper
  exact Nat.le_antisymm upper
    (count_lt (v := x) (fun _ h => .inr h) (.inl rfl) hx)

theorem enlarged_into (G : Host) (A : Set67) (x y : V) :
    into G (fun z => z = x ∨ A z) y ≤ into G A y + 1 := by
  have cover := count_cover_le (S := fun z => A z ∧ G.adj y z)
    (T := fun z => z = x) (U := fun z => (z = x ∨ A z) ∧ G.adj y z)
    (fun _ h => h.1.symm.imp_left fun a => ⟨a,h.2⟩)
  rw [count_singleton] at cover
  exact cover

private theorem enlarged_miss (miss : ¬ G.adj y x) (A : Set67) :
    into G (fun z => z = x ∨ A z) y = into G A y := by
  apply Nat.le_antisymm
  · exact count_mono fun _ h => ⟨h.1.resolve_left (fun e => miss (e ▸ h.2)),h.2⟩
  · exact count_mono fun _ h => ⟨.inr h.1,h.2⟩

/-- A saturated inner degree forces zero actual contacts. With positive room,
the same quotient can be charged at each contact, even if each insertion
uses a different partner. -/
private theorem distribute {n room r : Int}
    (nn : 0 ≤ n) (capacity : n ≤ room) (surplus : 0 ≤ r) :
    n * (r / room) ≤ r := by
  by_cases saturated : room = 0
  · have noContact : n = 0 := by omega
    rw [noContact,Int.zero_mul]
    exact surplus
  · have qpos := Int.ediv_nonneg surplus (Int.le_trans nn capacity)
    have le := Int.mul_le_mul_of_nonneg_right capacity qpos
    rw [Int.mul_comm room] at le
    exact Int.le_trans le (Int.ediv_mul_le r saturated)

/-- Each inner bare incidence reserves three units per exterior contact.
Any positive number of inner bare incidences leaves at most four contacts. -/
private theorem bare_allowance {n b : Int} (nonneg : 0 ≤ b)
    (available : n + b ≤ 5) : n * (15*b) ≤ 60*b := by
  by_cases none : b = 0
  · simp [none]
  have bound := Int.mul_le_mul_of_nonneg_right (by omega : n ≤ 4)
    (by omega : 0 ≤ 15*b)
  omega

/-- The quotient in pay5 is exact for all pairs of contact degrees.
Only the disposable surplus in credit may be rounded down. -/
theorem pay5_exact {d p : Nat} (hd : 8 ≤ d ∧ d ≤ 12) (hp : 8 ≤ p ∧ p ≤ 12) :
    pay5 d p * (13 - (d : Int)) =
      max 0 (5 * (floorAt (d+1) - floorAt d) - 120 * (13 - (p : Int))) := by
  have grid : ∀ i j : Fin 5,
      let d := i.val + 8
      let p := j.val + 8
      pay5 d p * (13 - (d : Int)) =
        max 0 (5 * (floorAt (d+1) - floorAt d) - 120 * (13 - (p : Int))) := by decide
  have t := grid ⟨d-8,by omega⟩ ⟨p-8,by omega⟩
  simpa only [Nat.sub_add_cancel hd.1,Nat.sub_add_cancel hp.1] using t

theorem marked_promotion (single : into G A y = 1) (mark : 0 < into (marked G) A y)
    (fresh : ¬ A x) (e : G.adj y x) :
    point G (fun z => z = x ∨ A z) y - point G A y = 84 := by
  have larger : into G A y < into G (fun z => z = x ∨ A z) y :=
    count_lt (v := x) (fun _ h => ⟨.inr h.1,h.2⟩) ⟨.inl rfl,e⟩ (fun h => fresh h.1)
  have n : into G (fun z => z = x ∨ A z) y = 2 := by
    have := enlarged_into G A x y
    omega
  simp [point,keep,mark,single,n]
  decide

/-- The cost of a new hit is at most 120. In particular, the increase
from a marked singleton to a double hit is 180 − 96 = 84. -/
theorem point_insert (G : Host) (A : Set67) (x y : V) :
    point G (fun z => z = x ∨ A z) y ≤ point G A y + keep (G.adj x y) 120 := by
  by_cases e : G.adj x y
  · have := enlarged_into G A x y
    simp only [point,keep,e,if_true]
    split <;> split <;> split <;> split <;> omega
  · have miss : ¬ G.adj y x := fun t => e (G.symm t)
    have unmarked : ¬ (marked G).adj y x := fun t => miss t.1
    have zero : keep (G.adj x y) 120 = 0 := by simp [keep,e]
    simp [point,enlarged_miss miss,enlarged_miss unmarked,zero]

theorem score_insert (h : Local27 G S) (A : Set67) (x : V) :
    score G S (fun z => z = x ∨ A z) ≤
      score G S A + 120 * (13 - (into G S x : Int)) := by
  have le : score G S (fun z => z = x ∨ A z) ≤
      score G S A + total (fun y => keep (complement S y ∧ G.adj x y) 120) := by
    unfold score
    rw [← total_add]
    apply total_le
    intro y
    by_cases out : complement S y
    · simpa [keep,out] using point_insert G A x y
    · simp [keep,out]
  rw [total_keep] at le
  change _ ≤ score G S A + (into G (complement S) x : Int) * 120 at le
  have := partition_degree G S x
  have := degree_le h.four h.cap x
  omega

theorem surplus_nonneg (h : Local27 G S) (floors : Floors G S) (sv : S v) :
    0 ≤ score G S (L G S v) - 5 * floorAt (into G S v) :=
  Int.sub_nonneg_of_le
    (floors _ (fun _ t => t.1) (L_safe h v) (degree_range h sv).1)

/-- The enlarged set is only used to bound the original score. It need
not be the neighbourhood of another root. -/
theorem pays (h : Local27 G S) (floors : Floors G S) : Pays G S := by
  intro v x sv sx nonadj safe
  have fresh : ¬ L G S v x := fun t => nonadj t.2
  have size : count (fun z => z = x ∨ L G S v z) = into G S v + 1 := enlarged_size fresh
  have lo := (degree_range h sv).1
  have hi := h.cap _ safe
  rw [size] at hi
  have upper := score_insert h (L G S v) x
  have lower := floors _ (fun z t => t.elim (fun eq => eq.symm ▸ sx) (fun l => l.1))
    safe (by rw [size]; omega)
  rw [size] at lower
  have original := surplus_nonneg h floors sv
  unfold pay5 credit
  dsimp only
  apply Int.add_le_add_right
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem credit_low (h : Local27 G S) (floors : Floors G S) (sv : S v) :
    15 * (bareCount G S v : Int) ≤ credit G S v := by
  have hi := (degree_range h sv).2
  exact Int.le_add_of_nonneg_left (Int.ediv_nonneg (surplus_nonneg h floors sv) (by omega))

theorem credit_nonneg (h : Local27 G S) (floors : Floors G S) (sv : S v) :
    0 ≤ credit G S v :=
  Int.le_trans (by omega) (credit_low h floors sv)

theorem credit_budget (h : Local27 G S) (floors : Floors G S) (sv : S v) :
    (into G (complement S) v : Int) * credit G S v ≤
      score G S (L G S v) - 5 * floorAt (into G S v) + 60 * (bareCount G S v : Int) := by
  have split := partition_degree G S v
  have bound := degree_le h.four h.cap v
  have eight := h.minimum v sv
  have part : degree (inherited G S) v + bareCount G S v ≤ into G S v :=
    count_disjoint_le (fun _ t => ⟨t.2.2,t.1.1⟩) (fun _ t => ⟨t.1,t.2.1⟩)
      (fun _ t b => b.2.2 t.1.2)
  unfold credit
  dsimp only
  rw [Int.mul_add]
  exact Int.add_le_add
    (distribute (by omega) (by omega) (surplus_nonneg h floors sv))
    (bare_allowance (by omega) (by omega))

end Erdos151.Order67.LocalHall
