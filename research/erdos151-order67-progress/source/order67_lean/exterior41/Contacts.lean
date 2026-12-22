import order67_lean.exterior41.Sums

/-! Counts use ambient adjacency. No vertex outside the chosen Y is
charged, even when more than 41 vertices lie outside the witness. -/

namespace Erdos151.Order67.Exterior41
open Reduction
open scoped Classical

noncomputable def into (G : Host) (S : Set67) (x : V) :=
  count (fun y => S y ∧ G.adj x y)

noncomputable def hits (G Q : Host) (v : V) := into G (Q.adj v)

noncomputable def clipped (G Q : Host) (Y : Set67) (v : V) :=
  total fun y => keep (Y y) (min 2 (hits G Q v y : Int))

noncomputable def reached (G Q : Host) (Y : Set67) (v : V) :=
  count fun y => Y y ∧ 0 < hits G Q v y

noncomputable def singles (G Q : Host) (Y : Set67) (v : V) :=
  count fun y => Y y ∧ hits G Q v y = 1

variable {G Q : Host} {Y : Set67} {v : V}

theorem clip_count (G Q : Host) (Y : Set67) (v : V) :
    clipped G Q Y v = 2 * (reached G Q Y v : Int) - (singles G Q Y v : Int) := by
  unfold clipped reached singles
  rw [← indicator,← indicator,← total_mul,← total_sub]
  apply total_congr
  intro y
  by_cases h : Y y <;> simp [keep,h]
  split <;> split <;> omega

theorem single_le_reached (G Q : Host) (Y : Set67) (v : V) :
    singles G Q Y v ≤ reached G Q Y v :=
  count_mono fun _ h => ⟨h.1,Nat.lt_of_lt_of_eq (by decide : 0 < 1) h.2.symm⟩

theorem anchor_safe (h4 : K4Free G) (w : Witness G Q) (v : V) : Safe G (Q.adj v) := by
  have h := safe_neighbourhood h4 v
  exact ⟨fun x a y b z c => h.1 x (w.1 a).1 y (w.1 b).1 z (w.1 c).1,
    fun x a y b => h.2 x (w.1 a).1 y (w.1 b).1⟩

/-- In particular a root of degree twelve sees at most one member of Y. -/
theorem available (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (x : V) :
    into G Y x + degree Q x ≤ 13 := by
  apply Nat.le_trans _ (degree_le h4 cap x)
  exact count_disjoint_le (fun _ h => h.2) (fun _ e => (w.1 e).1)
    (fun y h e => sub y h.1 ⟨x,Q.symm e⟩)

theorem raw_contacts (G Q : Host) (Y : Set67) (v : V) :
    total (fun y => keep (Y y) (hits G Q v y : Int)) =
      neighbours Q (fun x => (into G Y x : Int)) v := by
  unfold hits into neighbours
  simp only [← indicator,take_out]
  rw [transpose]
  refine total_congr fun x => total_congr fun y => ?_
  have eq := propext (show G.adj y x ↔ G.adj x y from ⟨fun e => G.symm e,fun e => G.symm e⟩)
  by_cases h : Y y <;> by_cases e : Q.adj v x <;> simp [keep,h,e,eq]

theorem capacity (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (v : V) :
    clipped G Q Y v ≤ 5 * (degree Q v : Int) - excess Q v := by
  have raw : clipped G Q Y v ≤ total (fun y => keep (Y y) (hits G Q v y : Int)) := by
    apply total_le
    intro y
    by_cases h : Y y <;> simp [keep,h]
    omega
  rw [raw_contacts] at raw
  have bound : neighbours Q (fun x => (into G Y x : Int) + weight Q x) v ≤
      neighbours Q (fun _ => 5) v := by
    apply neighbours_le
    intro x e
    rw [incident_weight e]
    have := available h4 cap w sub x
    omega
  rw [neighbours_add,neighbours_const,Int.mul_comm] at bound
  unfold excess
  omega

/-- P bare singles, l marked singles, j selected positions, r groups of five.
B is any upper bound for P+r. -/
theorem clip_lower {j l P r : Nat} {B : Int}
    (split : singles G Q Y v = P + l)
    (indep : l ≤ 2*j + r) (budget : (P : Int) + r ≤ B) :
    let q := (reached G Q Y v : Int) - j
    max q (2*q-B) ≤ clipped G Q Y v := by
  have := single_le_reached G Q Y v
  rw [clip_count]
  dsimp
  omega

end Erdos151.Order67.Exterior41
