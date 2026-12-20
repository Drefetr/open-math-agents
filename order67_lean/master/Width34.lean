import order67_lean.master.Window33
import order67_lean.prices34.Trial

/-! Convert actual marked incidences and pure excess into the
rounded width of a point in the 34-high price table. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {F : Host}

/-- The X bit counts only vertices without incident marked edges. -/
noncomputable def pureX (F : Host) : Nat :=
  Reduction.total fun x => if support (marked F) x then 0 else Reduction.bareDegree F x - 9

noncomputable def cell (F : Host) : Prices34.Point :=
  ⟨exc (J F),crossing F,debt F,pureX F⟩

theorem marked_cut_size (k : K4Free F) (stop : NoSigning F) (few : crossing F ≤ 7) :
    twice (marked F) = 8 * (supportSize F : Int) + exc (J F) + 2 * crossing F := by
  rw [show 8 * (supportSize F : Int) + exc (J F) + 2 * crossing F =
      8 * (supportSize F : Int) + full F + crossing F by
    have := crossing_identity k
    omega]
  unfold full supportSize
  rw [← sum_degree,← indicator,← total_mul,← total_add,crossing_eq, mass_symm]
  unfold mass
  rw [← total_add]
  apply total_congr
  intro v
  by_cases a : active F v
  · simp only [complement,keep,a,not_true_eq_false,if_false,if_true]
    omega
  · have h := seven_degree k stop few v a
    unfold Selection.a at h
    have := degree_split F v
    simp only [complement,keep,a,not_false_eq_true,if_false,if_true]
    omega

theorem ambient_width (F : Host) : Selection.width F + twice (marked F) = 2 * twice F := by
  have h : twice (marked F) = Exterior41.total
      (fun v => (degree F v : Int) - Reduction.bareDegree F v) := by
    rw [← sum_degree]
    apply total_congr
    intro v
    have := degree_split F v
    omega
  unfold Selection.width
  rw [h,total_sub,total_add,sum_degree]
  omega

private theorem castPure (f : V → Nat) :
    (Reduction.total f : Int) = Exterior41.total (fun v => (f v : Int)) := by
  unfold Reduction.total Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Charge four units above nine at any mixed exterior vertex to
its at least five crossing edges. Pure vertices pay their exact excess. -/
theorem mixed_budget (k : K4Free F) (cap : Cap F) (stop : NoSigning F) (few : crossing F ≤ 7) :
    5 * twice F + 5 * shortfall F (active F) ≤
      3015 + 20 * (supportSize F : Int) + 4 * crossing F + 5 * (pureX F : Int) := by
  have base : Exterior41.total (fun _ => 45) = 3015 := by decide +kernel
  unfold supportSize pureX shortfall
  rw [← sum_degree,← base,← indicator,crossing_eq,mass_symm,castPure]
  unfold mass
  simp only [← total_mul,← total_add]
  apply Exterior41.total_le
  intro v
  by_cases a : active F v
  · simp only [complement,keep,a,not_true_eq_false,if_false,if_true]
    omega
  have h := seven_degree k stop few v a
  unfold Selection.a at h
  have := degree_le k cap v
  have d := degree_split F v
  simp only [complement,keep,a,not_false_eq_true,if_false,if_true]
  by_cases z : degree (marked F) v ≤ 4
  · have := heavy_pure k stop z
    have no : ¬ support (marked F) v := fun e => by
      have := WitnessCore.support_iff_degree_pos.mp e
      omega
    rw [if_neg no]
    omega
  omega

theorem cell_width (k : K4Free F) (cap : Cap F) (stop : NoSigning F)
    (size : supportSize F = 33) (hp : cell F ∈ Prices34.points) :
    Selection.width F ≤ (cell F).width := by
  have test : Prices34.points.all (fun p => decide (p.c = 0 ∨ p.c = 5)) = true :=
    by decide +kernel
  have opts : crossing F = 0 ∨ crossing F = 5 :=
    of_decide_eq_true (List.all_eq_true.mp test _ hp)
  have few : crossing F ≤ 7 := by omega
  have mass := marked_cut_size k stop few
  have budget := mixed_budget k cap stop few
  have d := debt_identity F
  have e := crossing_identity k
  have w := ambient_width F
  have g := twice_edges F
  have h := twice_edges (marked F)
  apply (Prices34.width_round (cell F)).2.2.2
  · have t : Prices34.points.all (fun p => decide (p.c = 5*p.m)) = true := by decide +kernel
    have eq : crossing F = 5 * (cell F).m := of_decide_eq_true (List.all_eq_true.mp t _ hp)
    change Selection.width F ≤ (594 - debt F - (debt F - exc (J F) - crossing F) +
      26 * (cell F).m - crossing F) + 18 * (34 - (cell F).m) + 2 * (pureX F : Int)
    omega
  · simp only [Prices34.Point.residue,cell]
    omega

end Erdos151.Order67.Master
