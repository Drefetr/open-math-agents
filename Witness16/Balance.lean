import Witness16.Screens

/-!
A second, independently cancelling light-heavy price. Only the net
contribution at a vertex is read from its link chart.
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Master
open scoped Classical

variable {Q : Host} {v : V} {g : PathRank.Group} {m : Nat}

noncomputable def charge (Q : Host) (x y : V) : Int :=
  fee (into Q (Q.adj x) y) (count fun z =>
    Q.adj x z ∧ Q.adj y z ∧ ¬ outsideLight Q (fun _ => False) z)

noncomputable def transfer (Q : Host) (x y : V) : Int :=
  keep (degree Q x = 8) (charge Q x y) - keep (degree Q y = 8) (charge Q x y)

noncomputable def received (Q : Host) (x : V) : Int :=
  Exterior41.neighbours Q (transfer Q x) x

theorem charge_symm (Q : Host) (x y : V) : charge Q x y = charge Q y x := by
  unfold charge into
  congr 2
  · funext z
    exact propext And.comm
  · funext z
    exact propext ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem cancellation (Q : Host) : total (received Q) = 0 := by
  let f := fun x y => keep (Q.adj x y) (transfer Q x y)
  have eq : total (fun x => total (f x)) + total (fun y => total (fun x => f x y)) = 0 := by
    rw [← total_add]
    apply Eq.trans _ total_zero
    apply total_congr
    intro x
    rw [← total_add]
    apply Eq.trans _ total_zero
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · simp only [f,keep,e,Q.symm e,if_true,transfer,charge_symm Q y x]
      omega
    · have ne : ¬ Q.adj y x := fun h => e (Q.symm h)
      simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun x => total (f x)) = 0
  omega

theorem at_position (k : K4Free Q) (mini : Minimal Q) (a : Chart Q v g m)
    (i : Fin g.rows.length) : entry g.rows m i = transfer Q v (a.f i) := by
  have lo : ∀ w, outsideSet Q (fun _ => False) w → 8 ≤ degree Q w :=
    fun _ hw => WitnessCore.minimum_degree k mini hw.1
  have h : bits g.rows.length (g.rows.get i &&& m) =
      count (fun z => Q.adj v z ∧ Q.adj (a.f i) z ∧ ¬ outsideLight Q (fun _ => False) z) := by
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ t => t.1)
    intro j
    simp only [Nat.testBit_and,Bool.and_eq_true,a.row,a.mark lo,a.adj,true_and]
  have pr : fee (bits g.rows.length (g.rows.get i))
      (bits g.rows.length (g.rows.get i &&& m)) = charge Q v (a.f i) := by
    rw [a.codegree,h]
    simp only [joint,and_true,charge,into]
  dsimp only [entry]
  rw [pr]
  simp only [a.mark lo,outsideLight,not_false_eq_true,true_and,transfer,a.size,keep]
  by_cases light : degree Q (a.f i) = 8 <;> simp [light]

open private Erdos151.Order67.PathRank.transport from order67_lean.pathrank.SeedSlack

theorem transfer_chart (k : K4Free Q) (mini : Minimal Q) (a : Chart Q v g m) :
    balance g.rows m = received Q v := by
  unfold balance received
  rw [← Erdos151.Order67.PathRank.transport a]
  have eq : entry g.rows m = transfer Q v ∘ a.f := funext (at_position k mini a)
  rw [eq]

theorem received_large (hd : 10 ≤ degree Q v) :
    12 ≤ received Q v + 23 * ((degree Q v : Int) - 8) := by
  have bound : -3 * (degree Q v : Int) ≤ received Q v := by
    change -3 * (count (Q.adj v) : Int) ≤ _
    rw [← indicator,← total_mul]
    unfold received Exterior41.neighbours
    apply total_le
    intro y
    have small : 0 ≤ charge Q v y ∧ charge Q v y ≤ 3 := by
      unfold charge fee
      split_ifs <;> omega
    unfold transfer keep
    split_ifs <;> omega
  omega

end Erdos151.Witness16
