import order67_lean.master.LightEleven
import order67_lean.master.NineBound
import order67_lean.pathrank.Light

/-! Local constraints in a minimal witness, split into light and heavy
positions. The heavy degree budget includes both ends of each heavy edge. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Lower33
open scoped Classical
open private Eleven.split Eleven.cap Eleven.prod from order67_lean.pathrank.Eleven
open private LightInside.matching from order67_lean.master.LightEleven

private theorem inside_mantel {Q : Host} (k : K4Free Q) {i : V} {S : Set67}
    (sub : ∀ j, S j → Q.adj i j) :
    4 * edges (cut Q S) ≤ (count S : Int) * count S := by
  have tf : ∀ x y z, ¬ Tri (cut Q S) x y z :=
    fun x y z t => k i x y z (sub x t.1.2.1) (sub y t.2.1.2.1)
      (sub z t.2.2.2.1) (t.mono (cut_sub ..))
  have up := Weighted27.mantel tf S
  rw [mass_eq] at up
  have eq : cut (cut Q S) S = cut Q S :=
    Graph.ext (fun _ _ e => e.1) (fun _ _ e => ⟨e,e.2⟩)
  rw [eq] at up
  omega

private theorem heavy_budget {Q : Host} (k : K4Free Q) (m : Minimal Q) {i : V}
    (d : degree Q i = 8) {L H : Set67} (ls : ∀ j, L j → Q.adj i j)
    (hs : ∀ j, H j → Q.adj i j) (dis : ∀ j, L j → ¬ H j) :
    2 * edges (cut Q H) + mass Q L H ≤ 4 * (count H : Int) := by
  have hv : support Q i := WitnessCore.support_iff_degree_pos.mpr (by omega)
  rw [← mass_eq,mass_symm Q L H,Int.mul_comm,← total_keep]
  unfold mass
  rw [← total_add]
  apply total_le
  intro j
  by_cases q : H j
  · have bd : into Q (Q.adj i) j + 4 ≤ degree Q i :=
      (R13.root_strong k m hv).codegree k (hs j q)
    have le : into Q H j + into Q L j ≤ into Q (Q.adj i) j :=
      count_disjoint_le (fun r h => ⟨hs r h.1,h.2⟩) (fun r h => ⟨ls r h.1,h.2⟩)
        (fun r h l => dis r l.1 h.1)
    simp only [keep,if_pos q]
    omega
  simp [keep,q]

private theorem halve_shift {t l n : Int} (m : Int) (p : 2*t+4*l ≤ 2*n*n + 2*m) :
    t+2*l ≤ n*n + m := by
  rw [Int.mul_assoc] at p
  omega

theorem inside_counts {G Q : Host} (f : Facts G) (w : Witness G Q) (cov : CatalogueCover Q)
    (i : V) (S : Set67) (sub : ∀ j, S j → Q.adj i j) :
    let L := fun j => S j ∧ degree Q j = 8
    let H := fun j => S j ∧ ¬ degree Q j = 8
    let d : Int := degree Q i
    let l : Int := count L
    let h : Int := count H
    let a := edges (cut Q L)
    let b := edges (cut Q H)
    let c := mass Q L H
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 4*a ≤ l*l ∧ 4*b ≤ h*h ∧ c ≤ l*h ∧
    4*(a+b+c) ≤ (l+h)*(l+h) ∧ (d=8 → 2*a ≤ l) ∧
    (d=8 → a+b+c+2*l ≤ (l+h-5)*(l+h-5)+14) ∧
    (d=8 → 6 ≤ l+h → a+b+c ≤ 2*(l+h)-4) ∧
    (d=9 → a+b+c+2*l ≤ (l+h-6)*(l+h-6)+18) ∧ (d=8 → 2*b + c ≤ 4*h) := by
  intro L H d l h a b c
  dsimp only [d,l,h,a,b,c]
  have k := f.free.mono (w.1.trans (marked_sub G))
  have eight : MinEight Q := fun _ h => WitnessCore.minimum_degree k w.2 h
  have ls : ∀ j, L j → Q.adj i j := fun j h => sub j h.1
  have hs : ∀ j, H j → Q.adj i j := fun j h => sub j h.1
  have dis : ∀ j, L j → ¬ H j := fun _ l h => h.2 l.2
  have nn : 0 ≤ mass Q L H := by
    unfold mass
    rw [← total_zero]
    apply total_le
    intro j
    unfold keep
    split <;> omega
  obtain ⟨sz,eq⟩ := Eleven.split (P := S) Q (fun _ h => h.1) (fun _ h => h.1) dis
    (fun j h => (Classical.em (degree Q j = 8)).imp (fun p => ⟨h,p⟩) (fun p => ⟨h,p⟩))
  have size : (count S : Int) = (count L : Int) + (count H : Int) := by omega
  have ma := inside_mantel k sub
  have cap : twice (cut Q S) ≤ 2*(((count S:Int)*count S)/4) := by
    rw [twice_edges]; omega
  have dl : DenseLinks Q := fun _ d A ss lo => lightLink cov d A ss lo
  refine ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,nn,inside_mantel k ls,inside_mantel k hs,
    Eleven.prod Q L H,?_,?_,?_,?_,?_,?_⟩
  · rw [eq,size] at ma
    exact ma
  · intro d
    have mat := LightInside.matching (cov.diamond eight) (by omega : degree Q i = 8) ls
      (fun _ h => h.2)
    have := Eleven.cap Q L L 1 mat
    rw [mass_eq] at this
    omega
  · intro d
    have t := LightInside.lightShift k eight (cov.diamond eight) (cov.pair eight) dl
      (by omega : degree Q i = 8) sub cap
    rw [twice_edges,eq,size] at t
    exact halve_shift 14 t
  · intro d lo
    have t := dl i (by omega) S sub (by omega)
    rw [twice_edges,eq,size] at t
    omega
  · intro d
    have t := NineInside.nine_bound cov i (by omega) S sub
    rw [twice_edges,eq,size] at t
    exact halve_shift 18 t
  · intro d
    exact heavy_budget k w.2 (by omega : degree Q i = 8) ls hs dis

end Erdos151.Order67.Master
