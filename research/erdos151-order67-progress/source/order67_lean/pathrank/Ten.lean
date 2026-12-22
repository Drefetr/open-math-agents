import order67_lean.pathrank.Restoration
import order67_lean.pathrank.SeedSlack

/-! The degree-ten test can be restricted to links with at least
seven outside light vertices. Move a charge of 22 for each heavy
common neighbour to the opposite position and apply Mantel there. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {H : Host} {X : Set67} {w : V}

def highIn (H : Host) (X : Set67) (w : V) : Set67 :=
  fun i => H.adj w i ∧ ¬ outsideLight H X i

private theorem fee_line {p j : Nat} (pj : j ≤ p) (hi : p ≤ 6) :
    52 * (p : Int) + tenPrice p j + 22 * j ≤ 484 := by
  unfold tenPrice
  split <;> omega

private theorem balance (crit : Failure.Critical H X) (out : ¬ X w) (d : degree H w = 10) :
    52 * linkPairs H w - tenAdjustment H X w + 304 * (count (highIn H X w) : Int) ≤
      4840 + 22 * mass H (highIn H X w) (highIn H X w) := by
  let S := H.adj w
  let R := highIn H X w
  have aux : 52 * linkPairs H w - tenAdjustment H X w + 304 * (count R : Int) +
      22 * mass H S R ≤ 484 * (degree H w : Int) + 22 * mass H R S + 22 * mass H R R := by
    rw [link_into]
    change 52 * mass H S S - total (fun i => keep (S i) (tenSigned H X w i)) +
      304 * (count R : Int) + 22 * mass H S R ≤
      484 * (count S : Int) + 22 * mass H R S + 22 * mass H R R
    unfold mass
    rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_mul,← total_mul,
      ← total_mul,← total_sub,← total_add,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    by_cases e : H.adj w i
    · have hi : into H S i + 4 ≤ degree H w := crit.codegree ⟨⟨i,e⟩,out⟩ e
      have dark : ¬ outsideLight H X w := fun t => by have := t.2; omega
      have pj : into H R i ≤ into H S i := count_mono fun _ t => ⟨t.1.1,t.2⟩
      have eq : tenFee H X w i = tenPrice (into H S i) (into H R i) := by
        unfold tenFee
        congr 1
        apply congrArg count
        funext z
        exact propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
      have := fee_line pj (by omega)
      have yes : S i := e
      have iffR : R i ↔ ¬ outsideLight H X i := ⟨fun h => h.2,fun h => ⟨e,h⟩⟩
      by_cases light : outsideLight H X i <;>
        simp only [keep,tenSigned,dark,yes,iffR,eq,light,not_true,not_false_eq_true,
          if_true,if_false] <;> omega
    · have no : ¬ S i := e
      have noR : ¬ R i := fun h => e h.1
      simp [keep,no,noR]
  rw [mass_symm H S R,d] at aux
  change _ + 304 * (count R : Int) ≤ 4840 + 22 * mass H R R
  omega

theorem tenMany (crit : Failure.Critical H X) (out : ¬ X w) (d : degree H w = 10)
    (many : 4 ≤ count (highIn H X w)) :
    52 * linkPairs H w - tenAdjustment H X w ≤ 3848 := by
  let R := highIn H X w
  let F := cut H R
  have tf : ∀ i j l, ¬ Tri F i j l := fun i j l t =>
    crit.four w i j l t.1.2.1.1 t.2.1.2.1.1 t.2.2.2.1.1 (t.mono (cut_sub ..))
  have eq : mass F R R = mass H R R := by
    apply total_congr
    intro i
    by_cases h : R i
    · have same : into F R i = into H R i :=
        Nat.le_antisymm (count_mono fun _ t => ⟨t.1,t.2.1⟩)
          (count_mono fun _ t => ⟨t.1,t.2,h,t.1⟩)
      simp [same]
    · simp [keep,h]
  have m := Weighted27.mantel tf R
  rw [eq] at m
  have b := balance crit out d
  have size : count R ≤ degree H w := count_mono fun _ t => t.1
  change 4 ≤ count R at many
  change _ + 304 * (count R : Int) ≤ 4840 + 22 * mass H R R at b
  have cases : count R = 4 ∨ count R = 5 ∨ count R = 6 ∨ count R = 7 ∨
      count R = 8 ∨ count R = 9 ∨ count R = 10 := by omega
  rcases cases with h|h|h|h|h|h|h <;> rw [h] at m b <;> omega

def TenFew (H : Host) (X : Set67) : Prop :=
  ∀ w, ¬ X w → degree H w = 10 → count (highIn H X w) ≤ 3 →
    52 * linkPairs H w - tenAdjustment H X w ≤ 3848

theorem TenFew.all (test : TenFew H X) (crit : Failure.Critical H X) : TenOnly H X := by
  intro w out d
  by_cases few : count (highIn H X w) ≤ 3
  · exact test w out d few
  exact tenMany crit out d (by omega)

#print axioms tenMany
end Erdos151.Order67.PathRank
