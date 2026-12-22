import order67_lean.master.SecMark
import order67_lean.pathrank.Accounting

/-! For five inactive lows, at most eight marked edges join two
inactive lows. The two orientations of every edge between an inactive
low and a high cancel in the signed exterior degree count. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 LowerPrices Lower33 PathRank
open scoped Classical
open private partition_mantel turan_num from order67_lean.pathrank.Accounting

variable {G : Host}

private theorem atMostFive (k : K4Free G) {I : Set67} (size : count I = 5) :
    mass G I I ≤ 16 := by
  have pos : ∃ v, I v := by
    apply Classical.byContradiction
    intro no
    have : count I = 0 := count_empty fun v h => no ⟨v,h⟩
    omega
  obtain ⟨A,B,v,_,_,a,card,bd⟩ := maxcut G I pos
  have t := partition_mantel (v := v) (A := A) k (fun i h => (a i h).2)
  have lim : 3 * mass G I I ≤ 2 * ((count I : Int) * count I) := by
    rw [card]
    exact turan_num (by omega)
  rw [size] at lim
  omega

theorem sec_mark (k : K4Free G) (cap : Cap G) (h : Reduction.highCount G = 34)
    (size : supportSize G = 28) :
    -16 ≤ Exterior41.total (fun v => secMark (key G v) (degree G v) (Selection.a G v)) := by
  let I := Selection.inactive G
  let Y := high G
  let M := marked G
  have five : count I = 5 := by
    have := inactive_count k cap
    unfold I
    omega
  have limit : mass M I I ≤ 16 := atMostFive (k.mono (marked_sub G)) five
  have paid : mass M Y I ≤
      Exterior41.total (fun v => secMark (key G v) (degree G v) (Selection.a G v)) +
        mass M I Y + mass M I I := by
    unfold mass
    rw [← total_add,← total_add]
    apply Exterior41.total_le
    intro v
    have split := degree_split G v
    have part := partition_degree M (active G) v
    have bound : into M (complement (active G)) v ≤ into M Y v + into M I v := by
      apply count_cover_le
      intro w hw
      by_cases y : Y w
      · exact .inl ⟨y,hw.2⟩
      exact .inr ⟨⟨hw.1,y⟩,hw.2⟩
    have sub : into M I v ≤ into M (complement (active G)) v :=
      count_mono fun _ e => ⟨e.1.1,e.2⟩
    have paid : degree G v - (key G v).b - Selection.a G v =
        into M (complement (active G)) v := by
      change degree G v - Reduction.bareDegree G v - into M (active G) v = _
      unfold M at *
      omega
    have hy : (key G v).high = true ↔ Y v := key_high G v
    have hi : I v ↔ ¬ active G v ∧ ¬ Y v := Iff.rfl
    have off : active G v → ¬ Y v :=
      fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a)
    simp only [keep,secMark,key_active,paid,hy,hi]
    by_cases a : active G v
    · simp [a,off a]
    by_cases y : Y v <;> simp [a,y] <;> omega
  rw [mass_symm M Y I] at paid
  omega

end Erdos151.Order67.Master.Across
