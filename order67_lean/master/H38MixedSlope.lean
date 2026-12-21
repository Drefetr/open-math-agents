import order67_lean.master.SevenDrop
import order67_lean.master.H38MixedMass

namespace Erdos151.Order67.Master.H38Mixed
open Reduction Exterior41 Lower33 LowerPrices
open Spend34 (supports)
open private one side_mass from order67_lean.master.Slope34
variable {top : Nat} {z : Int}
variable {G : Host} {x : V}

private theorem stays (p : Data G z top) (off : ¬ active G x) (pure : degree G x = Reduction.bareDegree G x) :
    count (WitnessCore.live G (highExterior G x)) + Selection.r G x ≤ 29 := by
  have s := stay_size p off pure
  have le : count (WitnessCore.live G (highExterior G x)) ≤ count (stay G x) := by
    apply count_mono
    intro y h
    refine ⟨?_,WitnessCore.live_subset h⟩
    obtain ⟨Q,w,_,hy⟩ := h
    exact WitnessCore.support_sub_active w hy
  omega

theorem root_le (l : Lower) (f : Facts G) (p : Data G z top) (fl : WitnessCore.OrderFloor G 28)
    (x : V) (hx : high G x) (pure : degree G x = Reduction.bareDegree G x) :
    fee top (degree G x) (Selection.r G x) +
      2*neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x ≤
      Selection.width G := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  rw [pure_neighbours pure]
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have hl := high_link L x
  have width := high_width G x
  have zero : degree (marked G) x = 0 := by have := degree_split G x; have := pure; omega
  simp [highLink,zero] at hl
  have fees := Selection32.validReduced12 l.nine l.ten
  have size := high_exterior_size G x
  rw [fee,if_pos p.level]
  by_cases proper : Colourable (inherited G (highExterior G x))
  · have t := high_terminal (x := x) f.cap (fun _ h => h) proper (fees _)
    rw [show count (highExterior G x) = 66-degree G x-0 by omega] at t
    have val : minimum12 (degree G x) 0 ≤ residual G (highExterior G x) := by
      unfold minimum12
      omega
    unfold Small35.floor
    split <;> try split
    all_goals omega
  have sz := p.size
  obtain ⟨j,S,col,sub,card,one,len,_,pay,_⟩ :=
    seven_finish f.free f.cap fl f.individual (by omega) proper
  have t := high_terminal f.cap sub col (fees _)
  rw [show count S = 66-degree G x-j by omega] at t
  have val : minimum12 (degree G x) j ≤ residual G (highExterior G x) := by
    unfold minimum12
    omega
  have := stays p off pure
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · unfold Small35.floor
    split <;> try split
    all_goals omega
  rw [if_pos (show Selection.r G x = 0 by omega)]
  omega

private theorem width (f : Facts G) (deg : degree G x = Reduction.bareDegree G x) :
    residual G (highExterior G x) ≤ Selection.width G -
      2 * neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x := by
  rw [pure_neighbours deg]
  have h := high_width G x
  obtain ⟨r,L,_⟩ := completedLinks f.free
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  have link := high_link L x
  simp [highLink,z] at link
  omega

theorem slope (l : Lower) (f : Facts G) (p : Data G z top) (fl : WitnessCore.OrderFloor G 28)
    (x : V) (hx : high G x) (pure : degree G x = Reduction.bareDegree G x) (hit : 2 ≤ Selection.r G x)
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(29-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(29-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(489+(Selection.r G x:Int) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have good : Colourable (inherited G P) := by
    apply Classical.byContradiction
    intro no
    have := stays p off pure
    obtain ⟨Q,w,inside⟩ := WitnessCore.noncolourable_inherited_iff.mp no
    have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w inside))
    unfold P at sz
    omega
  obtain ⟨c,proper⟩ := good
  have paint := Trim.untrimmed proper
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,side_mass paint sub] at total
  have nc : (count C : Int) = 29 - (Selection.r G x : Int) := by
    have := stay_size p off pure
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f pure) nv)
    (Int.mul_le_mul_of_nonneg_left (active_mass f p off pure) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [P,C,dbl] at total
  apply Int.le_trans _ le
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  omega

end Erdos151.Order67.Master.H38Mixed
