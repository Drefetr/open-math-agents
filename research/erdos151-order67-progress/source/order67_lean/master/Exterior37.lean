import order67_lean.master.Floor28Strong
import order67_lean.master.Spend37
import order67_lean.master.PriceRoot33
import order67_lean.master.Slope34
import order67_lean.master.CutBounds
import order67_lean.master.SlopeBill37
import order67_lean.master.Span37

/-! Count surviving active degrees in the two comparisons after a pure deletion. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G F : Host} {x : V}

def stay (G : Host) (x : V) : Set67 := fun y => active G y ∧ highExterior G x y

private theorem spoke (p : Exterior G) (off : ¬ active G x) {y : V}
    (h : G.adj x y) : Reduction.Bare G x y :=
  ⟨h,fun t => off (pure_no_mark p.pure (show (marked G).adj x y from ⟨h,t⟩))⟩

theorem stay_size (p : Exterior G) (off : ¬ active G x) :
    count (stay G x) + Selection.r G x = 30 := by
  rw [← p.size]
  refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases h : G.adj x y
  · exact .inr ⟨hy,spoke p off h⟩
  exact .inl ⟨hy,trivial,fun e => off (e ▸ hy),h⟩

private theorem remove (p : Exterior G) (off : ¬ active G x) (sub : Sub F G) :
    mass F (stay G x) (highExterior G x) +
      neighbours G (fun y => (into F (active G) y : Int) + keep (active G y) (degree F y : Int)) x =
    Exterior41.total (fun y => keep (active G y) (degree F y : Int)) := by
  have one : mass F (G.adj x) (active G) = mass F (stay G x) (G.adj x) := by
    rw [mass_symm F (stay G x)]
    apply total_congr
    intro y
    by_cases h : G.adj x y
    · have eq : into F (active G) y = into F (stay G x) y := by
        apply Nat.le_antisymm _ (count_mono (fun _ a => ⟨a.1.1,a.2⟩))
        apply count_mono
        intro z a
        exact ⟨⟨a.1,trivial,fun e => off (e ▸ a.1),
          fun t => (spoke p off h).2 ⟨z,G.symm t,G.symm (sub a.2)⟩⟩,a.2⟩
      rw [eq]
    · simp [keep,h]
  rw [neighbours_add,show neighbours G (fun y => (into F (active G) y : Int)) x =
    mass F (G.adj x) (active G) from rfl,one]
  unfold mass neighbours
  rw [← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : G.adj x y
  · simp [stay,highExterior,Weighted27.Ramsey.far,e,keep]
  by_cases a : active G y
  · have s : stay G x y := ⟨a,trivial,fun h => off (h ▸ a),e⟩
    have d : into F (highExterior G x) y + into F (G.adj x) y = degree F y := by
      refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.2) (fun _ h => h.2)
        (fun _ i j => i.1.2.2 j.1)) (count_cover_le ?_)
      intro z h
      by_cases t : G.adj x z
      · exact .inr ⟨t,h⟩
      exact .inl ⟨⟨trivial,fun q => e (q ▸ G.symm (sub h)),t⟩,h⟩
    simp only [keep,if_pos a,if_pos s,if_neg e]
    omega
  simp [stay,keep,a]

theorem active_mass (f : Facts G) (done : Complete G) (p : Exterior G) (off : ¬ active G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      540 - exc (J G) - 2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
  have b := remove p off (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove p off (marked_sub G)
  have parity : twice (marked G) = 240 + exc (J G) := by
    unfold exc
    rw [orderJ f.free,p.exactMarks,p.size]
    omega
  have price : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) +
      twice (marked G) ≤ (supportSize G : Int) * 26 := by
    unfold supportSize
    rw [← sum_degree,← total_keep,← total_mul,← total_add,← total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    have := degree_le f.free f.cap y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ + _ ≤ _
    by_cases h : active G y
    · simp only [keep,if_pos h]
      omega
    have := p.pure y h
    simp only [keep,if_neg h]
    omega
  rw [p.size] at price
  have debit : 2 * neighbours G (fun y => (into (Trim.bare G) (active G) y : Int) +
        keep (active G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (active G) y : Int) +
        keep (active G y) (degree (marked G) y : Int)) x =
      2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
    rw [pure_neighbours (p.pure _ off),← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply congrArg (fun w => neighbours G w x)
    funext y
    have z : into (marked G) (active G) y = degree (marked G) y :=
      Nat.le_antisymm (count_mono fun _ h => h.2)
        (count_mono fun _ h => ⟨pure_no_mark p.pure ((marked G).symm h),h⟩)
    rw [z]
    have := degree_split G y
    change 2 * ((Selection.r G y:Int) + keep _ (Reduction.bareDegree G y:Int)) + _ = _
    by_cases a : active G y
    · have := WitnessCore.active_low f.free f.cap a
      simp only [keep,if_pos a,if_neg (show ¬ 6 ≤ Reduction.bareDegree G y by omega)]
      omega
    have s : 6 ≤ Reduction.bareDegree G y := by
      rw [← p.pure y a]
      exact degree_ge f.free f.cap done y
    have := p.pure y a
    simp only [keep,if_neg a,if_pos s]
    omega
  omega

end Erdos151.Order67.Master.Spend37

/-! Every retained marked edge has both ends active. Thus a trimming
improves the two comparison bounds by the same number of incidences. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices
open private Erdos151.Order67.Master.Spend34.one from order67_lean.master.Slope34
variable {G F : Host} {x : V} {C P : Set67}

private theorem width (f : Facts G) (p : Exterior G) (off : ¬ active G x) :
    residual G (highExterior G x) ≤ Selection.width G -
      2 * neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x := by
  have deg := p.pure x off
  rw [pure_neighbours deg]
  have h := high_width G x
  obtain ⟨r,L,_⟩ := completedLinks f.free
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  have link := high_link L x
  simp [highLink,z] at link
  omega

private theorem retained_mass {D : Host} {c : Paint} (h : Trim.Valid G P D c)
    (sub : ∀ y, C y → P y) :
    mass (cut (Trim.side h true) P) C P + mass (cut (Trim.side h false) P) C P =
      mass (Trim.bare G) C P + mass (Trim.bare G) C P + mass D C P := by
  unfold mass into
  simp only [← indicator,take_out,← total_add]
  refine total_congr fun x => total_congr fun y => ?_
  have dis (e : D.adj x y) : ¬ Reduction.Bare G x y := fun t => t.2 (h.sub e).2
  by_cases a : C x
  · by_cases b : P y
    · by_cases e : D.adj x y
      · cases col : c x y <;>
          simp [cut,WitnessCore.restrict,Trim.side,Trim.bare,a,sub x a,b,e,dis e,col,keep]
      · have sides (i : Bool) : (cut (Trim.side h i) P).adj x y ↔ (Trim.bare G).adj x y :=
          ⟨fun t => t.1.resolve_right (fun q => e q.1),fun t => ⟨.inl t,sub x a,b⟩⟩
        rw [propext (sides true),propext (sides false)]
        simp [a,b,e,keep]
    · simp [b,keep]
  · simp [a,keep]

private theorem all_active (p : Exterior G) (x : V) (sub : Sub F (marked G)) :
    mass F (stay G x) (highExterior G x) = mass F (highExterior G x) (highExterior G x) := by
  apply total_congr
  intro y
  by_cases a : active G y
  · simp [stay,a]
  have z : into F (highExterior G x) y = 0 :=
    count_empty fun _ h => a (pure_no_mark p.pure (sub h.2))
  simp [keep,z]

theorem retained_root (l : Lower) (f : Facts G) (p : Exterior G)
    (hx : high G x) {D : Host} {c : Paint} {t : Int}
    (paint : Trim.Valid G (highExterior G x) D c)
    (paid : t ≤ 2*(mass (marked G) (highExterior G x) (highExterior G x) -
      mass D (highExterior G x) (highExterior G x))) :
    t + 2*(4*(ComparisonFloors.val Selection32.reduced12 (66-degree G x):Int) +
      2*neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) ≤
      2*Selection.width G := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  have sz : count (highExterior G x) = 66-degree G x := by
    have := high_exterior_size G x
    omega
  have side (i : Bool) := Selection32.validReduced12 l.nine l.ten (66-degree G x)
    _ (Trim.ok paint i).triangleFree _ (high_comparison f.cap (fun _ a => a) (Trim.ok paint i)) sz
  have a := side true
  have b := side false
  have m := Trim.side_mass paint
  have w := width f p off
  unfold residual at w
  omega

theorem retained_slope (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (hx : high G x) {D : Host} {c : Paint} {t : Int}
    (paint : Trim.Valid G (highExterior G x) D c)
    (paid : t ≤ 2*(mass (marked G) (highExterior G x) (highExterior G x) -
      mass D (highExterior G x) (highExterior G x)))
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    u*t + 2*(2*(30-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(30-(Selection.r G x:Int)))*b) ≤
      2*(v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(540-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := Erdos151.Order67.Master.Spend34.one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,retained_mass paint sub] at total
  have nc : (count C : Int) = 30 - (Selection.r G x : Int) := by
    have := stay_size p off
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f p off) nv)
    (Int.mul_le_mul_of_nonneg_left (active_mass f done p off) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  rw [all_active p x paint.sub] at total
  rw [all_active p x (F := marked G) (fun _ _ e => e)] at le
  have gain := Int.mul_le_mul_of_nonneg_left paid (Int.le_trans nv uv)
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,← Int.mul_assoc _ 2,Int.mul_comm _ 2] at total gain le ⊢
  simp only [Int.mul_assoc 2] at gain
  omega

end Erdos151.Order67.Master.Spend37

namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem exterior_of_zero (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (c : crossing G = 0) : Exterior G := by
  have pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v := by
    have z := (exterior_mass f.free stop (show crossing G ≤ 7 by omega)).2.mpr c
    intro v off
    have no : ¬ support (marked G) v := by
      intro m
      have sm : count (fun y => y = v) ≤ count (exposed G) :=
        count_mono fun _ t => t.symm ▸ (show exposed G v from ⟨off,m⟩)
      rw [count_singleton] at sm
      omega
    have := mt WitnessCore.support_iff_degree_pos.mpr no
    have := degree_split G v
    omega
  obtain ⟨size,_,marks⟩ := pure_partition f.free f.cap done pure
  exact ⟨by omega,pure,c,marks⟩

end Erdos151.Order67.Master.Spend37

/-! Deleting live vertices after removing a high root terminates as soon
as the surviving active set is too small for any witness. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {hit miss : Nat}

private theorem finish {P : Set67} (f : Facts G)
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ z + supportSize G ≤ count (live G P) + miss ∧
      residual G S + 18*(z : Int) ≤ residual G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo : order Q ≤ count (live G P) := count_mono (WitnessCore.supported_live w s)
  have := span Q w
  obtain ⟨v,hv,nine⟩ : ∃ v, live G P v ∧ 9 ≤ into (marked G) (live G P) v := by
    apply Classical.byContradiction
    intro no
    have pos := Int.le_trans (f.individual Q w) (energy_contains f.free w s)
    have nonpos : energy G P ≤ 0 := by
      rw [energy_live f.free,← show Exterior41.total (fun _ => 0) = 0 from by decide +kernel]
      apply Exterior41.total_le
      intro v
      by_cases h : live G P v
      · have small : ¬ 9 ≤ into (marked G) (live G P) v := fun t => no ⟨v,h,t⟩
        rw [keep,if_pos h]
        omega
      rw [keep,if_neg h]
    omega
  obtain ⟨pay,credit,eq⟩ := pay_step f.free hv
  have charge : 18 ≤ payAt G P v := by unfold payAt; omega
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by omega,by omega⟩
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,len,paid⟩ := finish f span done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

private def minimum (d j : Nat) : Int :=
  4*(ComparisonFloors.val Selection32.reduced12 (66-d-j) : Int) + 18*(j:Int)

private theorem mono {d j : Nat} (mid : 6 ≤ d) (top : d ≤ 13) (sm : j ≤ miss) (lim : miss ≤ 6) :
    minimum d miss ≤ minimum d j := by
  have scan : (List.range 8).all (fun i => (List.range 7).all fun m =>
    (List.range (m+1)).all fun b => decide (minimum (i+6) m ≤ minimum (i+6) b)) = true :=
    by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp scan (d-6) (List.mem_range.mpr (by omega))) miss
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel mid] at t

theorem rootAt (l : Lower) (f : Facts G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)))
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + min miss 4)
    (special : miss ≠ 5) : Sloped.RootAt G hit miss := by
  intro x hx
  have off : ¬ active G x := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hx
  have pure := p.pure x off
  have sz := high_exterior_size G x
  have mid : 6 ≤ degree G x := by rw [pure]; exact hx
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have mass := high_width G x
  have link := high_link L x
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  simp [highLink,z] at link
  rw [pure_neighbours pure]
  have fees := Selection32.validReduced12 l.nine l.ten
  by_cases good : Colourable (inherited G (highExterior G x))
  · have term := high_terminal (x := x) f.cap (fun _ a => a) good (fees _)
    rw [show count (highExterior G x) = 66 - degree G x by omega] at term
    unfold Sloped.feeAt
    dsimp only
    split <;> omega
  have bonus : ¬(miss = 5 ∧ Selection.r G x = 2) := fun h => special h.1
  obtain ⟨j,S,done,sub,size,len,paid⟩ := finish f span good
  have bound : count (live G (highExterior G x)) + Selection.r G x ≤ supportSize G := by
    refine count_disjoint_le (fun _ ⟨_,w,_,s⟩ => WitnessCore.support_sub_active w s)
      (fun _ h => h.1) ?_
    intro v livev b
    exact (WitnessCore.live_subset livev).2.2 b.2.1
  have term := high_terminal f.cap sub done (fees _)
  rw [show count S = 66 - degree G x - j by omega] at term
  have comp := mono mid (degree_le f.free f.cap x) (show j ≤ min miss 4 - Selection.r G x by omega) (by omega)
  unfold minimum at comp
  unfold Sloped.feeAt
  dsimp only
  rw [if_neg (fun h => good (can x hx h)),if_neg bonus,if_neg bonus]
  omega

end Erdos151.Order67.Master.Spend37

/-! The allowed number of missing witness vertices controls which high
roots support both types of comparison without an omission payment. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {hit miss : Nat}

theorem short37 (a : Local) (f : Facts G) (p : Exterior G)
    (fl : WitnessCore.OrderFloor G 28)
    (l : exc (J G) ≤ 28 ∨ 2 ≤ miss) (m : exc (J G) ≤ 34 ∨ 3 ≤ miss)
    (pos : 0 < miss) :
    ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss := by
  intro Q w
  have lo : 28 ≤ order Q := fl Q w
  have up : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have size := p.size
  have level := f.individual Q w
  have bound := omitted37 f p w
  have even := LowerDensity.even_exc Q
  have level' : 29 ≤ order Q → 20 ≤ exc Q := by
    intro q
    by_contra no
    have := f.rank Q w (by omega) (by omega) (by omega)
    omega
  have a28 : order Q = 28 → 22 ≤ exc Q := floor28_strong a f w
  have a29 : order Q = 29 → 22 ≤ exc Q := fun n => by
    have lower := level' (by omega)
    by_contra bad
    apply exclude20at29 a f w n
    omega
  have options : order Q = 28 ∨ order Q = 29 ∨ order Q = 30 := by omega
  rcases options with h|h|h <;> rw [h] at bound <;> omega

theorem plain (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x))) :
    Sloped.PlainBound G hit := by
  intro x hx met u v a b uv nv ok ok'
  obtain ⟨c,proper⟩ := can x hx met
  have := retained_slope l f done p hx (t := 0) (Trim.untrimmed proper) (by omega) u v a b uv nv ok ok'
  rw [Int.mul_zero] at this
  omega

end Erdos151.Order67.Master.Spend37

/-! The discarded active neighbours of a pure root are independent.
Thus r discarded neighbours inside an omitted set of size b force
at least b(9-b)+r(r-1) units of excess. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices LowerDensity
open scoped Classical
variable {G Q : Host}

variable {x : V} {hit : Nat}

theorem omitted_hits (f : Facts G) (p : Exterior G) (w : Witness G Q)
    (s : WitnessCore.Supported Q (highExterior G x)) :
    let b : Int := 30 - order Q
    let r : Int := Selection.r G x
    r ≤ b ∧ b*(9-b) + r*(r-1) ≤ exc (J G) - exc Q := by
  let B := fun v => active G v ∧ ¬ support Q v
  let H := fun v => active G v ∧ Reduction.Bare G x v
  have sub (v : V) (h : H v) : B v := ⟨h.1,fun q => (s v q).2.2 h.2.1⟩
  have sz : count B + order Q = 30 := by
    rw [← p.size]
    refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1)
      (fun _ h => WitnessCore.support_sub_active w h) (fun _ h q => h.2 q)) (count_cover_le ?_)
    intro v a
    by_cases s : support Q v
    · exact .inr s
    exact .inl ⟨a,s⟩
  have charge := crossingCharge (H := J G) (R := J G)
    (fun v ⟨_,e⟩ => minJ f.free v e.2.1) (inside w) (fun _ _ e => e)
  rw [mass_symm] at charge
  dsimp
  rw [show 30 - (order Q : Int) = (count B : Int) by omega,show Selection.r G x = count H by rfl]
  refine ⟨by have := count_mono sub;omega,Int.le_trans ?_ charge⟩
  rw [← total_keep,← total_keep,← total_add]
  apply Exterior41.total_le
  intro v
  by_cases b : B v
  · have adj : into (J G) B v < count B :=
      count_lt (S := fun u => B u ∧ (J G).adj v u) (fun _ h => h.1) b
        (fun h => (J G).loopless _ h.2)
    have split : degree (J G) v ≤ into (J G) B v + into (J G) (support Q) v := by
      apply count_cover_le
      intro u e
      by_cases a : support Q u
      · exact .inr ⟨a,e⟩
      exact .inl ⟨⟨e.2.2,a⟩,e⟩
    have := minJ f.free v b.1
    simp only [keep,if_pos b,if_pos (show complement (support Q) v from b.2)]
    split
    · next hv =>
      have cap : into (J G) B v + count H ≤ count B :=
        count_disjoint_le (fun _ h => h.1) sub
          (fun u e h => hv.2.2 ⟨u,G.symm h.2.1,G.symm e.2.1.1⟩)
      omega
    omega
  have h : ¬ H v := fun t => b (sub v t)
  simp only [keep,if_neg b,if_neg h]
  split <;> omega

set_option maxHeartbeats 900000 in
theorem hit37 (a : Local) (f : Facts G) (p : Exterior G)
    (fl : WitnessCore.OrderFloor G 28)
    (l : exc (J G) ≤ 28 ∨ 2 ≤ hit) (m : exc (J G) ≤ 36 ∨ 3 ≤ hit)
    (pos : 0 < hit) :
    ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
  intro x _ meets
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨small,bound⟩ := omitted_hits f p w s
  have lo : 28 ≤ order Q := fl Q w
  have level := f.individual Q w
  have even := LowerDensity.even_exc Q
  have level' : 29 ≤ order Q → 20 ≤ exc Q := by
    intro q
    by_contra no
    have := f.rank Q w (by omega) (by omega) (by omega)
    omega
  have a28 : order Q = 28 → 22 ≤ exc Q := floor28_strong a f w
  have a29 : order Q = 29 → 22 ≤ exc Q := fun n => by
    have lower := level' (by omega)
    by_contra bad
    apply exclude20at29 a f w n
    omega
  have orders : order Q = 28 ∨ order Q = 29 := by omega
  have hits : Selection.r G x = 1 ∨ Selection.r G x = 2 := by omega
  rcases orders with h|h <;> rcases hits with j|j <;>
    rw [h,j] at bound <;> omega

end Erdos151.Order67.Master.Spend37
