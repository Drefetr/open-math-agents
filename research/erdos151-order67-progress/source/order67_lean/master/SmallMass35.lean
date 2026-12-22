import order67_lean.master.SmallPrice35
import order67_lean.master.MixedGeometry
import order67_lean.master.Slope34

/-! With 35 pure highs, both comparisons restrict to the same
32 low vertices, including the one inactive low. -/
namespace Erdos151.Order67.Master.Small35
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
noncomputable section
variable {G F : Host} {x : V}

def low (G : Host) (v : V) : Nat := Reduction.bareDegree G v - Selection.t G v

def weight (G : Host) (v : V) : Int := (degree G v : Int) + Reduction.bareDegree G v

def debit (G : Host) (v : V) : Int :=
  (low G v : Int) + if 6 ≤ Reduction.bareDegree G v then 0 else (degree G v : Int)

def lows (G : Host) : Set67 := fun v => ¬ high G v
def Pure (G : Host) : Prop := ∀ x, high G x → degree G x = Reduction.bareDegree G x

def stay (G : Host) (x : V) : Set67 := fun y => lows G y ∧ highExterior G x y

theorem low_eq (G : Host) (v : V) : low G v = into (Trim.bare G) (lows G) v := by
  have split := partition_degree (Selection.bareNet G) (high G) v
  change Selection.t G v + into (Trim.bare G) (lows G) v = Reduction.bareDegree G v at split
  unfold low
  omega

theorem size (h : Reduction.highCount G = 35) : count (lows G) = 32 := by
  have eq : count (high G) + count (lows G) = count (fun _ : V => True) := by
    refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ y z => z y)) (count_cover_le (fun i _ => Classical.em (high G i)))
  change count (high G) = 35 at h
  rw [count_all] at eq
  omega

private theorem spoke (p : Pure G) (off : high G x) {y : V}
    (e : G.adj x y) : Reduction.Bare G x y := by
  refine ⟨e,?_⟩
  intro c
  have := WitnessCore.support_iff_degree_pos.mp
    (show support (marked G) x from ⟨y,e,c⟩)
  have := degree_split G x
  have := p x off
  omega

theorem stay_size (h : Reduction.highCount G = 35) (p : Pure G) (off : high G x) :
    count (stay G x) + low G x = 32 := by
  rw [low_eq,← size h]
  refine Nat.le_antisymm (count_disjoint_le (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases e : G.adj x y
  · exact .inr ⟨hy,spoke p off e⟩
  exact .inl ⟨hy,trivial,fun d => hy (d.symm ▸ off),e⟩

private theorem remove (p : Pure G) (off : high G x) (sub : Sub F G) :
    mass F (stay G x) (highExterior G x) +
      neighbours G (fun y => (into F (lows G) y : Int) + keep (lows G y) (degree F y : Int)) x =
    Exterior41.total (fun y => keep (lows G y) (degree F y : Int)) := by
  have one : mass F (G.adj x) (lows G) = mass F (stay G x) (G.adj x) := by
    rw [mass_symm F (stay G x)]
    apply total_congr
    intro y
    by_cases h : G.adj x y
    · have eq : into F (lows G) y = into F (stay G x) y := by
        apply Nat.le_antisymm _ (count_mono (fun _ a => ⟨a.1.1,a.2⟩))
        apply count_mono
        intro z a
        exact ⟨⟨a.1,trivial,fun e => a.1 (e.symm ▸ off),
          fun t => (spoke p off h).2 ⟨z,G.symm t,G.symm (sub a.2)⟩⟩,a.2⟩
      rw [eq]
    · simp [keep,h]
  rw [neighbours_add,show neighbours G (fun y => (into F (lows G) y : Int)) x =
    mass F (G.adj x) (lows G) from rfl,one]
  unfold mass neighbours
  rw [← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : G.adj x y
  · simp [stay,highExterior,Weighted27.Ramsey.far,e,keep]
  by_cases a : lows G y
  · have s : stay G x y := ⟨a,trivial,fun h => a (h.symm ▸ off),e⟩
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


theorem low_mass (p : Pure G) (off : high G x)
    (top : Exterior41.total (fun y => keep (lows G y) (weight G y)) ≤ 548) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      548 - 2 * neighbours (Selection.bareNet G) (debit G) x := by
  have b := remove p off (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove p off (marked_sub G)
  have price : 2 * Exterior41.total (fun y => keep (lows G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (lows G y) (degree (marked G) y : Int)) ≤ 548 := by
    apply Int.le_trans _ top
    rw [← total_mul,← total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ ≤ _
    unfold weight keep
    split <;> omega
  have bill : 2 * neighbours G (fun y => (into (Trim.bare G) (lows G) y : Int) +
        keep (lows G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (lows G) y : Int) +
        keep (lows G y) (degree (marked G) y : Int)) x =
      2 * neighbours (Selection.bareNet G) (debit G) x := by
    rw [pure_neighbours (p _ off),← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply congrArg (fun w => neighbours G w x)
    funext y
    have z : into (marked G) (lows G) y = degree (marked G) y := by
      refine Nat.le_antisymm (count_mono fun _ h => h.2) (count_mono ?_)
      intro i a
      refine ⟨?_,a⟩
      intro hi
      have := WitnessCore.support_iff_degree_pos.mp
        (show support (marked G) i from ⟨y,(marked G).symm a⟩)
      have := degree_split G i
      have := p i hi
      omega
    rw [z,debit,low_eq]
    have := degree_split G y
    change 2 * (_ + keep _ (Reduction.bareDegree G y:Int)) + _ = _
    by_cases e : 6 ≤ Reduction.bareDegree G y
    · have := p y e
      simp only [keep,lows,high,e,not_true_eq_false,if_false,if_true]
      omega
    simp only [keep,lows,high,e,not_false_eq_true,if_false,if_true]
    omega
  omega

theorem clip_row (f : Facts G) (h : Reduction.highCount G = 35) (pr : PureRows G)
    (v : V) (pure : degree G v = Reduction.bareDegree G v) (large : 11 ≤ Reduction.bareDegree G v) :
    demand (Reduction.bareDegree G v) (low G v) ≤
      neighbours (Selection.bareNet G) (fun u => charge (Reduction.bareDegree G v) (low G u)) v := by
  let B := Selection.bareNet G
  have eq : neighbours B (fun u => charge (Reduction.bareDegree G v) (low G u)) v =
      neighbours B (fun u => ((Reduction.bareDegree G u : Int) - highBare G u) +
        (14 - (Reduction.bareDegree G v : Int))) v - privateDeficit G v := by
    unfold neighbours privateDeficit
    rw [← total_sub]
    apply total_congr
    intro u
    have := MixedPrice.t_le G u
    simp only [B,Selection.bareNet,keep,Initial34.ht,charge,low]
    split <;> omega
  rw [eq,neighbours_add,neighbours_const]
  have vb : degree B v = Reduction.bareDegree G v := rfl
  have z := pr v pure large
  have a := z.base
  have vb' := degree_le f.free f.cap v
  have s := MixedPrice.t_le G v
  have ht := Initial34.ht G v
  have c : privateContact G v = 4 * (34 - (highBare G v : Int)) +
      2 * neighbours B (fun u => (Reduction.bareDegree G u : Int) - highBare G u) v := by
    rw [privateContact,h,← neighbours_mul]
    rw [show ((35:Nat) : Int) - (highBare G v : Int) - 1 = 34 - (highBare G v : Int) by omega]
    rfl
  rw [c] at a
  rw [vb]
  unfold demand low
  rcases (show Reduction.bareDegree G v = 11 ∨ Reduction.bareDegree G v = 12 ∨ Reduction.bareDegree G v = 13 by omega) with b|b|b
  · have := z.zero11 b
    rw [b] at a ⊢
    simp only [if_true]
    omega
  · have := z.zero12 b
    rw [b] at a ⊢
    simp only [show ¬ (12 : Nat) = 11 by decide,if_false,if_true]
    omega
  · have := z.zero13 b
    rw [b] at a ⊢
    simp only [show ¬ (13 : Nat) = 11 by decide,show ¬ (13 : Nat) = 12 by decide,if_false]
    omega

end
end Erdos151.Order67.Master.Small35
