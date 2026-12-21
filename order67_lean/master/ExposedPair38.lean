import order67_lean.master.Wide36Geometry
import order67_lean.master.Initial34
import order67_lean.master.PeelTuran35

/-! At eight crossing edges and two exposed vertices, each has
exactly four marked neighbours in the active graph and the two
vertices are joined by a marked edge. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open Wide36 (core mark positive support_core)
local notation "sumV" => Exterior41.total
variable {G : Host}

private theorem exposed_split38 (f : Facts G) (done : Complete G)
    (hi : Reduction.highCount G = 38) :
    count (exposed G) + supportSize G = 29 + count (Initial34.mixed G) := by
  have exp (v) : exposed G v ↔ Selection.inactive G v ∨ Initial34.mixed G v := by
    by_cases h : high G v
    · have off : ¬ active G v := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) h
      simp [Selection.inactive,Initial34.mixed,h,off,exposed]
    have p := (support_core G v).mp (positive f.free f.cap done v h)
    simp [Selection.inactive,Initial34.mixed,h,exposed,p]
  have add : count (exposed G) = count (Selection.inactive G) + count (Initial34.mixed G) :=
    Nat.le_antisymm (count_cover_le fun x => (exp x).mp)
      (count_disjoint_le (fun x h => (exp x).mpr (.inl h)) (fun x h => (exp x).mpr (.inr h))
        (fun _ p q => p.2 q.1))
  have := Across.inactive_count f.free f.cap
  omega

theorem exposedPair38 (f : Facts G) (stop : NoSigning G)
    (cnt : count (exposed G) = 2) (c : crossing G = 8)
    (v : V) (hv : exposed G v) :
    degree (marked G) v = 5 ∧
      ∀ u, exposed G u → u ≠ v → (marked G).adj v u := by
  have one (x : V) (a : exposed G x) :
      count (fun y => exposed G y ∧ y ≠ x) ≤ 1 := by
    have := count_lt (S := fun y => exposed G y ∧ y ≠ x)
      (fun y h => h.1) a (fun h => h.2 rfl)
    omega
  have split (x : V) :
      Selection.a G x + into (marked G) (exposed G) x = degree (marked G) x := by
    have same : into (marked G) (complement (active G)) x = into (marked G) (exposed G) x :=
      Nat.le_antisymm (count_mono fun _ h => ⟨⟨h.1,x,(marked G).symm h.2⟩,h.2⟩)
        (count_mono fun _ h => ⟨h.1.1,h.2⟩)
    rw [← same]
    exact partition_degree (marked G) (active G) x
  have le (x : V) (a : exposed G x) : into (marked G) (exposed G) x ≤ 1 :=
    Nat.le_trans (count_mono fun y h => ⟨h.1,fun eq => (marked G).loopless x (eq ▸ h.2)⟩) (one x a)
  have sum : sumV (fun u => keep (exposed G u) (Selection.a G u : Int)) = crossing G := by
    rw [crossing_eq,mass_symm]
    apply total_congr
    intro u
    by_cases b : active G u
    · simp [exposed,complement,b,keep]
    by_cases p : support (marked G) u
    · simp [Selection.a,exposed,complement,b,p,keep]
    have z : into (marked G) (active G) u = 0 := count_empty fun y hy => p ⟨y,hy.2⟩
    simp [exposed,complement,b,p,keep,z]
  have low : (count (exposed G):Int)*4 + ((Selection.a G v:Int)-4) ≤ crossing G := by
    have single : sumV (fun u => keep (u=v) ((Selection.a G v:Int)-4)) =
        (Selection.a G v:Int)-4 := by rw [total_keep,count_singleton];simp
    rw [← single,← sum,← total_keep,← total_add]
    apply Exterior41.total_le
    intro u
    by_cases e : u = v
    · subst u
      simp only [keep,if_pos hv,if_true]
      omega
    by_cases x : exposed G u
    · have := mark f.free stop u ((support_core G u).mpr x.2)
      have := le u x
      have := split u
      simp only [keep,if_pos x,if_neg e]
      omega
    simp [keep,x,e]
  have := mark f.free stop v ((support_core G v).mpr hv.2)
  have := le v hv
  have := split v
  refine ⟨by omega,?_⟩
  intro u hu ne
  apply Classical.byContradiction
  intro off
  have nil : into (marked G) (exposed G) v = 0 := by
    apply count_empty
    intro y h
    have nv : y ≠ v := fun eq => (marked G).loopless v (eq ▸ h.2)
    have eq : y = u := Exterior41.one (one v hv) ⟨h.1,nv⟩ ⟨hu,ne⟩
    exact off (eq ▸ h.2)
  omega

theorem activelight38 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (hi : Reduction.highCount G = 38) (sz : supportSize G = 28)
    (mx : count (Initial34.mixed G) = 1) (c : crossing G = 8) (lo : 22 ≤ exc (J G)) :
    sumV (fun v => keep (Small35.lows G v) (Small35.weight G v)) ≤ 489 := by
  have cnt : count (exposed G) = 2 := by have := exposed_split38 f done hi; omega
  have h : sumV (fun v => keep (Small35.lows G v) (Small35.weight G v)) + debt G ≤
      (supportSize G:Int)*18 + (count (Selection.inactive G):Int)*15 := by
    unfold supportSize
    rw [debt_eq,← total_keep,← total_keep,← total_add,← total_add]
    apply total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    unfold Small35.weight
    by_cases a : active G v
    · have neg : ¬ high G v := Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a)
      simp [Small35.lows,Selection.inactive,keep,a,neg]
      omega
    by_cases b : high G v
    · simp [Small35.lows,Selection.inactive,keep,a,b]
    have z := (exposedPair38 f stop cnt c v
      ⟨a,(support_core G v).mp (positive f.free f.cap done v b)⟩).1
    simp [Small35.lows,Selection.inactive,keep,a,b]
    unfold high at b
    omega
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have := Across.inactive_count f.free f.cap
  omega

theorem mixedAdj38 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (hi : Reduction.highCount G = 38) (sz : supportSize G = 29)
    (mx : count (Initial34.mixed G) = 2) (c : crossing G = 8) (_lo : 22 ≤ exc (J G)) :
    ∀ x y, Initial34.mixed G x → Initial34.mixed G y → x ≠ y → (marked G).adj x y := by
  have cnt : count (exposed G) = 2 := by have := exposed_split38 f done hi; omega
  have e (v : V) (h : Initial34.mixed G v) : exposed G v :=
    ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) h.1,h.2⟩
  intro x y a b ne
  exact (exposedPair38 f stop cnt c x (e x a)).2 y (e y b) (Ne.symm ne)

end Erdos151.Order67.Master
