import order67_lean.master.Wide37Geometry
import order67_lean.master.PeelTuran37
import order67_lean.master.H37DoubleLow

/-! Active, inactive, and mixed counts for the 37-high incidence prices. -/
namespace Erdos151.Order67.Master.Wide37
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
open Wide36 (core mark mixed positive support_core)
local notation "sumV" => Exterior41.total
variable {G : Host}

theorem exposed_count (f : Facts G) (done : Complete G) :
    count (exposed G) = count (Selection.inactive G) + count (Initial34.mixed G) := by
  have exp (v) : exposed G v ↔ Selection.inactive G v ∨ Initial34.mixed G v := by
    by_cases h : high G v
    · have off : ¬ active G v := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) h
      simp [exposed,Selection.inactive,Initial34.mixed,h,off]
    have hn := (support_core G v).mp (positive f.free f.cap done v h)
    simp [exposed,Selection.inactive,Initial34.mixed,h,hn]
  exact Nat.le_antisymm (count_cover_le fun x => (exp x).mp)
    (count_disjoint_le (fun x h => (exp x).mpr (.inl h)) (fun x h => (exp x).mpr (.inr h))
      (fun _ p q => p.2 q.1))

theorem cross_exposed (G : Host) :
    crossing G = sumV (fun v => keep (exposed G v) (Selection.a G v : Int)) := by
  rw [crossing_eq,mass_symm]
  apply total_congr
  intro v
  by_cases h : support (marked G) v
  · by_cases a : active G v <;> simp [Selection.a,keep,exposed,complement,h,a]
  have zero : into (marked G) (active G) v = 0 := count_empty fun i t => h ⟨i,t.2⟩
  simp [keep,exposed,complement,h,zero]

theorem cross_upper (f : Facts G) (G0 : count (Selection.inactive G) = 0) :
    crossing G ≤ (count (exposed G):Int)*7 := by
  rw [cross_exposed,← total_keep]
  apply Exterior41.total_le
  intro v
  by_cases h : exposed G v
  · have hv : 6 ≤ Reduction.bareDegree G v := by
      apply Classical.byContradiction
      intro no
      have : count (fun i => i = v) ≤ count (Selection.inactive G) :=
        count_mono (fun _ e => e.symm ▸ (show Selection.inactive G v from ⟨h.1,no⟩))
      rw [count_singleton] at this
      omega
    have := degree_split G v
    have := degree_le f.free f.cap v
    have le : Selection.a G v ≤ degree (marked G) v := count_mono fun _ t => t.2
    simp only [keep,if_pos h]
    omega
  simp [keep,h]

theorem active_limit (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 37) (q : Nat) (pos : 0 < q)
    (bound : crossing G + 2 * (((count (exposed G):Int) * (count (exposed G):Int))/3) <
      5 * (count (exposed G):Int) + q - 5) :
    ∀ v, q ≤ degree (marked G) v → active G v := by
  intro v hv
  apply Classical.byContradiction
  intro off
  have hv' : exposed G v := by
    refine ⟨off,WitnessCore.support_iff_degree_pos.mpr ?_⟩
    omega
  have pay : (count (exposed G):Int)*5 + (count (fun i => i = v):Int)*((q:Int)-5) ≤
      sumV (fun i => keep (exposed G i) (degree (marked G) i : Int)) := by
    rw [← total_keep,← total_keep,← total_add]
    apply Exterior41.total_le
    intro i
    by_cases e : i = v
    · subst i
      simp only [keep,if_pos hv',if_true]
      omega
    by_cases h : exposed G i
    · have := mark f.free stop i ((support_core G i).mpr h.2)
      simp only [keep,if_pos h,if_neg e]
      omega
    simp [keep,e,h]
  rw [count_singleton] at pay
  have ext := (exposedTuran37 f.free f.cap stop done eq).2
  rw [cross_exposed] at bound
  have bal : sumV (fun v => keep (exposed G v) ((Selection.a G v:Int) - degree (marked G) v)) =
      sumV (fun v => keep (exposed G v) (Selection.a G v:Int)) -
      sumV (fun v => keep (exposed G v) (degree (marked G) v : Int)) := by
    rw [← total_sub]
    apply total_congr
    intro i
    by_cases h : exposed G i <;> simp [keep,h]
  rw [bal] at ext
  omega

theorem allPure (no : count (Initial34.mixed G) = 0) (v : V) (h : high G v) :
    degree G v = Reduction.bareDegree G v := by
  apply Classical.byContradiction
  intro bad
  have hit : Initial34.mixed G v := ⟨h,(support_core G v).mp bad⟩
  have : count (fun i => i = v) ≤ count (Initial34.mixed G) :=
    count_mono (fun _ e => e.symm ▸ hit)
  rw [count_singleton] at this
  omega

end Erdos151.Order67.Master.Wide37
