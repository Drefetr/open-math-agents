import order67_lean.master.Five36Geometry
import order67_lean.master.H38LiteMass

/-! One low outside the active support. All marked edges meet it or lie in the support. -/
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low debit lows Pure stay missingDegree missingBare)
open Five36 (Prices Row At)
open scoped Classical
variable {G : Host} {z : Int} {top : Nat}

structure Data (G : Host) (z : Int) (top : Nat) : Prop where
  hi : Reduction.highCount G = 38
  size : supportSize G = 28
  few : count (Selection.inactive G) ≤ 1
  inactive : ∀ x, Selection.inactive G x → (degree (marked G) x : Int) = crossing G
  marks : 224+z+(crossing G-5) ≤ Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int))
  level : top ≤ 24
  pure : Pure G
  positive : ∀ x, ¬ high G x → Reduction.bareDegree G x + 5 ≤ degree G x
  light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 490
  width : Selection.width G ≤ 1490
  parity : Selection.width G % 2 = 0

theorem geometry (f : Facts G) (pure : Pure G)
    (h : Reduction.highCount G = 38) (sz : supportSize G = 28)
    (ex : top ≤ 24) (extra : 24 ≤ exc (J G))
    (five : 5 ≤ crossing G) (lo : z ≤ exc (J G)+5) :
    Data G z top := by
  have k := f.free
  have cap := f.cap
  have card : count (Selection.inactive G) = 1 := by
    have := Across.inactive_count k cap
    omega
  have no_edge (x : V) (y : V) (e : (marked G).adj x y) : ¬high G x := by
    intro hx
    have := degree_split G x
    have := pure x hx
    have := WitnessCore.support_iff_degree_pos.mp (show support (marked G) x from ⟨y,e⟩)
    omega
  have ext : Exterior41.total (fun v => keep (¬active G v) (degree (marked G) v:Int)) = crossing G := by
    rw [crossing_eq,mass_symm]
    apply total_congr
    intro v
    by_cases a : active G v
    · simp [complement,keep,a]
    have incl (y) (e : (marked G).adj v y) : active G y := by
      apply Classical.byContradiction
      intro no
      have t : Selection.inactive G v := ⟨a,no_edge v y e⟩
      have u : Selection.inactive G y := ⟨no,no_edge y v ((marked G).symm e)⟩
      have neq : v ≠ y := fun q => (marked G).loopless _ (q ▸ e)
      have le : count (fun j => j=v) + count (fun j => j=y) ≤ count (Selection.inactive G) :=
        count_disjoint_le (fun _ m => m.symm ▸ t) (fun _ m => m.symm ▸ u)
          (fun _ h i => neq (h.symm.trans i))
      rw [count_singleton,count_singleton] at le
      omega
    have eq : into (marked G) (active G) v = degree (marked G) v :=
      Nat.le_antisymm (count_mono fun _ e => e.2) (count_mono fun _ e => ⟨incl _ e,e⟩)
    simp [keep,complement,a,eq]
  have d : exc (J G) + crossing G ≤ debt G := by
    rw [← crossing_identity k]
    exact full_le_debt k cap
  have lost : debt G ≤ Exterior41.total (missingBare G) := by
    rw [debt_eq]
    apply total_le
    intro v
    by_cases a : active G v
    · have lo : ¬ high G v := fun y => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y
      simp [missingBare,keep,a,lo]
    simp only [missingBare,keep,if_neg a]
    unfold high
    split <;> omega
  have dropped : 8-crossing G ≤ Exterior41.total (missingDegree G) := by
    have bound : Exterior41.total (fun u => keep (Selection.inactive G u) (8-crossing G)) ≤
        Exterior41.total (missingDegree G) := by
      apply total_le
      intro v
      have := degree_le k cap v
      by_cases a : Selection.inactive G v
      · have b : ¬ 6 ≤ Reduction.bareDegree G v := a.2
        have cnt : Exterior41.total (fun u => keep (u = v) (degree (marked G) v : Int)) ≤
            Exterior41.total (fun u => keep (¬ active G u) (degree (marked G) u : Int)) := by
          apply total_le
          intro u
          by_cases e : u = v
          · subst u
            simp [keep,a.1]
          simp only [keep,if_neg e]
          split <;> omega
        rw [total_keep,count_singleton,ext] at cnt
        have := degree_split G v
        simp only [missingDegree,keep,if_pos a,if_pos (show ¬ high G v from b)]
        omega
      simp only [missingDegree,keep,if_neg a]
      split <;> omega
    rw [total_keep,card] at bound
    omega
  have light : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 490 := by
    have sum : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) +
        Exterior41.total (missingBare G) + Exterior41.total (missingDegree G) =
        (count (lows G) : Int) * 18 := by
      rw [← total_add,← total_add,← total_keep]
      apply total_congr
      intro v
      unfold lows Small35.weight missingBare missingDegree keep
      split <;> omega
    rw [size h] at sum
    omega
  have inactive (x) (a : Selection.inactive G x) : (degree (marked G) x : Int) = crossing G := by
    have unique (y) (b : Selection.inactive G y) : y = x := by
      apply Classical.byContradiction
      intro no
      have e : count (fun i => i = y) + count (fun i => i = x) ≤ count (Selection.inactive G) :=
        count_disjoint_le (fun _ h => h.symm ▸ b) (fun _ h => h.symm ▸ a)
          (fun _ hy hx => no (hy.symm.trans hx))
      rw [count_singleton,count_singleton] at e
      omega
    have eq : Exterior41.total (fun y => keep (¬ active G y) (degree (marked G) y : Int)) =
        Exterior41.total (fun y => keep (y = x) (degree (marked G) x : Int)) := by
      apply total_congr
      intro y
      by_cases e : y = x
      · subst y
        simp [keep,a.1]
      by_cases hy : active G y
      · simp [keep,e,hy]
      have hv : high G y := Classical.byContradiction fun nh => e (unique y ⟨hy,nh⟩)
      have := pure y hv
      have := degree_split G y
      simp only [keep,if_neg e]
      omega
    rw [total_keep,count_singleton,ext] at eq
    omega
  have eq : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
        twice (marked G) - crossing G := by
    rw [← ext,← sum_degree,← total_sub]
    apply total_congr
    intro v
    by_cases a : active G v <;> simp [keep,a]
  have full_count : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
        8*(supportSize G:Int)+full G := by
    unfold full supportSize
    rw [← indicator,← total_mul,← total_add]
    apply total_congr
    intro v
    by_cases a : active G v <;> simp [keep,a]
  have := crossing_identity k
  refine ⟨h,sz,(by omega),inactive,(by omega),ex,pure,?_,light,?_,?_⟩
  · intro x y
    have := degree_split G x
    by_cases on : active G x
    · have := minJ k x on
      have := degree_mono (show Sub (J G) (marked G) from fun _ _ e => e.1) x
      omega
    have := inactive x ⟨on,y⟩
    omega
  · have := ambient_width G
    have := twice_edges G
    have flat : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
    have upper : twice G ≤ 871 := by
      rw [← sum_degree,← flat]
      exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le k cap v)
    omega
  have := ambient_width G
  have := twice_edges (marked G)
  omega
end Erdos151.Order67.Master.H38Lite
