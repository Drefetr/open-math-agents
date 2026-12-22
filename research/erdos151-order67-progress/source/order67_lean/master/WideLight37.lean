import order67_lean.master.Wide36Geometry
import order67_lean.master.PeelTuran37

/-! At an exposed low the weight is bounded by ten plus its marked
degree. At a mixed high the corresponding constant is sixteen. This
counts all crossing edges once and all internal exterior edges twice. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Wide36
open scoped Classical
open private exposed_mass from order67_lean.master.PeelTuran35
local notation "sumV" => Exterior41.total
variable {G : Host} {ia m : Nat}

private theorem core_weight37 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (sz : supportSize G + ia = 30)
    (cnt : count (exposed G) = ia + m) (lo : 22 ≤ exc (J G)) :
    sumV (fun v => keep (core G v) (Small35.weight G v)) ≤
      540 - (22 + 8*(ia:Int) + 5*(m:Int) - mass (marked G) (exposed G) (exposed G)) +
        21*(m:Int) := by
  have k := f.free
  have cap := f.cap
  have c : sumV (fun v => keep (exposed G v) (Selection.a G v : Int)) = crossing G := by
    rw [crossing_eq,mass_symm]
    apply total_congr
    intro v
    by_cases a : active G v
    · simp [exposed,complement,a,keep]
    by_cases p : support (marked G) v
    · simp [Selection.a,exposed,complement,a,p,keep]
    have z : into (marked G) (active G) v = 0 := count_empty fun y hy => p ⟨y,hy.2⟩
    simp [exposed,complement,a,p,keep,z]
  have bound :
      sumV (fun v => keep (core G v) (Small35.weight G v)) + debt G +
      sumV (fun v => keep (exposed G v) ((Selection.a G v : Int) - degree (marked G) v)) +
      (count (Selection.inactive G) : Int) * 6 ≤
        (supportSize G : Int)*18 + (count (exposed G) : Int) * 16 + crossing G := by
    unfold supportSize
    rw [debt_eq,← c,← total_keep,← total_keep,← total_keep,← total_add,← total_add,
      ← total_add,← total_add,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_split G v
    have := degree_le k cap v
    unfold Small35.weight
    by_cases a : active G v
    · have off : ¬ exposed G v := fun e => e.1 a
      have ok : ¬ Selection.inactive G v := fun e => e.1 a
      simp only [keep,if_pos a,if_neg off,if_neg ok]
      split <;> omega
    by_cases off : exposed G v
    · have pos := (support_core G v).mpr off.2
      have := mark k stop v pos
      simp only [keep,if_neg a,if_pos off,if_pos pos]
      by_cases big : high G v
      · rw [if_neg (show ¬ Selection.inactive G v from fun e => e.2 big)]
        omega
      rw [if_pos (show Selection.inactive G v from ⟨a,big⟩)]
      unfold high at big
      omega
    have nil : ¬ core G v := fun e => off ⟨a,(support_core G v).mp e⟩
    have neg : ¬ Selection.inactive G v := fun e => nil (positive k cap done v e.2)
    simp [keep,a,off,nil,neg]
  have := exposed_mass G
  have := Across.inactive_count k cap
  have := crossing_identity k
  have := full_le_debt k cap
  omega

theorem wideLight37 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (sz : supportSize G + ia = 30)
    (cnt : count (exposed G) = ia + m) (lo : 22 ≤ exc (J G)) :
    sumV (fun v => keep (core G v) (Small35.weight G v)) ≤
      540 - (22 + 8*(ia:Int) + 5*(m:Int) - 2*(((ia:Int)+m)*((ia:Int)+m)/3)) +
        21*(m:Int) := by
  have := core_weight37 f stop done h sz cnt lo
  have bound := peelTuran (f.free.mono (marked_sub G)) (exposed G)
  rw [cnt,Nat.cast_add] at bound
  omega

theorem wideLight37_independent (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (sz : supportSize G + ia = 30)
    (cnt : count (exposed G) = ia + m) (lo : 22 ≤ exc (J G))
    (ind : ∀ i j, exposed G i → exposed G j → ¬ (marked G).adj i j) :
    sumV (fun v => keep (core G v) (Small35.weight G v)) ≤
      540 - (22 + 8*(ia:Int) + 5*(m:Int)) + 21*(m:Int) := by
  have z : mass (marked G) (exposed G) (exposed G) = 0 := by
    unfold mass
    rw [← total_zero]
    apply total_congr
    intro v
    by_cases a : exposed G v
    · have zero : into (marked G) (exposed G) v = 0 :=
        count_empty fun j e => ind v j a e.1 e.2
      simp [keep,a,zero]
    simp [keep,a]
  have := core_weight37 f stop done h sz cnt lo
  omega

end Erdos151.Order67.Master
