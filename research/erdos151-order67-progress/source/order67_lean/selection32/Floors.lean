import order67_lean.selection32.ReducedFloors
import order67_lean.selection32.ChargeBound
import order67_lean.selection32.Counts

/-! The 66-vertex pair comparison retains the entire local deficiency.
The 14 level-12 floors used here are separate from the stronger inputs
needed to spend the deficiency in the slack variant. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

/-- After restoring a vertex we may use the whole proved floor. -/
def Charges12 : Prop :=
  ∀ n, 52 ≤ n → n ≤ 65 → Floor 12 n (val reduced12 n)

theorem reducedCharges12 (h : Nine34) (g : Ten) : Charges12 :=
  fun n _ _ => validReduced12 h g n

theorem charges12 (h : Nine) (g : Ten) : Charges12 :=
  reducedCharges12 ⟨h.n29, h.n30, h.n31, h.n32, h.n33, h.n34⟩ g

/-- Subtract a little less at the tail when measuring local slack. This
keeps every original fee after restoration, even for small degrees. -/
def local12 : List Nat :=
  (((reduced12.set 62 318).set 63 331).set 64 345).set 65 358

theorem fee_checks :
    (List.range 14).all (fun d =>
      decide (564 + theta d + (if d = 13 then 6 else 0) ≤
          58 * (d : Int) + charge local12 66 d ∧
        val local12 (65-d) + 11 ≤ val reduced12 (66-d))) = true := by
  decide +kernel

theorem restoration_checks :
    (List.range 14).all (fun d =>
      decide (val local12 (65-d) ≤ val reduced12 (65-d) ∧
        val strong12 (66-d) + val local12 (65-d) ≤
          val reduced12 (66-d) + val strong12 (65-d))) = true := by
  decide +kernel

/-- Twice the closed-neighbourhood slack before the separate pure-degree-thirteen improvement. -/
noncomputable def localL (F : Host) (P : Set67) (x : V) : Int :=
  mass F P P - 2 * mass F (Weighted27.Ramsey.link F P x) P -
    2 * val local12 (65 - into F P x)

noncomputable def extra66 (F : Host) (P : Set67) :=
  total fun x => keep (P x) (localL F P x + if into F P x = 13 then 6 else 0)

variable {G F : Host} {P : Set67} {x : V} {z : V → Fin 3 → Nat} {c : Triple}

theorem localL_nonneg (fees : Charges12) (tf : TF F)
    (b : Bound F P 13) (size : count P = 66) (hx : P x) :
    0 ≤ localL F P x := by
  have deg := deg_upper tf b x
  have sz := split_size hx F
  have child := fees (65 - into F P x) (by omega) (by omega) F tf _
    (shrink b hx) (by omega)
  have lower := (of_decide_eq_true (List.all_eq_true.mp restoration_checks
    (into F P x) (List.mem_range.mpr (by omega)))).1
  have := far_identity tf hx
  unfold localL
  omega

theorem extra66_nonneg (fees : Charges12) (tf : TF F)
    (b : Bound F P 13) (size : count P = 66) : 0 ≤ extra66 F P := by
  apply total_nonneg
  intro x
  by_cases h : P x
  · have := localL_nonneg fees tf b size h
    simp only [keep,if_pos h]
    split <;> omega
  · simp [keep,h]

/-- Keep all of the local L terms through the summation. -/
theorem sharp_floor (tf : TF F) (b : Bound F P 13) (sz : count P = 66) :
    66*564 + bill F P theta + extra66 F P ≤ 116 * edges (cut F P) := by
  let a := fun x => keep (P x) (mass F (Weighted27.Ramsey.link F P x) P)
  let r := fun x => keep (P x) ((into F P x : Int) * into F P x)
  have hi : total (fun x => keep (P x) 564 + keep (P x) (theta (into F P x)) +
      keep (P x) (localL F P x + if into F P x = 13 then 6 else 0)) ≤
      total (fun x => keep (P x) (mass F P P) + 2*(r x-a x) -
        8*keep (P x) (into F P x : Int)) := by
    apply total_le
    intro x
    by_cases h : P x
    · have d := deg_upper tf b x
      have p := (of_decide_eq_true (List.all_eq_true.mp fee_checks
        (into F P x) (List.mem_range.mpr (by omega)))).1
      simp only [charge,Nat.reduceSub] at p
      simp only [a,r,keep,if_pos h,localL]
      omega
    · simp [a,r,keep,h]
  rw [total_add,total_add,total_keep,total_sub,total_add,total_keep,total_mul,total_sub,
    total_mul,sz,show total a = total r from squares F P,Int.sub_self,Int.mul_zero,
    Int.add_zero] at hi
  change 66 * 564 + bill F P theta + extra66 F P ≤ 66 * mass F P P - 8 * mass F P P at hi
  rw [mass_edges] at hi
  omega

def Paid (G : Host) (c : Triple) (z : V → Fin 3 → Nat) : Prop :=
  ∀ v, highs G v → ∀ i, z v i ≤ count fun y =>
    (outside G y ∧ (marked G).adj v y) ∧ c i v y = true

def remaining (x : V) : Set67 := fun y => y ≠ x

theorem remaining_size (x : V) : count (remaining x) = 66 := by
  have lo := count_disjoint_le (S := remaining x) (T := fun y => y = x)
    (U := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
  have hi := count_cover_le (S := remaining x) (T := fun y => y = x)
    (U := fun _ => True) (fun y _ => (Classical.em (y=x)).symm)
  rw [count_all,count_singleton] at lo hi
  omega

/-- Only the surviving exterior marks and all surviving bare edges are
needed for this lower estimate. -/
def Records (G : Host) (x : V) (F : Host) (a : Paint) : Prop :=
  (∀ u v, u ≠ x → v ≠ x → Bare G u v → F.adj u v) ∧
  (∀ u v, (inherited G (outside G)).adj u v → a u v = true → F.adj u v)

noncomputable def penaltyAt (G : Host) (z : V → Fin 3 → Nat) (i : Fin 3) :=
  highSum G fun v => theta (bareDegree G v + z v i)

theorem high_penalties (G : Host) (z : V → Fin 3 → Nat) :
    highPenalty G z = penaltyAt G z 0 + penaltyAt G z 1 + penaltyAt G z 2 := by
  unfold highPenalty penaltyAt highSum
  rw [← total_add,← total_add]
  apply total_congr
  intro v
  by_cases h : highs G v <;> simp [keep,h]

theorem penalty_survives (k : K4Free G) (cap : Cap G) (ax : active G x)
    (pay : Paid G c z) {i : Fin 3} (keepEdges : Records G x F (c i)) :
    penaltyAt G z i ≤ bill F (remaining x) theta + 14 * (highBare G x : Int) := by
  unfold penaltyAt highSum bill highBare
  rw [← indicator,← total_mul,← total_add]
  apply total_le
  intro v
  by_cases hv : highs G v
  · have out := high_out k cap hv
    have ne : remaining x v := fun e => out (e.symm ▸ ax)
    let B : Set67 := fun y => remaining x y ∧ Bare G v y
    let S : Set67 := fun y => (outside G y ∧ (marked G).adj v y) ∧ c i v y = true
    have cnt : count B + count S ≤ into F (remaining x) v :=
      count_disjoint_le (fun y h => ⟨h.1,keepEdges.1 v y ne h.1 h.2⟩)
        (fun y h => ⟨fun e => h.1.1 (e.symm ▸ ax),keepEdges.2 v y ⟨h.1.2,out,h.1.1⟩ h.2⟩)
        (fun _ b s => b.2.2 s.1.2.2)
    have zz : z v i ≤ count S := pay v hv i
    by_cases edge : Bare G x v
    · have b : bareDegree G v ≤ count B + count (fun y => y = x) :=
        count_cover_le (fun y h => (Classical.em (y=x)).symm.imp_left (fun t => ⟨t,h⟩))
      rw [count_singleton] at b
      simp only [keep,hv,ne,edge,and_self,if_true,Int.mul_one]
      exact theta_step (by omega)
    · have b : bareDegree G v ≤ count B := by
        apply count_mono
        intro y h
        refine ⟨?_,h⟩
        intro e
        subst y
        exact edge ⟨G.symm h.1,fun ⟨t,a,b⟩ => h.2 ⟨t,b,a⟩⟩
      simp only [keep,hv,ne,edge,and_false,if_true,if_false,Int.mul_zero,Int.add_zero]
      exact theta_mono (by omega)
  · simp only [keep,hv,false_and,if_false,Int.mul_zero,Int.add_zero]
    split
    · exact theta_nonneg _
    · exact Int.le_refl _

theorem comparison66 (fees : Charges12) (k : K4Free G) (cap : Cap G) (ax : active G x)
    (pay : Paid G c z) {i : Fin 3} (keepEdges : Records G x F (c i))
    (ok : ComparisonOK G (remaining x) F) :
    0 ≤ extra66 F (remaining x) ∧
    66*564 + penaltyAt G z i - 14 * (highBare G x : Int) + extra66 F (remaining x) ≤
      116 * edges (cut F (remaining x)) := by
  have b : Bound F (remaining x) 13 := fun A h ind => cap _ (ok.safe A h ind)
  have h := sharp_floor ok.triangleFree b (remaining_size x)
  have := penalty_survives k cap ax pay keepEdges
  exact ⟨extra66_nonneg fees ok.triangleFree b (remaining_size x),by omega⟩

end Erdos151.Order67.Selection32
