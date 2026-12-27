import SevenProfiles
import TerminalBound178

/-! A linear certificate for one cell. The lower bound uses only the
    original feasibility tests. Keep the paid and crossing surpluses
    explicit so the conclusion can be compared to the seven-neighbour cut. -/
namespace Erdos151.Cap21.Limit.Seven
open Role At178 Erdos151.PriceCheck
open Erdos151.Cap19 (Slice)
open Erdos151.GeneralLower.PaidDeletion.DirectBand

def thresholds : List Slice := [
  ⟨-19,6020,0,0,0⟩, ⟨-18,3037,0,0,0⟩, ⟨-17,3724,0,0,0⟩, ⟨-16,4166,0,0,0⟩,
  ⟨-15,3645,0,0,0⟩, ⟨-14,2134,0,0,0⟩, ⟨-13,4483,0,0,0⟩, ⟨-12,1179,0,0,0⟩,
  ⟨-11,4653,0,0,0⟩, ⟨-10,1180,0,0,0⟩, ⟨-9,4487,0,0,0⟩, ⟨-8,478,0,0,0⟩,
  ⟨-7,4621,0,0,0⟩, ⟨-5,5103,0,0,0⟩, ⟨-3,4144,241,628,0⟩, ⟨-1,0,3159,760,0⟩,
  ⟨1,0,3962,0,0⟩, ⟨2,0,0,0,3484⟩, ⟨3,0,0,0,3108⟩, ⟨4,0,0,0,2808⟩,
  ⟨5,0,0,0,2564⟩, ⟨6,0,0,0,2334⟩, ⟨7,0,0,0,2107⟩, ⟨8,0,0,0,1130⟩,
  ⟨10,0,0,4020,0⟩]

/-- Reuse the column layout for the host part of the linear combination.
    The survivor correction below depends on the original attached row. -/
def weights : Bid :=
  ⟨⟨40509,3633,-4000,100,15400,855,660,343,0,0,34548,thresholds⟩,10387⟩

def correction (x : CutRow) : ℤ :=
  min (-434000) (-354800 - 3600*(x.width - x.excess - 1))

def value (y : Sample) := y.value 178 weights

theorem ws_mul (L : Profile) (k : ℤ) (f : Sample → ℤ) :
    ws L (fun y => k*f y) = k*ws L f := by
  simp [ws,List.sum_map_mul_left,mul_left_comm]

theorem ws_mono {L : Profile} {f g : Sample → ℤ} (h : ∀ a ∈ L, f a.2 ≤ g a.2) :
    ws L f ≤ ws L g := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (Int.natCast_nonneg _))
      (ih fun b hb => h b (by simp [hb]))

private theorem threshold_sum {D : ℤ} {L : Profile}
    (tab : (signed (-19) 13).all fun r => decide (cut L D r))
    (js : List Slice) (mem : ∀ j ∈ js, j.r ∈ signed (-19) 13) :
    D*(js.map fun j => j.value (-20) 296 296 49).sum ≤
      ws L (fun y => (js.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum) := by
  have zero : ws L (fun _ => 0) = 0 := by simp [ws]
  induction js with
  | nil => simp only [List.map_nil,List.sum_nil,mul_zero,zero,le_refl]
  | cons j js ih =>
    obtain ⟨a,b,c,d⟩ := of_decide_eq_true
      (List.all_eq_true.mp tab j.r (mem j (by simp)))
    simp only [List.map_cons,List.sum_cons,ws_plus,mul_add]
    apply add_le_add _ (ih fun k hk => mem k (List.mem_cons_of_mem _ hk))
    by_cases h : -20 < j.r
    · simp only [Erdos151.Cap19.Slice.value,if_pos h,ws_plus,ws_mul]
      have p := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg j.c)
      have q := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg j.t)
      have u := mul_le_mul_of_nonneg_left c (Int.natCast_nonneg j.cs)
      have w := mul_le_mul_of_nonneg_left d (Int.natCast_nonneg j.ts)
      linarith only [p,q,u,w]
    · simp only [Erdos151.Cap19.Slice.value,if_neg h,zero,mul_zero,le_refl]

/-- The scaled comparison retains 1800 times the paid surplus and
    7200 times the bare crossing. -/
theorem lower {D : ℤ} {L : Profile} (h : feasible 178 D L) :
    24965709*D + 1800*(ws L Sample.paid + 4*ws L Sample.crossing) ≤ ws L value := by
  obtain ⟨_,_,_,_,_,_,_,_,u,v,w,z,p,x,f,g,t,_,_,r,tab⟩ := h
  have hs := threshold_sum tab thresholds (by
    have ht : thresholds.all (fun j => decide (j.r ∈ signed (-19) 13)) := by decide +kernel
    exact fun j hj => of_decide_eq_true (List.all_eq_true.mp ht j hj))
  have num : (thresholds.map fun j => j.value (-20) 296 296 49).sum =
      24965709 - 855*888 - 34548*19 := by decide +kernel
  rw [num] at hs
  change _ ≤ ws L (fun y => value y)
  simp only [value,Sample.value,weights,ws_plus,ws_mul,u,v,w,Nat.cast_ofNat,Nat.cast_zero]
  linarith only [z,p,x,f,g,t,r,hs]

#print axioms lower
end Erdos151.Cap21.Limit.Seven
