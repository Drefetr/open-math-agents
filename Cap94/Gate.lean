import Cap94.Endpoint
import Cap94.CutBound
import Cap94.CutData
import GeneralWalkRank

/-!
# Finite support and length checks at order 94

Rank first rules out long walks. The remaining tests compare the
two prices on the same four host quantities by cross multiplication.
All support sizes up to 94 are included.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand.At94

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {p a : ℤ}


open Order27

def depthTest (s : ℕ) : Bool :=
  let u := depth s
  decide (u.lo ≤ s ∧ u.width = 0 ∧ u.reserve = 0 ∧ u.internal = 0 ∧
    0 ≤ u.energy ∧
    u.boundAt s (if s = 32 then 7 else 9) < u.energy*(if s = 32 then 76 else 88))

def marginTest (s k : ℕ) : Bool :=
  if 24+k ≤ s ∧ (s = 32 → k ≤ 6) then
    let u := width s
    let v := offer s k
    let r := v.width*u.reserve-u.width*v.reserve
    let t := v.width*u.internal-u.width*v.internal
    let e := 2*r+v.width*u.energy-u.width*v.energy
    decide (u.lo ≤ s ∧ 0 ≤ u.width ∧ 0 ≤ v.width ∧ 0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ e ∧
      v.width*u.boundAt s k < u.width*v.target+e*(excessAt (s-k)+8*k))
  else true

set_option maxRecDepth 10000 in
theorem depth_checked : (List.range 63).all (fun i => depthTest (32+i)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem margins_checked :
    (List.range 71).all (fun i => (List.range 9).all (marginTest (24+i))) = true := by
  decide +kernel

theorem depth_mono {u : CutPrice} (ok : u.valid = true) (s : ℕ) (le : j ≤ k) :
    u.boundAt s k ≤ u.boundAt s j := by
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  unfold CutPrice.boundAt
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by omega) pos) _

variable {H : SimpleGraph (Fin 94)}

theorem support_le (H : SimpleGraph (Fin 94)) : supportSize H ≤ 94 := by
  change (activeSet H).card ≤ 94
  simpa using card_le_univ (activeSet H)

theorem short_walk (free : H.CliqueFree 4) (cap : graphCap H 15)
    (size : 24+k ≤ supportSize H)
    (en : excessAt (supportSize H-k)+8*k ≤ exc (J H))
    (rank : 8*(supportSize H : ℤ) + (16+8*k) ≤ 2*(insideTriangles H (activeSet H)).card) :
    k ≤ 8 ∧ (supportSize H = 32 → k ≤ 6) := by
  by_contra fail
  have lo : 32 ≤ supportSize H := by omega
  have hi := support_le H
  have check := List.all_eq_true.mp depth_checked
    (supportSize H-32) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at check
  unfold depthTest at check
  obtain ⟨low,w,r,t,pos,price⟩ := of_decide_eq_true check
  have bound := price_bound free cap (by omega) rank (depth_valid _) low
  rw [w,r,t,zero_mul,zero_mul,zero_mul,add_zero,add_zero,zero_add] at bound
  have step : (if supportSize H = 32 then 7 else 9) ≤ k := by split <;> omega
  have energy : (if supportSize H = 32 then 76 else 88) ≤ exc (J H) := by
    unfold excessAt at en
    split_ifs at en ⊢ <;> omega
  exact (not_lt.mpr (((mul_le_mul_of_nonneg_left energy pos).trans bound).trans
    (depth_mono (depth_valid _) _ step))) price

theorem incompatible {s : ℕ} {u : CutPrice} {v : Offer} {W M A E : ℤ}
    (upper : u.width*W + u.reserve*M + u.internal*A + u.energy*E ≤ u.boundAt s k)
    (lower : v.target ≤ v.width*W + v.reserve*M + v.internal*A + v.energy*E)
    (en : excessAt (s-k)+8*k ≤ E) (paid : 2*E ≤ M) (bare : 0 ≤ A)
    (p : 0 ≤ u.width) (q : 0 ≤ v.width)
    (r : 0 ≤ v.width*u.reserve-u.width*v.reserve)
    (t : 0 ≤ v.width*u.internal-u.width*v.internal)
    (e : 0 ≤ 2*(v.width*u.reserve-u.width*v.reserve)+v.width*u.energy-u.width*v.energy)
    (price : v.width*u.boundAt s k < u.width*v.target+
      (2*(v.width*u.reserve-u.width*v.reserve)+v.width*u.energy-u.width*v.energy)*
        (excessAt (s-k)+8*k)) : False := by
  linarith only [price,mul_le_mul_of_nonneg_left upper q,mul_le_mul_of_nonneg_left lower p,
    mul_le_mul_of_nonneg_left paid r,mul_le_mul_of_nonneg_left en e,mul_nonneg t bare]

theorem exclude (free : H.CliqueFree 4) (cap : graphCap H 15)
    (bad : ¬ Erdos151.General.Colourable H) : False := by
  obtain ⟨k,P,p,a,w,good,size,en,price⟩ := profiled_walk le_rfl free cap bad
  have rank := walk_triangle_rank free w (β := 16)
    (fun _ h => floor16_of_cap15 le_rfl free cap h)
  obtain ⟨short,tight⟩ := short_walk free cap size en rank
  have hi := support_le H
  have lo : 24 ≤ supportSize H := by omega
  have check := List.all_eq_true.mp margins_checked
    (supportSize H-24) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at check
  have ok := List.all_eq_true.mp check k (List.mem_range.mpr (by omega))
  rw [marginTest,if_pos ⟨size,tight⟩] at ok
  obtain ⟨low,x,y,r,t,e,strict⟩ := of_decide_eq_true ok
  have bill := price_bound free cap lo rank (width_valid _) low
  have pay := lower free cap short w good price
  have er := reserve_energy (P := univ) free cap
  rw [energy_root] at er
  exact incompatible (v := offer (supportSize H) k) bill pay en er (activeBare_nonneg H)
    x y r t e strict

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand.At94
