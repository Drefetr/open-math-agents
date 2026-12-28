import NestedEqual

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27
open scoped Classical

def ceiling (s d b q a p : ℕ) : ℤ :=
  let m := 172-d+p
  let j := (q:ℤ)-p
  40*(m:ℤ)-4*flo20 m - (6*(s:ℤ)+2+2*a-2*(j*j/4) +
    max 0 (2*((173:ℤ)-s-d+q+a)-26*p-bill21 d b))

def localLimit (s : ℕ) (x : CutRow) : ℤ :=
  if s = 0 ∨ 20+x.q+x.a < s then 4096 else
  let p := min (if x.q < 9 then 3 else 4) (20+x.q+x.a-s)
  ceiling s x.d x.b x.q x.a p

theorem bounded {s d b q a p : ℕ} {E : ℤ} (h : Bound 173 s d b q a p E) :
    E ≤ ceiling s d b q a p := by
  dsimp only [Bound] at h
  dsimp only [ceiling]
  change 6*(s:ℤ)+E+2+2*a-2*(((q:ℤ)-p)*(q-p)/4)+_ ≤
    40*((172-d+p:ℕ):ℤ)-4*flo20 (172-d+p) at h
  omega

theorem row_limit {G : SimpleGraph (Fin 173)} (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    {k : ℕ} (len : 20+k ≤ supportSize G) (root : base179 k ≤ exc (J G)) {x} (xa : x ∈ activeSet G) :
    base179 k ≤ localLimit (supportSize G) (cutRow G x) := by
  have sn : supportSize G ≤ 173 := by
    change (activeSet G).card ≤ 173
    simpa only [Fintype.card_fin] using card_le_univ (activeSet G)
  have low := (validRow179 h4 cap x).2.2.2.2 ((row_live179 G x).mpr (by rwa [root_live]))
  unfold localLimit
  split
  · unfold base179; omega
  let p := min (if (cutRow G x).q < 9 then 3 else 4)
    (20+(cutRow G x).q+(cutRow G x).a-supportSize G)
  have hp : p ≤ 4 ∧ (p = 4 → 9 ≤ (cutRow G x).q) := by
    unfold p
    split <;> omega
  have sz : p = 0 ∨ limit (p-1) < (cutRow G x).q := by
    rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 by omega) with e|e|e|e|e <;>
      rw [e] <;> norm_num [limit] <;> omega
  apply root.trans
  apply bounded
  exact small_bound h4 cap xa (by omega : p ≤ 5) sz (by omega)

#print axioms row_limit
end Erdos151.Cap21.Nested
