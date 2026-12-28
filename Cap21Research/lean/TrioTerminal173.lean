import TrioFit173
import PairedBridge
namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck.Paired (sideDegrees comparison)
open Erdos151.Cap21.Paired (problem child)
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

open Erdos151.Cap21.Triple (Run Record)

variable {G : SimpleGraph (Fin 173)} {T : Finset (Fin 173)} {z : Fin 173}
  {D : Fin 173 → Finset (Fin 173)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds}

set_option maxHeartbeats 1800000 in
theorem terminalBy (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (idleBound : ∀ i, i ≤ 21 → line d.dir.b d.fine k false i ≤ l.d0)
    (charge : Fin 173 → ℤ)
    (pair : let v := fun i => graphDegree (side (untrimmed good) i)
            ∀ y ∈ T.erase z ∩ activeSet G, (cutRow G y).live = true →
              v false y ≤ 21 → v true y ≤ 21 →
              line d.dir.b d.fine k true (v false y) + line d.dir.b d.fine k true (v true y) ≤
                2*l.d1 + charge y) :
    -(d.dir.b.paid:ℤ)*(graphWidth G-p-2*a) - d.dir.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((173-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, charge y) := by
  let F := T.erase z
  let I := univ \ activeSet G
  let S := F ∩ activeSet G
  let v := fun i => graphDegree (side (untrimmed good) i)
  have sz : F.card = 173-1-k := by
    have := (accounting L.walk).1
    unfold F
    omega
  have data (i : Bool) := sideDegrees (M:=problem 173) (k:=k) (child 173) sz (side_triangleFree (untrimmed good) i)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed good) i cap)
  have degree (i : Bool) (y) : v i y ≤ 21 := (data i).1 y
  have inside : I ⊆ F := s.inactiveRemain
  have split : I ∪ S = F := by
    ext y
    by_cases hy : y ∈ activeSet G
    · simp [I,S,hy]
    · have keep := inside (mem_sdiff.mpr ⟨mem_univ y,hy⟩)
      simp [I,S,hy,keep]
  have apart : Disjoint I S := disjoint_left.mpr fun _ i u => (mem_sdiff.mp i).2 (mem_inter.mp u).2
  have combine (f : Fin 173 → ℤ) : ∑ y ∈ F, f y = (∑ y ∈ I, f y) + ∑ y ∈ S, f y := by
    rw [← sum_union apart, split]
  have mass : (∑ y ∈ F, (v false y : ℤ)) + (∑ y ∈ F, (v true y : ℤ)) =
      graphWidth G - p - 2*a := by
    unfold v
    have szD (i : Bool) : (∑ y ∈ F, (graphDegree (side (untrimmed good) i) y : ℤ)) = 2*graphEdgeCount (side (untrimmed good) i) := (data i).2.2
    rw [szD,szD,raw_terminal_width L.walk good]
    omega
  have load : (∑ y ∈ I, (v false y : ℤ)) + (∑ y ∈ I, (v true y : ℤ)) =
      loadOn G univ (univ \ activeSet G)-U := by
    unfold v I
    rw [← L.bill,walk_inactive_load L.walk good]
    omega
  have positive (i : Bool) : 0 ≤ (d.dir.b.z:ℤ) * ∑ y ∈ F, rate d.fine k (v i y) := by
    apply mul_nonneg (Int.natCast_nonneg _)
    rcases rate_ok d.fine k with h|h
    · exact h sz (side_triangleFree (untrimmed good) i)
        (fun {_ _} e => e.2) (side_cap_of (untrimmed good) i cap)
    have eq : rate d.fine k = PriceCheck.Paired.comparison (problem 173) k := by
      rw [h]
      funext j
      simp only [PriceCheck.Paired.comparison,problem,PriceCheck.Paired.model,Z, show 179-1-(k+6) = 173-1-k by omega]
    rw [eq]
    exact (data i).2.1
  have idle (i : Bool) := sum_le_sum (s := I) fun y _ => idleBound (v i y) (degree i y)
  have tagged := sum_le_sum (s := S) fun y hy => by
    have on : (cutRow G y).live = true := by
      exact decide_eq_true (mem_activeSet.mp (mem_inter.mp hy).2)
    exact pair y hy on (degree false y) (degree true y)
  have ni : I.card = 173 - supportSize G := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    rfl
  have ns : S.card = supportSize G - (k+1) := by
    have card := card_union_of_disjoint apart
    rw [split] at card
    have full := (accounting L.walk).1
    unfold F at sz card
    have le := card_le_univ (activeSet G)
    rw [Fintype.card_fin] at le
    change supportSize G ≤ 173 at le
    omega
  have i0 := idle false
  have i1 := idle true
  simp only [line,if_true,Bool.false_eq_true,if_false,sub_zero,sum_add_distrib,
    sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ni,ns] at i0 i1 tagged
  have pos0 := positive false
  have pos1 := positive true
  rw [combine,combine] at mass
  rw [combine] at pos0 pos1
  rw [← mass,← load]
  linarith only [pos0,pos1,i0,i1,tagged]

#print axioms terminalBy
end
end Erdos151.Cap21.Nested.Trio
