import PairedModel

/-! Pair the two terminal degrees at the same surviving vertex. The
    inactive sum uses a separate, one-sided bound on each of the two sides. -/
namespace Erdos151.PriceCheck.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

/-- The child comparison is the only input specific to the preceding cap. -/
def ChildFloor (M : Model) : Prop :=
  ∀ t, 0 ≤ M.child t ∧ ComparisonEdgeFloor (N := M.n) (M.C-1) t (M.child t).toNat

def comparison (M : Model) (k d : ℕ) : ℤ :=
  let n := M.n-1-k
  (n:ℤ)*d - 2*((d:ℤ)*d + M.child (n-d-1))

theorem sideDegrees {M : Model} (floor : ChildFloor M) {F : Finset (Fin M.n)} {k : ℕ} {H : SimpleGraph (Fin M.n)}
    (sz : F.card = M.n-1-k) (tf : H.CliqueFree 3)
    (sub : ∀ ⦃x y⦄, H.Adj x y → x ∈ F ∧ y ∈ F)
    (cap : ∀ A : Finset (Fin M.n), A ⊆ F → H.IsIndepSet A → A.card ≤ M.C) :
    (∀ y, graphDegree H y ≤ M.C) ∧
    (0 ≤ ∑ y ∈ F, comparison M k (graphDegree H y)) ∧
    (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
  let m := M.n-1-k
  let fee (x : Fin M.n) := (graphDegree H x : ℤ)*graphDegree H x + M.child (m-graphDegree H x-1)
  have closed (d : ℕ) (_ : d ≤ M.C) (_ : d < m) :
      ComparisonEdgeFloor (N := M.n) (M.C-1) (m-d-1) (M.child (m-d-1)).toNat := (floor _).2
  have degree : (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
    rw [← supported_mass sub]
    exact sum_congr rfl fun y _ => (supported_degree sub y).symm
  refine ⟨?_,?_,degree⟩
  · intro y
    by_cases hy : y ∈ F
    · exact (comparison_closed_charge (b := fun d => (M.child (m-d-1)).toNat)
        sz tf sub cap hy closed).1
    have off : ∀ v, ¬ H.Adj y v := fun _ e => hy (sub e).1
    simp [graphDegree,off]
  · have bound : (∑ x ∈ F, fee x) ≤ (m : ℤ)*graphEdgeCount H := by
      simpa only [zero_mul, mul_zero, zero_add, add_zero] using
        comparison_supporting_line_with_bonus (slope := 0) (intercept := 0)
          (b := fun d => (M.child (m-d-1)).toNat) sz tf sub cap closed fee
          (fun x _ _ _ => by simp only [fee,zero_mul, zero_add,Int.toNat_of_nonneg (floor _).1,le_refl])
    change 0 ≤ ∑ y ∈ F, ((m:ℤ)*graphDegree H y - 2*fee y)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, degree]
    linarith only [bound]

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds}

set_option maxHeartbeats 1800000 in
theorem terminalBy (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (idleBound : ∀ i, i ≤ M.C → M.line d.b k false i ≤ l.d0)
    (charge : Fin M.n → ℤ)
    (pair : let v := fun i => graphDegree (side (untrimmed good) i)
            ∀ y ∈ T.erase z ∩ activeSet G, (cutRow G y).live = true →
              v false y ≤ M.C → v true y ≤ M.C →
              (v false y:ℤ) + v true y ≤ (cutRow G y).width →
              M.line d.b k true (v false y) + M.line d.b k true (v true y) ≤
                2*l.d1 + d.cost (cutRow G y) + charge y) :
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      (∑ y ∈ T.erase z ∩ activeSet G, charge y) := by
  let F := T.erase z
  let I := univ \ activeSet G
  let S := F ∩ activeSet G
  let v := fun i => graphDegree (side (untrimmed good) i)
  have sz : F.card = M.n-1-k := by
    have := (accounting L.walk).1
    unfold F
    omega
  have data (i : Bool) := sideDegrees (k:=k) floor sz (side_triangleFree (untrimmed good) i)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed good) i cap)
  have degree (i : Bool) (y) : v i y ≤ M.C := (data i).1 y
  have inside : I ⊆ F := s.inactiveRemain
  have split : I ∪ S = F := by
    ext y
    by_cases hy : y ∈ activeSet G
    · simp [I,S,hy]
    · have keep := inside (mem_sdiff.mpr ⟨mem_univ y,hy⟩)
      simp [I,S,hy,keep]
  have apart : Disjoint I S := disjoint_left.mpr fun _ i u => (mem_sdiff.mp i).2 (mem_inter.mp u).2
  have combine (f : Fin M.n → ℤ) : ∑ y ∈ F, f y = (∑ y ∈ I, f y) + ∑ y ∈ S, f y := by
    rw [← sum_union apart, split]
  have mass : (∑ y ∈ F, (v false y : ℤ)) + (∑ y ∈ F, (v true y : ℤ)) =
      graphWidth G - p - 2*a := by
    unfold v
    rw [(data false).2.2,(data true).2.2,raw_terminal_width L.walk good]
    omega
  have load : (∑ y ∈ I, (v false y : ℤ)) + (∑ y ∈ I, (v true y : ℤ)) =
      loadOn G univ (univ \ activeSet G)-U := by
    unfold v I
    rw [← L.bill,walk_inactive_load L.walk good]
    omega
  have positive (i : Bool) : 0 ≤ (d.b.z:ℤ) * ∑ y ∈ F, comparison M k (v i y) :=
    mul_nonneg (Int.natCast_nonneg _) (data i).2.1
  have idle (i : Bool) := sum_le_sum (s := I) fun y _ => idleBound (v i y) (degree i y)
  have tagged := sum_le_sum (s := S) fun y hy => by
    have ready := Trial.ready s good
    obtain ⟨keep,onSet⟩ := mem_inter.mp hy
    obtain ⟨ne,mem⟩ := mem_erase.mp keep
    have on : (cutRow G y).live = true := by
      exact decide_eq_true (mem_activeSet.mp onSet)
    have w := (ready.survivorBounds y (fun h => (mem_sdiff.mp h).2 mem) ne).2
    exact pair y hy on (degree false y) (degree true y) w
  have ni : I.card = M.n - supportSize G := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    rfl
  have ns : S.card = supportSize G - (k+1) := by
    have h := (Trial.ready s good).tagged_card
    rw [Trial.tagged_record] at h
    exact h
  have i0 := idle false
  have i1 := idle true
  simp only [Model.line,if_true,Bool.false_eq_true,if_false,sub_zero,sum_add_distrib,
    sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ni,ns] at i0 i1 tagged
  have pos0 := positive false
  have pos1 := positive true
  rw [combine,combine] at mass
  rw [combine] at pos0 pos1
  rw [← mass,← load]
  simp only [comparison,sum_add_distrib,sum_sub_distrib,← mul_sum] at pos0 pos1
  linarith only [pos0,pos1,i0,i1,tagged]

theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits M d (supportSize G) k m l) :
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      (d.penalty:ℤ)*(Trial.record G T z D
        (fun i => graphDegree (side (untrimmed good) i))).seven.bare := by
  let v := fun i => graphDegree (side (untrimmed good) i)
  have step := terminalBy (d:=d) (l:=l) floor s L cap good fit.idle
    (fun y => (d.penalty:ℤ)*Trial.bareGap (cutRow G y) ((v false y:ℤ)+v true y))
    (fun y _ on hi hj w => fit.pair _ on _ _ hi hj w)
  rw [← mul_sum] at step
  simp only [Trial.seven,Trial.sevenTotals,Trial.tagged_record]
  exact step

#print axioms terminalBy
#print axioms sideDegrees
#print axioms terminal
end
end Erdos151.PriceCheck.Paired
