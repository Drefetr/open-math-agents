import order67_lean.master.FlexBill
import order67_lean.master.Gain11
import order67_lean.master.OneMark
import order67_lean.master.LinkLower

/-! An induced graph with excess twenty can have one more mark than its
minimal witness. Charge its new triangles against the slack at its two
ends. The common neighbours are independent in both endpoint links. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices PathRank LowerDensity OneMark
open scoped Classical
open private witness_gap from order67_lean.master.LinkLower
set_option maxHeartbeats 1400000
variable {G Q : Host} {x y : V} {S : Set67}

private theorem degreePrice (a : Local) (f : Facts G) (w : Witness G Q) (v : V) :
    strictCost (degree Q v) ≤ slack Q v := by
  have sub := w.1.trans (marked_sub G)
  have free := f.free.mono sub
  have top i := Nat.le_trans (degree_mono sub i) (degree_le f.free f.cap i)
  have h := localSlack f.free f.cap w (a.density.tests free w.2) v
  by_cases sm : degree Q v ≤ 10
  · unfold strictCost
    split_ifs <;> omega
  have s : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have b : LowerDensity.score Q v ≤ 484 * (degree Q v : Int) := spoke_bound free w.2 top s
  simp only [slack,weight,keep,if_pos s]
  have := top v
  unfold strictCost
  split_ifs <;> omega

private theorem endpointPrice (a : Local) (f : Facts G) (w : Witness G Q)
    (p : Spend34.Exterior G) (hi : exc (J G) ≤ 20)
    (pos : 1 ≤ count S) (ss : ∀ z, S z → Q.adj x z)
    (ind : ∀ i j, S i → S j → ¬ Q.adj i j) :
    let d := strictCost (degree (marked G) x) - slack Q x
    d ≤ 1196 ∧ (degree Q x ≤ 10 → d ≤ 131) ∧
      (degree Q x = 11 → d ≤ 2692 - 272 * count S) ∧
      (12 ≤ degree Q x → 1400 ≤ slack Q x) ∧ count S < degree Q x := by
  have b := degreePrice a f w x
  have g := witness_gap f p hi w x
  have le := degree_mono w.1 x
  have large := gain11 (f.free.mono (w.1.trans (marked_sub G))) w.2 (v := x)
  have cut (h : degree Q x = 11) := large h S ss ind
  have u := independent_short w.2 pos ss ind
  dsimp only
  unfold strictCost at b ⊢
  split_ifs at b ⊢ <;> omega

private theorem pairPrice (a : Local) (f : Facts G) (w : Witness G Q)
    (p : Spend34.Exterior G) (hi : exc (J G) ≤ 20)
    (ad : Addition Q (marked G) x y S) (bound : Exterior41.total (slack Q) ≤ 2352) :
    Exterior41.total (fun v => strictCost (degree (marked G) v)) + 312 * (count S - 1 : Int) ≤
      Exterior41.total (slack Q) + 4048 := by
  have free := f.free.mono (w.1.trans (marked_sub G))
  have nn v := (localSlack f.free f.cap w (a.density.tests free w.2) v).1
  have ne := ad.pair
  let d := fun i => strictCost (degree (marked G) i) - slack Q i
  have pair : slack Q x + slack Q y ≤ Exterior41.total (slack Q) := by
    have h : Exterior41.total (fun i => keep (i=x) (slack Q x) + keep (i=y) (slack Q y)) ≤
        Exterior41.total (slack Q) := by
      apply Exterior41.total_le
      intro i
      by_cases hx : i = x
      · subst i; simp [ne,keep]
      by_cases hy : i = y
      · subst i; simp [hx,keep]
      simpa [hx,hy,keep] using nn i
    simpa [total_add,total_keep,count_singleton] using h
  have bill : Exterior41.total d ≤ d x + d y := by
    have h : Exterior41.total d ≤ Exterior41.total (fun i => keep (i=x) (d x) + keep (i=y) (d y)) := by
      apply Exterior41.total_le
      intro i
      by_cases hx : i = x
      · subst i; simp [ne,keep]
      by_cases hy : i = y
      · subst i; simp [hx,keep]
      simp only [keep,if_neg hx,if_neg hy,d,ad.off i hx hy]
      have := degreePrice a f w i
      omega
    simpa [total_add,total_keep,count_singleton] using h
  have b := endpointPrice a f w p hi ad.pos ad.subX ad.ind
  have c := endpointPrice a f w p hi ad.pos ad.subY ad.ind
  dsimp only [d] at bill b c
  rw [total_sub] at bill
  generalize Exterior41.total (fun v => strictCost (degree (marked G) v)) = cost at bill ⊢
  omega

private theorem rho_price (a : Local) (f : Facts G) (p : Spend34.Exterior G)
    (hi : exc (J G) ≤ 20) :
    let r := triangles (marked G) - edges (marked G)
    0 ≤ r ∧ r ≤ (if exc (J G) = 18 then 7 else 18) ∧
    Exterior41.total (fun v => strictCost (degree (marked G) v)) + 312*r ≤
      (if exc (J G) = 18 then 2352 else 6400) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have n := f.span (by omega) Q w
  rw [p.size] at n
  have lo := f.individual Q w
  have pos := (rank_iff Q).mp (triangle_rank w.2)
  have tests := a.density.tests (f.free.mono (w.1.trans (marked_sub G))) w.2
  have sum := nonnegTotal (fun v => (localSlack f.free f.cap w tests v).1)
  have bound := slackIdentity Q
  rw [n] at bound
  have gap : exc (J G) = exc Q + 2 * (edges (marked G) - edges Q) := by
    unfold exc
    rw [orderJ f.free,p.exactMarks,p.size,n,twice_edges,twice_edges]
    omega
  have sub := twice_mono w.1
  rw [twice_edges,twice_edges] at sub
  dsimp only
  by_cases eq : edges (marked G) = edges Q
  · have same : marked G = Q := by
      symm
      refine Graph.ext w.1 ?_
      intro x y xy
      by_contra no
      have a' : twice Q < twice (marked G) :=
        Int.ofNat_lt.mpr (pairs_lt (P := Q.adj) (R := (marked G).adj) (fun _ _ h => w.1 h) xy no)
      rw [twice_edges,twice_edges] at a'
      omega
    have cost : Exterior41.total (fun v => strictCost (degree Q v)) ≤
        Exterior41.total (slack Q) := Exterior41.total_le (degreePrice a f w)
    rw [same]
    split_ifs <;> omega
  have edge : edges (marked G) = edges Q + 1 := by omega
  obtain ⟨x,y,S,ad⟩ := change_triangles f.free w.1 edge
  have cost := pairPrice a f w p hi ad (by omega)
  have diff := ad.trianglesDiff
  have one := ad.pos
  have many := independent_short w.2 one ad.subX ad.ind
  have top := degree_le f.free f.cap x
  have := degree_mono (w.1.trans (marked_sub G)) x
  split_ifs <;> omega

theorem rho34 (a : Local) (f : Facts G) (p : Spend34.Exterior G) (hi : exc (J G) ≤ 20) :
    0 ≤ triangles (marked G) - edges (marked G) ∧
    triangles (marked G) - edges (marked G) ≤ (if exc (J G) = 18 then 7 else 18) :=
  ⟨(rho_price a f p hi).1,(rho_price a f p hi).2.1⟩

theorem strict_total (a : Local) (f : Facts G) (p : Spend34.Exterior G)
    (hi : exc (J G) ≤ 20) :
    Exterior41.total (fun y => strictCost (degree (marked G) y)) +
      312*(triangles (marked G)-edges (marked G)) ≤
        (if exc (J G) = 18 then 2352 else 6400) :=
  (rho_price a f p hi).2.2

end Erdos151.Order67.Master
