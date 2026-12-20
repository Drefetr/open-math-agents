import order67_lean.master.SpendBounds34
import order67_lean.master.DebitSum34
import order67_lean.master.Spend23_1334
import order67_lean.master.Spend23_1340
import order67_lean.master.Spend23_1346
import order67_lean.master.Spend23_1352
import order67_lean.master.Spend23_1356
import order67_lean.master.Spend23_1360
import order67_lean.master.Spend23_1362
import order67_lean.master.Spend23_1364
import order67_lean.master.Spend23_1366
import order67_lean.master.Spend23_1368
import order67_lean.master.Spend23_1370
import order67_lean.master.Spend23_1372
import order67_lean.master.Spend23_1374
import order67_lean.master.Spend23_1380

/-! The pure exterior forces debt at most 22. This also excludes
internal excess 24 without any assumption on its shortfall. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
variable {G : Host}

private theorem loss24 {e d : Int} (elo : 18 ≤ e) (ehi : e ≤ 24) (even : e % 2 = 0)
    (de : e ≤ d) (lo : 23 ≤ d) (hi : d ≤ 37) : loss32 e d ≤ 634 := by
  have test : (List.range 4).all (fun i =>
      let E := 18 + 2*(i : Int)
      (List.range 15).all fun j =>
        let D := 23 + (j : Int)
        decide (E ≤ D → loss32 E D ≤ 634)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have step := test ((e-18)/2).toNat (by omega) (d-23).toNat (by omega)
  rw [show 18+2*(((e-18)/2).toNat : Int) = e by omega,show 23 + ((d-23).toNat : Int) = d by omega] at step
  exact step de

private theorem floor24 (f : Facts G) (stop : NoSigning G) (p : Exterior G)
    (e : exc (J G) ≤ 24) (lo : 23 ≤ debt G) (dh : debt G ≤ 37)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    1334 ≤ Selection.width G := by
  have size := p.size
  have d := internal_le_debt f.free f.cap
  have loss := loss24 f.bottom e f.even d lo dh
  have bill := fee_bound f stop (by omega) (by omega) nine ten
  have bot := f.bottom
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have l : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (supportSize G : Int) + Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width supportSize
    rw [← sum_degree,← flat,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    by_cases a : active G v
    · rw [keep,if_pos a]
      have : 0 ≤ fee28 (Reduction.bareDegree G v) := by
        have u := WitnessCore.active_low f.free f.cap a
        have t : (List.range 6).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
      omega
    rw [keep,if_neg a]
    have := p.pure v a
    omega
  have marked_count := marked_cut_size f.free stop (by rw [p.noCross]; decide)
  have := p.noCross
  omega

private theorem root24 (a : Local) (l : Lower) (f : Facts G) (p : Exterior G)
    (hi : exc (J G) ≤ 24) : PurePrices.RootBound G false := by
  intro v hv
  have off : ¬ active G v := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv
  have sz := p.size
  have cost := pure_charge f (by omega) (by omega) a.paths l.nine l.ten (p.pure v off)
  simp only [minimum12,Nat.sub_zero,show 66 - degree G v - 1 = 65 - degree G v by omega] at cost
  unfold PurePrices.fee
  by_cases hit : Selection.r G v = 0
  · rw [if_pos hit] at cost ⊢
    omega
  rw [if_neg hit] at cost ⊢
  exact cost


private theorem descend {w l u : Int} (gap : w < l ∨ u < w)
    (hi : w ≤ u) (even : w % 2 = 0) (res : l % 2 = 0) : w ≤ l - 2 := by omega

set_option maxHeartbeats 2000000 in
theorem pureDebt (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (e : exc (J G) ≤ 24) (db : debt G ≤ 37) (c : crossing G = 0) : debt G ≤ 22 := by
  apply Int.le_of_not_gt
  intro over
  have highDebt : 23 ≤ debt G := by omega
  have pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v := by
    have z := (exterior_mass f.free stop (show crossing G ≤ 7 by omega)).2.mpr c
    intro v off
    have no : ¬ support (marked G) v := by
      intro m
      have sm : count (fun y => y = v) ≤ count (exposed G) :=
        count_mono fun _ t => t.symm ▸ (show exposed G v from ⟨off,m⟩)
      rw [count_singleton] at sm
      omega
    have := mt WitnessCore.support_iff_degree_pos.mpr no
    have := degree_split G v
    omega
  obtain ⟨size,_,marks⟩ := pure_partition f.free f.cap done pure
  have p : Exterior G := ⟨by omega,pure,c,marks⟩
  have lb := floor24 f stop p e highDebt db l.nine l.ten
  have sum : Exterior41.total (fun _ => 13) = 871 := by decide +kernel
  have upper : twice G ≤ 871 := by
    rw [← sum_degree,← sum]
    exact Exterior41.total_le fun v => Int.ofNat_le.mpr (degree_le f.free f.cap v)
  have paid := root24 a l f p (by omega)
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩

  have cut {i j : Int} (cert : Accepts23 i j) :
      Selection.width G < i ∨ j < Selection.width G := by
    apply Classical.byContradiction
    intro no
    exact exclude23 f stop done h p src.pure highDebt paid (by omega) (by omega) cert
  have := ambient_width G
  have := marked_cut_size f.free stop (by omega)
  have := twice_edges G
  have := f.bottom
  have := f.even
  have ev : Selection.width G % 2 = 0 := by omega
  have u0 : Selection.width G ≤ 1460 := by omega
  have u1 := descend (cut check23_1380) u0 ev (by decide)
  have u2 := descend (cut check23_1374) u1 ev (by decide)
  have u3 := descend (cut check23_1372) u2 ev (by decide)
  have u4 := descend (cut check23_1370) u3 ev (by decide)
  have u5 := descend (cut check23_1368) u4 ev (by decide)
  have u6 := descend (cut check23_1366) u5 ev (by decide)
  have u7 := descend (cut check23_1364) u6 ev (by decide)
  have u8 := descend (cut check23_1362) u7 ev (by decide)
  have u9 := descend (cut check23_1360) u8 ev (by decide)
  have u10 := descend (cut check23_1356) u9 ev (by decide)
  have u11 := descend (cut check23_1352) u10 ev (by decide)
  have u12 := descend (cut check23_1346) u11 ev (by decide)
  have u13 := descend (cut check23_1340) u12 ev (by decide)
  have u14 := descend (cut check23_1334) u13 ev (by decide)
  omega

end Erdos151.Order67.Master.Spend34
