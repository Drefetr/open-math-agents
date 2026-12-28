import TrioLower173
import TrioTerminal173
import PairedBridge
import Intrinsic20
import Lift

/-! Graph exclusion from paired certificates. All sums use the same
    deletion sequence and the same two terminal graphs. -/
namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap19 (Bounds)
open Erdos151.Cap21.Paired (child problem)
open Erdos151.Adaptive
open Erdos151.Cap21.Triple (Run Record levelAt splitCredit)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Reach (large remnant links supply drop cost gap width off Direction budget twenty)
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

variable {n : ℕ}
open Erdos151.Cap18 in
theorem comparison173 (f : ℕ) : ComparisonEdgeFloor (N := n) 21 173 f := by
  apply strict_floor (child := flo20) (by decide) floor20
  have check : ((List.range 22).all fun d =>
      decide (173*(d:ℤ)+1 ≤ 2*((d:ℤ)*d + flo20 (173-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable173 {G : SimpleGraph (Fin 173)} (cap : graphCap G 21)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison173 (n := 173) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega


variable {G : SimpleGraph (Fin 173)} {T : Finset (Fin 173)} {z : Fin 173}
  {D : Fin 173 → Finset (Fin 173)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds}

set_option maxHeartbeats 3000000 in
theorem terminal (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits d (supportSize G) k m l) :
    -(d.dir.b.paid:ℤ)*(graphWidth G-p-2*a) - d.dir.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((173-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, Reach.cost d.dir (cutRow G y) (into (bare G) (T.erase z) y)) +
      (d.dir.penalty:ℤ)*(∑ y ∈ T.erase z ∩ activeSet G, sevenGap G (T.erase z) y) := by
  let v := fun i => graphDegree (side (untrimmed good) i)
  have idle := fit.idle
  have pairs := fit.pair
  let extra := fun y => Reach.cost d.dir (cutRow G y) (into (bare G) (T.erase z) y) +
    (d.dir.penalty:ℤ)*sevenGap G (T.erase z) y
  have pay (y) (hy : y ∈ T.erase z ∩ activeSet G) (on : (cutRow G y).live = true)
      (hi : v false y ≤ 21) (hj : v true y ≤ 21) :
      line d.dir.b d.fine k true (v false y) +
        line d.dir.b d.fine k true (v true y) ≤ 2*l.d1 + extra y := by
    let B := into (bare G) (T.erase z) y
    let t := (v false y:ℤ)+v true y
    have eq : t = into (markedGraph G) (T.erase z) y + 2*B := by
      have pair := sides_active_load (singleton_subset_iff.mpr (mem_inter.mp hy).1) (untrimmed good)
      simp only [loadOn,sum_singleton,weighted] at pair
      dsimp only [t,v,B]
      omega
    have bound : t ≤ width (cutRow G y) B := by
      have hi := into_mono (markedGraph G) (subset_univ (T.erase z)) y
      have hm := row_m179 G y
      unfold width CutRow.width CutRow.d
      omega
    have matchGap : gap (cutRow G y) B t = sevenGap G (T.erase z) y := by
      have split : into (markedGraph G) (T.erase z ∩ activeSet G) y +
          into (markedGraph G) (activeSet G)ᶜ y = into (markedGraph G) (T.erase z) y := by
        rw [show T.erase z ∩ activeSet G = T.erase z \ (activeSet G)ᶜ by ext; simp]
        exact sum_sdiff s.inactiveRemain
      have hr : ((cutRow G y).r : ℤ) = into (markedGraph G) (activeSet G)ᶜ y := by
        rw [row_r,into_card]; rfl
      unfold gap sevenGap
      omega
    have h := pairs _ on B _ _ hi hj bound
    dsimp only [t] at matchGap
    rw [matchGap] at h
    unfold extra
    rw [← add_assoc]
    exact h
  have step := terminalBy (d:=d) (l:=l) s L cap good idle extra pay
  simp only [extra,sum_add_distrib] at step
  rw [add_assoc,Finset.mul_sum]
  exact step

theorem funding (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U) (h4 : G.CliqueFree 4)
    (fund : d.dir.penalty ≤ 2*d.dir.b.paid) :
    (d.dir.penalty:ℤ)*(∑ y ∈ T.erase z ∩ activeSet G, sevenGap G (T.erase z) y) +
      (∑ x ∈ univ \ T.erase z, d.dir.toDirection.fee (cutRow G x)) ≤
      (d.dir.b.paid:ℤ)*(2*a) := by
  have nn : 0 ≤ ∑ y ∈ T.erase z ∩ activeSet G, sevenGap G (T.erase z) y :=
    sum_nonneg fun _ _ => le_max_left _ _
  have price := mul_le_mul_of_nonneg_right
    (show (d.dir.penalty:ℤ) ≤ 2*d.dir.b.paid by exact_mod_cast fund) nn
  have paid := mul_le_mul_of_nonneg_left (s.sevenBound h4)
    (show 0 ≤ 2*(d.dir.b.paid:ℤ) by positivity)
  rw [splitCredit s L]
  simp only [Paired.Direction.fee,← mul_sum]
  linarith only [price,paid]

set_option maxHeartbeats 1200000 in
theorem upper (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U) (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits d (supportSize G) k m l)
    (allowed : ∀ y ∈ activeSet G, d.window.allows (cutRow G y))
    (pre : ∀ x ∈ univ \ T, m ≤ levelAt 21 G D x) (last : levelAt 21 G D z = m) :
    (∑ y, value G T z D d m y) +
      (-(d.dir.b.paid:ℤ)*(graphWidth G-p-2*a) -
        d.dir.b.inactive*(loadOn G univ (univ \ activeSet G)-U)) ≤
    total l (supportSize G) k + (d.dir.b.paid:ℤ)*(2*a) := by
  have rows := charge_bound s h4 cap fit allowed pre last
  rw [root_live] at rows
  have terms := terminal s L cap good fit
  have budget := funding (d:=d) s L h4 fit.funded
  unfold total
  omega

theorem no_cap21_of_covered (cover : Covered) (scope : supportSize G ≤ 43) (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    False := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  have bad := no_colourable173 cap
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,T,z,D,p,a,s,least,w,c,good⟩ := TripleLast.maxRun (C:=21) h4 sz fl (Walk.root (G:=G)) start
  simp only [Nat.zero_add,Int.zero_add] at w
  let U := ∑ x ∈ univ \ T.erase z, inactiveAt G x
  have L : Record 21 20 16 G (T.erase z) k p a U := ⟨w,⟨c,good⟩,rfl⟩
  obtain ⟨m,bot,top,low,pre,last⟩ := TripleLast.exactPeak s least h4 cap
  have size := Triple.count s
  rw [root_live] at size
  have sk : 20+k ≤ supportSize G := by change 20+k ≤ (activeSet G).card; omega
  have sn : supportSize G ≤ 173 := by
    change (activeSet G).card ≤ 173
    simpa only [Fintype.card_fin] using card_le_univ (activeSet G)
  have sub : univ \ T ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) (erase_subset z T)).trans L.pool.active
  have root := (Triple.suffix173 s h4 cap s.length sub).1
  simp only [energy_root,show ((univ : Finset (Fin 173)) \ univ).card = 0 by simp,Nat.cast_zero,mul_zero,add_zero] at root
  obtain ⟨x,possible,allowed⟩ := honest h4 cap root sk
  obtain ⟨d,l,matchesR,fit⟩ := cover _ _ sk scope _ bot top _ possible
  have rows := allowed d.window matchesR
  have bound := (lower s L h4 cap low d matchesR).trans (upper s L h4 cap good fit rows pre last)
  exact (not_lt_of_ge (le_of_add_le_add_right bound)) fit.strict

#print axioms comparison173
#print axioms no_colourable173
#print axioms terminal
#print axioms funding
#print axioms upper
#print axioms no_cap21_of_covered
end
end Erdos151.Cap21.Nested.Trio
