import Recurrence
import Critical
import Energy

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section
variable {n : Nat} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}

/-- Losing at most eleven live vertices pays for the chosen excess twice. -/
theorem energy_erase_small (h4 : G.CliqueFree 4) (hx : Live G P x)
    (small : (liveSet G P \ liveSet G (P.erase x)).card ≤ 11) :
    energy G (P.erase x) + 8 + 2 * extraAt G P x ≤ energy G P := by
  have sub := liveSet_subset (G := G) (erase_subset x P)
  have free : (markedGraph G).CliqueFree 4 := h4.anti (fun _ _ e => e.1)
  have lost : x ∈ liveSet G P \ liveSet G (P.erase x) :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx.mem,hx⟩,
      fun h => notMem_erase x P (mem_filter.mp h).1⟩
  have le := Erdos151.Cap18.energy_drop_small free sub lost small
    (fun _ hy => sub_nonneg.mp (live_weight_nonneg h4 (mem_sdiff.mp hy).1))
  rw [energy_sum,energy_sum]
  change 8 + 2 * extraAt G P x ≤
    (∑ y ∈ liveSet G P, (into (markedGraph G) (liveSet G P) y - 8)) -
    (∑ y ∈ liveSet G (P.erase x), (into (markedGraph G) (liveSet G (P.erase x)) y - 8)) at le
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand

/-! Adaptive deletion for any literal cap and any two admissible intrinsic floors. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n C q : Nat} {β : Int} {G Q : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}

private theorem live_size (w : Witness G Q) (inside : ∀ v ∈ Q.support, v ∈ P) :
    order Q ≤ (liveSet G P).card := by
  unfold order gcount graphSupport
  apply card_le_card
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy
  have hit : y ∈ Q.support := hy
  exact mem_filter.mpr ⟨inside y hit,Q,w,inside,hit⟩

private theorem live_floor (h4 : G.CliqueFree 4) (sz : OrderFloor G q)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q) (hx : Live G P x) :
    q ≤ (liveSet G P).card ∧ β ≤ energy G P := by
  obtain ⟨Q,w,inside,_⟩ := hx
  exact ⟨(sz Q w).trans (live_size w inside),(fl Q w).trans (energy_contains h4 w inside)⟩

/-- The clip can cost up to max 0 (C - β), only when a whole witness disappears. -/
theorem erase_account (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hx : Live G P x) :
    ∃ (f : Int) (a t : Nat), 0 ≤ f ∧ extraAt G P x ≤ f+loss C β*t ∧
      energy G (P.erase x)+8+f ≤ energy G P ∧
      energy G (P.erase x)+8+2*f ≤ energy G P+(C-8:Int)*a ∧
      a ≤ 1 ∧ t ≤ 1 ∧
      (liveSet G (P.erase x)).card+11*a+1 ≤ (liveSet G P).card ∧
      (liveSet G (P.erase x)).card+(q-1)*t+1 ≤ (liveSet G P).card := by
  let U := liveSet G P
  let V := liveSet G (P.erase x)
  have sub : V ⊆ U := liveSet_subset (erase_subset x P)
  have size := card_sdiff_add_card_eq_card sub
  have step : V.card+1 ≤ U.card := liveSet_card_step hx
  have mem : x ∈ U := mem_filter.mpr ⟨hx.mem,hx⟩
  obtain ⟨ep,lim⟩ := deficit_bounds h4 cap mem
  have ub : extraAt G P x ≤ (C:Int)-8 := by
    have := into_nonneg (bare G) P x
    unfold deficit at lim
    omega
  by_cases small : (U \ V).card ≤ 11
  · have strong := energy_erase_small h4 hx small
    exact ⟨extraAt G P x,0,0,ep,by simp,by omega,by simp; omega,by decide,by decide,
      by change V.card+11*0+1 ≤ U.card; omega,by change V.card+(q-1)*0+1 ≤ U.card; simpa⟩
  obtain ⟨Q,w,inside,hit⟩ := hx
  by_cases split : ∃ y ∈ Q.support, y ∈ V
  · have drop : energy G (P.erase x)+8+extraAt G P x ≤ energy G P :=
      energy_erase_with_extra h4 w inside hit split
    refine ⟨extraAt G P x,1,0,ep,by simp,drop,by simp; omega,by decide,by decide,?_,?_⟩
    · change V.card+11*1+1 ≤ U.card
      omega
    · exact step
  have off (y) (hy : y ∈ Q.support) : y ∈ U \ V :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨inside y hy,Q,w,inside,hy⟩,fun h => split ⟨y,hy,h⟩⟩
  have many : q ≤ (U \ V).card := by
    apply (sz Q w).trans
    unfold order gcount graphSupport
    apply card_le_card
    intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy
    exact off y hy
  have cost : β ≤ lostWeight G (P.erase x) P :=
    (fl Q w).trans (lost_witness h4 w off)
  have nonneg : 0 ≤ cutMass (markedGraph G) V (U \ V) :=
    sum_nonneg fun y _ => into_nonneg _ _ y
  have drop : energy G P - energy G (P.erase x) =
      lostWeight G (P.erase x) P + cutMass (markedGraph G) V (U \ V) :=
    energy_drop (erase_subset x P)
  refine ⟨min (extraAt G P x) (β-8),1,1,by omega,
    by simp [loss]; omega,by omega,by simp; omega,by decide,by decide,?_,?_⟩
  · change V.card+11*1+1 ≤ U.card
    omega
  · change V.card+(q-1)*1+1 ≤ U.card
    rw [Nat.mul_one]; omega

def gapAt (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  shortfall C G P x - extraAt G P x

def adaptiveScore (C : Nat) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  gapAt C G P x - extraAt G P x

theorem adaptive_average
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) :
    ((liveSet G P).card : Int)*(gapAt C G P x-extraAt G P x) ≤
      reserve C G P-3*energy G P := by
  have avg : (∑ _y ∈ liveSet G P, adaptiveScore C G P x) ≤
      ∑ y ∈ liveSet G P, adaptiveScore C G P y := sum_le_sum least
  have m : 0 ≤ mass (bare G) (liveSet G P) := sum_nonneg fun _ _ => into_nonneg _ _ _
  have e : energy G P = ∑ y ∈ liveSet G P, extraAt G P y := energy_sum
  rw [sum_const,nsmul_eq_mul] at avg
  unfold adaptiveScore gapAt shortfall at avg
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum] at avg
  rw [reserve,e,gapAt,shortfall]
  omega

private theorem adaptive_pay (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    payAt G P x = 4*(C:Int)-16-2*(gapAt C G P x+extraAt G P x) := by
  rw [shortfall_eq C,gapAt]
  omega

set_option maxHeartbeats 1000000 in
theorem adaptive_suffix (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {s i : Nat} {p a : Int} (bound : (liveSet G P).card ≤ s)
    (w : Walk G i P p a) (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      Erdos151.Adaptive.Account C q β s (liveSet G P).card k (energy G P) (reserve C G P) u := by
  obtain ⟨y,my,ys⟩ := exists_min_image _ (shortfall C G P) (liveSet_nonempty_of_bad bad)
  have hy := (mem_filter.mp my).2
  obtain ⟨lo,en⟩ := live_floor h4 sz fl hy
  by_cases gy : GraphColourable (restrict (markedGraph G) (P.erase y))
  · refine ⟨0,_,_,_,w.step hy,gy,?_⟩
    have hb := shortfall_price h4 cap my ys lo
    rw [shortfall_eq C]
    exact Erdos151.Adaptive.stop_short lo en (by omega)
  obtain ⟨x,mx,xs⟩ := exists_min_image _ (adaptiveScore C G P) (liveSet_nonempty_of_bad bad)
  have hx := (mem_filter.mp mx).2
  have avg := adaptive_average xs
  have res := reserve_energy (P := P) h4 cap
  obtain ⟨ep,lim⟩ := deficit_bounds h4 cap mx
  by_cases gx : GraphColourable (restrict (markedGraph G) (P.erase x))
  · refine ⟨0,_,_,_,w.step hx,gx,?_⟩
    obtain ⟨z,hz⟩ := liveSet_nonempty_of_bad gy
    have en' := (live_floor h4 sz fl (mem_filter.mp hz).2).2
    have save := energy_erase h4 (fun Q h => (show (8:Int) ≤ β from hb).trans (fl Q h)) hy
    have avg' := mean_bound (l := q) (s := s) (by omega) (by omega)
      (by omega) (by omega) res avg
    have ub : extraAt G P x ≤ (C:Int)-8 := by
      have := into_nonneg (bare G) P x
      unfold deficit at lim
      omega
    rw [adaptive_pay]
    exact Erdos151.Adaptive.stop_second hq lo bound (by omega) ub avg'
  have shrink := liveSet_card_step hx
  have next : (liveSet G (P.erase x)).card ≤ s-1 := by omega
  obtain ⟨k,S,u,v,tail,good,led⟩ := adaptive_suffix hq hb h4 cap sz fl next (w.step hx) gx
  have large : k+1+q ≤ (liveSet G P).card := by
    obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := led
    omega
  obtain ⟨f,l,t,fp,clip,dr,strong,h1,h2,count1,count2⟩ := erase_account hq hb h4 cap sz fl hx
  have dec : reserve C G (P.erase x)+gapAt C G P x+2*extraAt G P x ≤ reserve C G P := by
    have := reserve_erase h4 cap hx
    unfold gapAt shortfall
    omega
  refine ⟨k+1,S,payAt G P x+u,creditAt G P x+v,?_,good,?_⟩
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
  · rw [adaptive_pay]
    exact Erdos151.Adaptive.step hq large bound (by omega) res ep fp clip avg dec
      dr strong h1 h2 led count1 count2
termination_by (liveSet G P).card
decreasing_by omega

/-- The strengthened payment bound uses only two intrinsic witness floors. -/
theorem adaptive_walk (hq : 2 ≤ q) (hc : 8 ≤ C) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (bad : ¬ Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      q+k ≤ supportSize G ∧ β+8*(k:Int) ≤ exc (J G) ∧
      Erdos151.Adaptive.payment C q β (supportSize G) k ≤ ((k:Int)+q)*p +
        2*(k+1:Int)*reserve C G univ + 2*((q:Int)-1)*exc (J G) := by
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,S,p,a,w,good,led⟩ :=
    adaptive_suffix hq hb h4 cap sz fl le_rfl (Walk.root (G := G)) start
  rw [root_live,energy_root] at led
  simp only [Nat.zero_add,Int.zero_add] at w
  exact ⟨k,S,p,a,w,good,led.finish hq hc⟩

#print axioms adaptive_walk

end
end Erdos151.Adaptive
