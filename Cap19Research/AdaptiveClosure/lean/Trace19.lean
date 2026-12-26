import AdaptiveCap

/-! Keep the actual recursive choices in Lean134's adaptive walk. This file
uses the original payment and accounting lemmas from AdaptiveCap and Recurrence. -/

namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

/-- The k nonterminal deletions, each selected by minimum adaptive score.
The final deletion need not minimise that score, so the trace ends just before it. -/
inductive Trace {n : Nat} (C q : Nat) (β : Int) (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Nat → Prop where
  | stop {P} (lo : q ≤ (liveSet G P).card) (en : β ≤ energy G P) :
      Trace C q β G P 0
  | step {P k x} (hx : Live G P x)
      (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
      (next : Trace C q β G (P.erase x) k) : Trace C q β G P (k+1)

/-- The first stopping rule maximises the immediate payment. In the
second rule a failed first trial forces eight more units of energy. -/
def StopRule {n : ℕ} (C : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (x : Fin n) : Prop :=
  (∀ y ∈ liveSet G P, payAt G P y ≤ payAt G P x) ∨
  (β + 8 ≤ energy G P ∧
    ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)

/-- The same recursion also retains the payment actually made at each choice.
Both terminal branches delete one live vertex. -/
inductive PaidTrace {n : ℕ} (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → ℕ → ℤ → Prop where
  | stop {P x} (hx : Live G P x) (lo : q ≤ (liveSet G P).card) (en : β ≤ energy G P)
      (rule : StopRule C β G P x) : PaidTrace C q β G P 0 (payAt G P x)
  | step {P k x p} (hx : Live G P x)
      (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
      (next : PaidTrace C q β G (P.erase x) k p) :
      PaidTrace C q β G P (k+1) (payAt G P x+p)

theorem PaidTrace.trace {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} (h : PaidTrace C q β G P k p) : Trace C q β G P k := by
  induction h with
  | stop _ lo en _ => exact .stop lo en
  | step hx least _ ih => exact .step hx least ih

/-- Preserve the terminal remainder as an index of the recursive choices.
This couples the paid trace to the terminal comparison on exactly F. -/
inductive Route {n : ℕ} (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Finset (Fin n) → ℕ → ℤ → Prop where
  | stop {P x} (hx : Live G P x) (lo : q ≤ (liveSet G P).card) (en : β ≤ energy G P)
      (rule : StopRule C β G P x) : Route C q β G (P.erase x) P 0 (payAt G P x)
  | step {F P k x p} (hx : Live G P x)
      (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
      (next : Route C q β G F (P.erase x) k p) :
      Route C q β G F P (k+1) (payAt G P x+p)

theorem Route.paid {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
    {F P : Finset (Fin n)} (h : Route C q β G F P k p) : PaidTrace C q β G P k p := by
  induction h with
  | stop hx lo en rule => exact .stop hx lo en rule
  | step hx least _ ih => exact .step hx least ih

variable {n C q : Nat} {β : Int} {G : SimpleGraph (Fin n)}

/-- Witness support is inside the current live set even on the failed first trial. -/
private theorem trace_floor {P : Finset (Fin n)} {x : Fin n} (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (hx : Live G P x) :
    q ≤ (liveSet G P).card ∧ β ≤ energy G P := by
  obtain ⟨Q,w,inside,_⟩ := hx
  refine ⟨(sz Q w).trans ?_,(fl Q w).trans (energy_contains h4 w inside)⟩
  unfold order gcount graphSupport
  apply card_le_card
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy
  have hit : y ∈ Q.support := hy
  exact mem_filter.mpr ⟨inside y hit,Q,w,inside,hit⟩

private theorem trace_pay (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :
    payAt G P x = 4*(C:Int)-16-2*(gapAt C G P x+extraAt G P x) := by
  rw [shortfall_eq C,gapAt]
  omega

-- Keep the Trace and the payment Account in the *same* suffix induction.
set_option maxHeartbeats 1000000 in
theorem route_suffix (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {s i : Nat} {p a : Int} (bound : (liveSet G P).card ≤ s)
    (w : Walk G i P p a) (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      Route C q β G S P k u ∧
      Erdos151.Adaptive.Account C q β s (liveSet G P).card k (energy G P) (reserve C G P) u := by
  obtain ⟨y,my,ys⟩ := exists_min_image _ (shortfall C G P) (liveSet_nonempty_of_bad bad)
  have hy := (mem_filter.mp my).2
  obtain ⟨lo,en⟩ := trace_floor h4 sz fl hy
  by_cases gy : GraphColourable (restrict (markedGraph G) (P.erase y))
  · have rule : StopRule C β G P y := by
      left
      intro z hz
      rw [shortfall_eq C,shortfall_eq C]
      have := ys z hz
      omega
    refine ⟨0,_,_,_,w.step hy,gy,.stop hy lo en rule,?_⟩
    have hb := shortfall_price h4 cap my ys lo
    rw [shortfall_eq C]
    exact Erdos151.Adaptive.stop_short lo en (by omega)
  obtain ⟨x,mx,xs⟩ := exists_min_image _ (adaptiveScore C G P) (liveSet_nonempty_of_bad bad)
  have hx := (mem_filter.mp mx).2
  have avg := adaptive_average xs
  have res := reserve_energy (P := P) h4 cap
  obtain ⟨ep,lim⟩ := deficit_bounds h4 cap mx
  by_cases gx : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨z,hz⟩ := liveSet_nonempty_of_bad gy
    have en' := (trace_floor h4 sz fl (mem_filter.mp hz).2).2
    have save := energy_erase h4 (fun Q h => (show (8:Int) ≤ β from hb).trans (fl Q h)) hy
    have rule : StopRule C β G P x := Or.inr ⟨by omega,xs⟩
    refine ⟨0,_,_,_,w.step hx,gx,.stop hx lo en rule,?_⟩
    have avg' := mean_bound (l := q) (s := s) (by omega) (by omega)
      (by omega) (by omega) res avg
    have ub : extraAt G P x ≤ (C:Int)-8 := by
      have := into_nonneg (bare G) P x
      unfold deficit at lim
      omega
    rw [trace_pay]
    exact Erdos151.Adaptive.stop_second hq lo bound (by omega) ub avg'
  have shrink := liveSet_card_step hx
  have next : (liveSet G (P.erase x)).card ≤ s-1 := by omega
  obtain ⟨k,S,u,v,tail,good,tr,led⟩ := route_suffix hq hb h4 cap sz fl next (w.step hx) gx
  have large : k+1+q ≤ (liveSet G P).card := by
    obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := led
    omega
  obtain ⟨f,l,t,fp,clip,dr,strong,h1,h2,count1,count2⟩ := erase_account hq hb h4 cap sz fl hx
  have dec : reserve C G (P.erase x)+gapAt C G P x+2*extraAt G P x ≤ reserve C G P := by
    have := reserve_erase h4 cap hx
    unfold gapAt shortfall
    omega
  refine ⟨k+1,S,payAt G P x+u,creditAt G P x+v,?_,good,.step hx xs tr,?_⟩
  · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
    exact tail
  · rw [trace_pay]
    exact Erdos151.Adaptive.step hq large bound (by omega) res ep fp clip avg dec
      dr strong h1 h2 led count1 count2
termination_by (liveSet G P).card
decreasing_by omega

-- Keep the Trace and the payment Account in the *same* suffix induction.
set_option maxHeartbeats 1000000 in
theorem trace_suffix (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {s i : Nat} {p a : Int} (bound : (liveSet G P).card ≤ s)
    (w : Walk G i P p a) (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      PaidTrace C q β G P k u ∧
      Erdos151.Adaptive.Account C q β s (liveSet G P).card k (energy G P) (reserve C G P) u := by
  obtain ⟨k,S,u,v,ws,good,route,led⟩ := route_suffix hq hb h4 cap sz fl bound w bad
  exact ⟨k,S,u,v,ws,good,route.paid,led⟩

/-- One walk satisfies both the minimiser trace and the original payment bound. -/
theorem adaptive_walk_route (hq : 2 ≤ q) (hc : 8 ≤ C) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (bad : ¬ Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      Route C q β G S univ k p ∧ q+k ≤ supportSize G ∧ β+8*(k:Int) ≤ exc (J G) ∧
      Erdos151.Adaptive.payment C q β (supportSize G) k ≤ ((k:Int)+q)*p +
        2*(k+1:Int)*reserve C G univ + 2*((q:Int)-1)*exc (J G) := by
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,S,p,a,w,good,tr,led⟩ :=
    route_suffix hq hb h4 cap sz fl le_rfl (Walk.root (G := G)) start
  rw [root_live,energy_root] at led
  simp only [Nat.zero_add,Int.zero_add] at w
  exact ⟨k,S,p,a,w,good,tr,led.finish hq hc⟩

theorem adaptive_walk_trace (hq : 2 ≤ q) (hc : 8 ≤ C) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (bad : ¬ Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      Trace C q β G univ k ∧ PaidTrace C q β G univ k p ∧ q+k ≤ supportSize G ∧ β+8*(k:Int) ≤ exc (J G) ∧
      Erdos151.Adaptive.payment C q β (supportSize G) k ≤ ((k:Int)+q)*p +
        2*(k+1:Int)*reserve C G univ + 2*((q:Int)-1)*exc (J G) := by
  obtain ⟨k,S,p,a,w,good,r,rest⟩ := adaptive_walk_route hq hc hb h4 cap sz fl bad
  exact ⟨k,S,p,a,w,good,r.paid.trace,r.paid,rest⟩

#print axioms adaptive_walk_trace
#print axioms adaptive_walk_route

end
end Erdos151.Adaptive
