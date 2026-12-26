import RouteBase
import CompareInfra

/-!
A mean-score recurrence on one route. Charge the payment plus four times
the selected excess on every deletion, including the terminal deletion.
The initial and terminal loads bound this sum without specifying the
intermediate selected rows.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P F : Finset (Fin n)} {x : Fin n}

/-- The initial active set stays fixed. A vertex can cease to be live
while it still contributes to the load on the surviving active rows. -/
def meanPotential (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : ℤ :=
  4*loadOn G P (P ∩ activeSet G) - residual G P - 4*mass (bare G) (P ∩ activeSet G)

theorem meanPotential_step (hx : Live G P x) :
    payAt G P x + 4*extraAt G P x + 32 + meanPotential G (P.erase x) ≤ meanPotential G P := by
  let S := P ∩ activeSet G
  have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  have mem : x ∈ S := live_in_active live
  have erase (H : SimpleGraph (Fin n)) : into H (S.erase x) x = into H S x := by
    simpa [into,incidence] using sum_erase_add S (incidence H x) mem
  have inc : S ⊆ P := inter_subset_left
  have load := load_erase G inc mem
  unfold weighted at load
  rw [erase,erase] at load
  have mark := into_mono (markedGraph G) (show liveSet G P ⊆ S from live_in_active) x
  have massEq := mass_erase (bare G) mem
  obtain ⟨_,paid,drop⟩ := pay_step hx
  unfold meanPotential
  rw [show P.erase x ∩ activeSet G = S.erase x by ext v; simp [S]]
  unfold payAt creditAt extraAt at *
  dsimp only [S] at *
  omega

/-- Charging four extra units per selected unit of excess cancels
the excess term in the adaptive score. -/
theorem meanPotential_score (C : ℕ) (hx : Live G P x) :
    4*(C:ℤ)+16 - 2*adaptiveScore C G P x + meanPotential G (P.erase x) ≤
      meanPotential G P := by
  have step := meanPotential_step hx
  rw [shortfall_eq C] at step
  unfold adaptiveScore gapAt
  omega

/-- The two divisions use integer floors in the displayed order. -/
def routeMean (C q : ℕ) (β : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => (q:ℤ)*(4*(C:ℤ)-16) + 2*β
  | s, k+1 =>
    let l := (k:ℤ)+1+q
    let B := β+8*((k:ℤ)+1)
    (4*(C:ℤ)-16)*l +
      (l*routeMean C q β (s-1) k + 2*((q:ℤ)-1)*(2*(s:ℤ)+l)*B/(s:ℤ))/(l-1)

/-- Arithmetic for one nonterminal step. The reserve difference pays at
least the selected score. Its coefficient after clearing the outer
denominator is 2*l*(l-a-1). -/
private theorem mean_recur {A B E M N T U V y s l a : ℤ}
    (hs : 0 < s) (hl : 0 < l-1) (ha : 0 ≤ a) (hla : a+1 ≤ l)
    (mean : s*l*y ≤ s*(M-2*E)-l*E) (en : B ≤ E)
    (res : N+y ≤ M) (step : A-2*y + V ≤ U)
    (tail : T ≤ (l-1)*V + 2*(l-a-1)*N) :
    A*l + (l*T + 2*a*(2*s+l)*B/s)/(l-1) ≤ l*U + 2*(l-a)*M := by
  have lp : 0 ≤ l := by omega
  have inner : 2*a*(2*s+l)*B/s ≤ 2*a*(M-l*y) := by
    apply (mul_le_mul_iff_left₀ hs).mp
    have rd := Int.ediv_mul_le (2*a*(2*s+l)*B) hs.ne'
    have price := mul_le_mul_of_nonneg_left mean (show 0 ≤ 2*a by omega)
    have floor := mul_le_mul_of_nonneg_left en (show 0 ≤ 2*a*(2*s+l) by positivity)
    linarith only [rd,price,floor]
  have rd := Int.ediv_mul_le (l*T + 2*a*(2*s+l)*B/s) hl.ne'
  have pay := mul_le_mul_of_nonneg_left step (show 0 ≤ l*(l-1) by positivity)
  have save := mul_le_mul_of_nonneg_left res
    (show 0 ≤ 2*l*(l-a-1) from mul_nonneg (by omega) (by omega))
  have ih := mul_le_mul_of_nonneg_left tail lp
  apply (mul_le_mul_iff_left₀ hl).mp
  rw [add_mul]
  linarith only [rd,inner,pay,save,ih]

/-- Both terminal rules suffice. The payment-maximising choice minimises
shortfall. The adaptive choice has score at most the live average. -/
private theorem mean_stop (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hb : 8 ≤ β) (hx : Live G P x) (lo : q ≤ (liveSet G P).card)
    (en : β ≤ energy G P) (rule : StopRule C β G P x) :
    (q:ℤ)*adaptiveScore C G P x + β ≤ reserve C G P := by
  have mem : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  rcases rule with first | ⟨_,second⟩
  · have least (y) (hy : y ∈ liveSet G P) : shortfall C G P x ≤ shortfall C G P y := by
      have h := first y hy
      rw [shortfall_eq C,shortfall_eq C] at h
      omega
    have paid := shortfall_price h4 cap mem least lo
    have ep := (deficit_bounds h4 cap mem).1
    unfold adaptiveScore gapAt
    linarith only [paid,en,mul_nonneg (Int.natCast_nonneg q) ep]
  · have res := reserve_energy (P := P) h4 cap
    by_cases pos : 0 ≤ adaptiveScore C G P x
    · have avg := adaptive_average second
      have cmp := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr lo) pos
      unfold adaptiveScore at cmp ⊢
      omega
    · have neg := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q)
        (le_of_not_ge pos)
      omega

set_option maxHeartbeats 1000000 in
private theorem Route.mean_suffix {s : ℕ} (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (route : Route C q β G F P k p) (bound : (liveSet G P).card ≤ s) :
    routeMean C q β s k ≤
      ((k:ℤ)+q)*(meanPotential G P - meanPotential G F - 32*((k:ℤ)+1)) +
        2*((k:ℤ)+1)*reserve C G P := by
  induction route generalizing s with
  | @stop P x hx lo en rule =>
    have last := mean_stop h4 cap hb hx lo en rule
    have pay := mul_le_mul_of_nonneg_left (meanPotential_score C hx) (Int.natCast_nonneg q)
    rw [routeMean]
    push_cast
    linarith only [last,pay]
  | @step F P k x p hx least next ih =>
    have shrink := liveSet_card_step hx
    have tail := ih (s := s-1) (by omega)
    have tr := Route.step hx least next
    obtain ⟨lo,en⟩ := tr.paid.trace.floors h4 hb fl
    let l := (k:ℤ)+1+q
    let a := (q:ℤ)-1
    have res := reserve_energy (P := P) h4 cap
    have pick := mean_bound (l := l) (s := s) (by unfold l; omega)
      (by unfold l; omega) (by omega) (by omega) res (adaptive_average least)
    have dec : reserve C G (P.erase x) + adaptiveScore C G P x ≤ reserve C G P := by
      have old := reserve_erase h4 cap hx
      have ep := (deficit_bounds h4 cap
        (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)).1
      unfold adaptiveScore gapAt shortfall
      omega
    rw [routeMean]
    push_cast at en ⊢
    rw [show 2*((k:ℤ)+1+1) = 2*(l-a) by unfold l a; ring]
    apply mean_recur (a := a) (y := adaptiveScore C G P x)
      (N := reserve C G (P.erase x))
      (V := meanPotential G (P.erase x) - meanPotential G F - 32*((k:ℤ)+1))
      (by omega) (by unfold l; omega) (by unfold a; omega) (by unfold l a; omega)
      pick en dec
    · have pay := meanPotential_score C hx
      omega
    · unfold l a
      linarith only [tail]

/-- The recurrence controls a linear combination of root and terminal
widths, active loads and internal bare masses on the very same route. -/
theorem Route.mean (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (route : Route C q β G F univ k p) :
    routeMean C q β (supportSize G) k ≤ ((k:ℤ)+q) *
      (4*loadOn G univ (activeSet G) - 4*loadOn G F (F ∩ activeSet G) -
        graphWidth G + residual G F - 32*((k:ℤ)+1) -
        4*(mass (bare G) (activeSet G) - mass (bare G) (F ∩ activeSet G))) +
      2*((k:ℤ)+1)*reserve C G univ := by
  have est := route.mean_suffix hq hb h4 cap fl (s := supportSize G) (by rw [root_live]; exact le_rfl)
  unfold meanPotential at est
  rw [univ_inter, residual_root_eq_graphWidth] at est
  linarith only [est]

#print axioms meanPotential_step
#print axioms Route.mean
end
end Erdos151.Adaptive
