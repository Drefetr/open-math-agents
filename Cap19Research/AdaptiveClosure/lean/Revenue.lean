import Schedule

/-!
Use the score schedule to lower-bound the actual payment on that same walk.
The two prices c and d can be read off the initial active rows.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card from Prefix19
noncomputable section

variable {n C q k l : ℕ} {β c d p : ℤ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {R : ℕ → ℤ} {I : Finset (Fin n) → Prop}

def scorePayment (C q : ℕ) (β : ℤ) (s k : ℕ) (E c d : ℤ) (R : ℕ → ℤ) : ℤ :=
  let gap := s - (k+q)
  16 + 4*d + 2*((2*(C:ℤ)-8)*k + (∑ i ∈ range k, R i) - (E - β - 8*k) -
    c*(min k (gap/11) : ℕ) - max 0 (c+8-β)*(min k (gap/(q-1)) : ℕ))

/-- The energy in excess of the terminal floor may be spent on the
terminal payment instead of on earlier selected excesses. -/
def LastFloor (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (d : ℤ) : Prop :=
  ∀ P x, univ \ liveSet G univ ⊆ P → Live G P x →
    q ≤ (liveSet G P).card → β ≤ energy G P → StopRule C β G P x →
    16 + 4*d ≤ payAt G P x + 2*(energy G P-β)

/-- Even one live vertex with at least d bare neighbours suffices for the
terminal allowance, up to d = 6. It need not be the vertex erased. -/
theorem LastFloor.of_peak (h4 : G.CliqueFree 4) (hd : d ≤ 6)
    (peak : ∀ P, univ \ liveSet G univ ⊆ P → q ≤ (liveSet G P).card →
      ∃ y ∈ liveSet G P, d ≤ into (bare G) P y) :
    LastFloor C q β G d := by
  intro P x outside hx lo en rule
  obtain ⟨y,hy,b⟩ := peak P outside lo
  have wy := live_weight_nonneg h4 hy
  have wx := live_weight_nonneg h4 (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
  have bx := into_nonneg (bare G) P x
  rcases rule with first | ⟨extra,second⟩
  · have pay := first y hy
    unfold payAt at pay ⊢
    omega
  · have score := second y hy
    unfold adaptiveScore gapAt shortfall deficit extraAt at score
    unfold payAt
    omega

/-- A sufficient test using only the root histogram. At least one of the
q remaining live vertices has exterior bare degree at least d. -/
theorem LastFloor.of_few (h4 : G.CliqueFree 4) (hd : d ≤ 6)
    (few : ((liveSet G univ).filter fun y =>
      into (bare G) (univ \ liveSet G univ) y < d).card < q) :
    LastFloor C q β G d := by
  apply LastFloor.of_peak h4 hd
  intro P outside lo
  by_contra! low
  refine (not_le_of_gt few) (lo.trans (card_le_card ?_))
  intro y hy
  exact mem_filter.mpr ⟨liveSet_subset (subset_univ P) hy,
    lt_of_le_of_lt (into_mono _ outside y) (low y hy)⟩

set_option maxHeartbeats 800000 in
private theorem PaidTrace.sum_payment (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (upper : ∀ y ∈ liveSet G univ, extraAt G univ y ≤ c)
    (lower : LastFloor C q β G d)
    (paid : PaidTrace C q β G P l p) (card : (univ \ P).card + l = k)
    (outside : univ \ liveSet G univ ⊆ P)
    (start : I P) (force : ScoreInvariant C q β G k R I) :
    ∃ a b : ℕ, a ≤ l ∧ b ≤ l ∧
      q+l+11*a ≤ (liveSet G P).card ∧ q+l+(q-1)*b ≤ (liveSet G P).card ∧
      16 + 4*d + 2*((2*(C:ℤ)-8)*l + (∑ i ∈ range l, R ((univ \ P).card+i)) -
        (energy G P - β - 8*(l:ℤ)) - c*a - max 0 (c+8-β)*b) ≤ p := by
  induction paid with
  | @stop P x hx lo en rule =>
    refine ⟨0,0,by decide,by decide,by simpa,by simpa,?_⟩
    have := lower P x outside hx lo en rule
    simp only [sum_range_zero,Nat.cast_zero,mul_zero]
    omega
  | @step P l x p hx least next ih =>
    have mem : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
    have sub := liveSet_subset (G := G) (subset_univ P)
    obtain ⟨hit,post⟩ := force P l x (PaidTrace.step hx least next).trace card start hx least
    obtain ⟨a,b,ha,hb,ca,cb,pay⟩ := excess_step h4 sz fl hx (le_refl (extraAt G P x))
    have out : univ \ liveSet G univ ⊆ P.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ sub mem),outside hy⟩
    obtain ⟨A,B,hA,hB,cA,cB,tail⟩ := ih (by rw [erase_card hx.mem]; omega) out post
    refine ⟨a+A,b+B,by omega,by omega,by omega,?_,?_⟩
    · rw [Nat.mul_add]
      omega
    have le : extraAt G P x ≤ c := by
      have first := upper x (sub mem)
      have := into_mono (markedGraph G) sub x
      unfold extraAt at *
      omega
    have de := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg a)
    have df := mul_le_mul_of_nonneg_right
      (show max 0 (extraAt G P x-(β-8)) ≤ max 0 (c+8-β) by omega) (Int.natCast_nonneg b)
    have eq : 2*(2*(C:ℤ)-8+ R (univ \ P).card) ≤ payAt G P x + 4*extraAt G P x := by
      unfold adaptiveScore gapAt shortfall deficit extraAt at hit
      unfold payAt extraAt
      omega
    rw [erase_card hx.mem] at tail
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm 1] at tail
    push_cast
    linarith only [pay,tail,de,df,eq]

theorem Scored.payment_from_last (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hc : 0 ≤ c)
    (upper : ∀ y ∈ liveSet G univ, extraAt G univ y ≤ c)
    (lower : LastFloor C q β G d)
    (paid : PaidTrace C q β G univ k p) (scored : Scored C q β G k R) :
    scorePayment C q β (supportSize G) k (exc (J G)) c d R ≤ p := by
  obtain ⟨I,start,force⟩ := scored
  obtain ⟨a,b,la,lb,ca,cb,total⟩ := paid.sum_payment h4 sz fl upper lower
    (by simp) (subset_univ _) start force
  rw [root_live] at ca cb
  change q+k+11*a ≤ supportSize G at ca
  change q+k+(q-1)*b ≤ supportSize G at cb
  let gap := supportSize G - (k+q)
  have ha : (a:ℤ) ≤ (min k (gap/11) : ℕ) := by unfold gap; omega
  have hb : (b:ℤ) ≤ (min k (gap/(q-1)) : ℕ) := by
    apply Int.ofNat_le.mpr
    exact le_min lb ((Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]
      unfold gap
      omega))
  simp [energy_root] at total
  unfold scorePayment
  dsimp only
  unfold gap at ha hb
  linarith only [total, mul_le_mul_of_nonneg_left ha hc,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ max 0 (c+8-β) by omega)]

theorem Scored.payment (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hc : 0 ≤ c)
    (upper : ∀ y ∈ liveSet G univ, extraAt G univ y ≤ c)
    (lower : ∀ y ∈ liveSet G univ, d ≤ into (bare G) (univ \ liveSet G univ) y)
    (paid : PaidTrace C q β G univ k p) (scored : Scored C q β G k R) :
    scorePayment C q β (supportSize G) k (exc (J G)) c d R ≤ p := by
  refine scored.payment_from_last hq h4 sz fl hc upper ?_ paid
  intro P x outside hx _ en _
  have mem : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  have ext := (lower _ (liveSet_subset (subset_univ P) mem)).trans (into_mono _ outside x)
  have w := live_weight_nonneg h4 mem
  unfold payAt
  omega

#print axioms LastFloor.of_peak
#print axioms LastFloor.of_few
#print axioms Scored.payment_from_last
#print axioms Scored.payment
end
end Erdos151.Adaptive
