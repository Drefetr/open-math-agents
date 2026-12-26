import Trace19

/-!
Energy required by a prefix of high-score recursive choices.
The two counters are allowed to overlap. The large-loss counter pays
for losing the second copy of r. A wholly lost witness can in addition
cost the difference between r and the guaranteed excess above eight.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k t : ℕ} {β r : ℤ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {x : Fin n}

/-- The guaranteed surplus above the basic cost of eight per deletion. -/
def prefixCost (q : ℕ) (β : ℤ) (s k t : ℕ) (r : ℤ) : ℤ :=
  let gap := s - (k+q)
  2*r*t - r*(min t (gap/11) : ℕ) -
    max 0 (r-(β-8)) * (min t (gap/(q-1)) : ℕ)

/-- The root rows that could be selected at threshold r. -/
def highRows (C : ℕ) (G : SimpleGraph (Fin n)) (r : ℤ) :=
  (liveSet G univ).filter fun y => adaptiveScore C G univ y ≤ -r

theorem Trace.floors (h4 : G.CliqueFree 4) (hb : 8 ≤ β)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G P k) :
    q+k ≤ (liveSet G P).card ∧ β+8*(k:ℤ) ≤ energy G P := by
  induction tr with
  | stop lo en => exact ⟨by omega, by omega⟩
  | step hx _ _ ih =>
    have := energy_erase h4 (fun Q h => hb.trans (fl Q h)) hx
    have := liveSet_card_step hx
    exact ⟨by omega, by omega⟩

private theorem high_mem (hx : Live G P x) (hit : adaptiveScore C G P x ≤ -r) :
    x ∈ highRows C G r := by
  have sub := liveSet_subset (G := G) (subset_univ P)
  refine mem_filter.mpr ⟨sub (mem_filter.mpr ⟨hx.mem,hx⟩),?_⟩
  have := into_mono (bare G) (subset_univ P) x
  have := into_mono (markedGraph G) sub x
  unfold adaptiveScore gapAt shortfall deficit extraAt at hit ⊢
  omega

/-- Keep the original loss counts, but price only the threshold r. -/
theorem excess_step (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hx : Live G P x) (high : r ≤ extraAt G P x) :
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      (liveSet G (P.erase x)).card + 1 + 11*a ≤ (liveSet G P).card ∧
      (liveSet G (P.erase x)).card + 1 + (q-1)*b ≤ (liveSet G P).card ∧
      energy G (P.erase x) + 8 + 2*r - r*a - max 0 (r-(β-8))*b ≤ energy G P := by
  let U := liveSet G P
  let V := liveSet G (P.erase x)
  have sub : V ⊆ U := liveSet_subset (erase_subset x P)
  have size := card_sdiff_add_card_eq_card sub
  have shrink := liveSet_card_step hx
  by_cases small : (U \ V).card ≤ 11
  · have drop := energy_erase_small h4 hx small
    refine ⟨0,0,by decide,by decide,by simpa,by simpa,?_⟩
    simp only [Nat.cast_zero,mul_zero]
    omega
  have large : V.card + 1 + 11 ≤ U.card := by omega
  obtain ⟨Q,w,inside,touch⟩ := hx
  by_cases split : ∃ y ∈ Q.support, y ∈ V
  · have drop := energy_erase_with_extra h4 w inside touch split
    refine ⟨1,0,by decide,by decide,by simpa using large,by simpa,?_⟩
    simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one]
    unfold extraAt at high
    omega
  have gone (y) (hy : y ∈ Q.support) : y ∈ U \ V :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨inside y hy,Q,w,inside,hy⟩,fun hy' => split ⟨y,hy,hy'⟩⟩
  have whole : q ≤ (U \ V).card := by
    apply (sz Q w).trans
    unfold order gcount graphSupport
    apply card_le_card
    intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy
    exact gone y hy
  have lost : β ≤ lostWeight G (P.erase x) P :=
    (fl Q w).trans (lost_witness h4 w gone)
  have nonneg : 0 ≤ cutMass (markedGraph G) V (U \ V) :=
    sum_nonneg fun y _ => into_nonneg _ _ y
  have drop : energy G P - energy G (P.erase x) =
      lostWeight G (P.erase x) P + cutMass (markedGraph G) V (U \ V) :=
    energy_drop (erase_subset x P)
  refine ⟨1,1,by decide,by decide,by simpa using large,?_,?_⟩
  · change V.card + 1 + (q-1)*1 ≤ U.card
    rw [Nat.mul_one]
    change V.card + 1 ≤ U.card at shrink
    omega
  · simp only [Nat.cast_one,mul_one]
    omega


private theorem high_step (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hx : Live G P x) (hit : adaptiveScore C G P x ≤ -r) :
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      (liveSet G (P.erase x)).card + 1 + 11*a ≤ (liveSet G P).card ∧
      (liveSet G (P.erase x)).card + 1 + (q-1)*b ≤ (liveSet G P).card ∧
      energy G (P.erase x) + 8 + 2*r - r*a - max 0 (r-(β-8))*b ≤ energy G P := by
  have lim := (deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ :
    x ∈ liveSet G P)).2
  have high : r ≤ extraAt G P x := by
    unfold adaptiveScore gapAt shortfall at hit
    omega
  exact excess_step h4 sz fl hx high

private theorem erase_card (hx : x ∈ P) :
    (univ \ P.erase x).card = (univ \ P).card + 1 := by
  rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)]
  have := card_erase_add_one hx
  have := card_le_card (subset_univ P)
  omega

/-- Either a prefix of length less than t exhausts the high scores, with
all its erasures drawn from the initial high set, or the first t choices
pay both counters. The final, possibly different, minimiser is excluded. -/
theorem Trace.prefix (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 8 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G P k) (len : t ≤ k)
    (erased : univ \ P ⊆ highRows C G r) :
    (∃ Z l, Trace C q β G Z l ∧ (univ \ Z).card + l = (univ \ P).card + k ∧
      k < l + t ∧ univ \ Z ⊆ highRows C G r ∧
      ∀ y ∈ liveSet G Z, -r < adaptiveScore C G Z y) ∨
    (∃ a b : ℕ, a ≤ t ∧ b ≤ t ∧
      q+k+11*a ≤ (liveSet G P).card ∧ q+k+(q-1)*b ≤ (liveSet G P).card ∧
      β+8*(k:ℤ)+2*r*t-r*a-max 0 (r-(β-8))*b ≤ energy G P) := by
  induction tr generalizing t with
  | stop lo en =>
    have : t = 0 := by omega
    subst t
    right
    exact ⟨0,0,by decide,by decide,by simpa,by simpa,by simpa⟩
  | @step P k x hx least next ih =>
    cases t with
    | zero =>
      obtain ⟨size,floor⟩ := (Trace.step hx least next).floors h4 hb fl
      right
      exact ⟨0,0,by decide,by decide,by simpa,by simpa,by simpa⟩
    | succ t =>
      by_cases high : adaptiveScore C G P x ≤ -r
      · have sub : univ \ (P.erase x) ⊆ highRows C G r := by
          intro y hy
          by_cases eq : y = x
          · exact eq.symm ▸ high_mem hx high
          exact erased (mem_sdiff.mpr ⟨mem_univ _,fun h =>
            (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)
        rcases ih (Nat.le_of_succ_le_succ len) sub with short | paid
        · obtain ⟨Z,l,tail,card,lt,inc,low⟩ := short
          have := erase_card hx.mem
          exact Or.inl ⟨Z,l,tail,by omega,by omega,inc,low⟩
        obtain ⟨a,b,atop,btop,sa,sb,charge⟩ := paid
        obtain ⟨u,v,ul,vl,hu,hv,drop⟩ := high_step h4 cap sz fl hx high
        right
        refine ⟨a+u,b+v,by omega,by omega,by omega,?_,?_⟩
        · rw [Nat.mul_add]
          omega
        · push_cast
          linarith only [drop,charge]
      · exact Or.inl ⟨P,k+1,Trace.step hx least next,rfl,by omega,erased,
          fun y my => lt_of_lt_of_le (lt_of_not_ge high) (least y my)⟩

/-- A price-independent statement. For any threshold, either the surplus
covers the prefix, or a specific earlier state certifies exhaustion. -/
theorem Trace.prefix_or (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G univ k) (len : t ≤ k) (hr : 1 ≤ r) :
    prefixCost q β (supportSize G) k t r ≤ exc (J G) - β - 8*(k:ℤ) ∨
    ∃ Z, (univ \ Z).card < t ∧ univ \ Z ⊆ highRows C G r ∧
      (∀ y ∈ liveSet G Z, -r < adaptiveScore C G Z y) ∧
      energy G univ - energy G Z ≤ exc (J G) - β - 8*(k:ℤ) + 8*((univ \ Z).card:ℤ) := by
  rcases tr.prefix h4 cap hb sz fl len (r := r) (by simp) with short | paid
  · obtain ⟨Z,l,tail,eq,lt,sub,low⟩ := short
    simp at eq
    have := (tail.floors h4 hb fl).2
    rw [energy_root]
    exact Or.inr ⟨Z,by omega,sub,low,by omega⟩
  obtain ⟨a,b,la,lb,ca,cb,price⟩ := paid
  rw [energy_root] at price
  rw [root_live] at ca cb
  change q+k+11*a ≤ supportSize G at ca
  change q+k+(q-1)*b ≤ supportSize G at cb
  have ha : (a:ℤ) ≤ (min t ((supportSize G-(k+q))/11) : ℕ) := by omega
  have hb' : (b:ℤ) ≤ (min t ((supportSize G-(k+q))/(q-1)) : ℕ) := by
    apply Int.ofNat_le.mpr
    exact le_min lb ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega))
  left
  unfold prefixCost
  dsimp only
  linarith only [price,mul_le_mul_of_nonneg_left ha (show 0 ≤ r by omega),
    mul_le_mul_of_nonneg_left hb' (le_max_left 0 (r-(β-8)))]

#print axioms Trace.prefix_or
end
end Erdos151.Adaptive
