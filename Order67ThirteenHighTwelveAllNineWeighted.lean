import Order67ThirteenHighTwelveAllNineLowWeights
import Order67ThirteenHighTwelveAllNineLowRows
import Order67ThirteenHighTwelveAllNineZeroByA
import Order67ThirteenHighTwelveSevenAExterior
import Order67ThirteenHighTwelveNoEightNoTenAllNine

/-!
Draft caller for the all-nine branch at independence twelve.
It uses the original ambient graph throughout. No shape list is an input.
-/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)}

private theorem weighted_split (hAH : A ⊆ H) (v : Fin 67) :
    bareContacts G (H \ A) v + bareContacts G A v = bareContacts G H v := by
  have h := bareContacts_partition (G := G) (I := H) (H := A) v
  rw [inter_eq_right.mpr hAH] at h
  exact h

/-- A bare degree-two row at every A and an independent X inside A
force at least 4|X| - 2|A| bare edges from A to its exterior. -/
theorem weighted_a_crossing {X : Finset (Fin 67)} {δ : Fin 67 → ℕ}
    (hAH : A ⊆ H) (hTwo : ∀ v ∈ A, bareContacts G H v = 2)
    (hKeep : ∀ v ∈ A, bareContacts G (H \ A) v ≤ δ v)
    (hXA : X ⊆ A) (hI : G.IsIndepSet X) :
    4*X.card ≤ 2*A.card + ∑ v ∈ A, δ v := by
  have hXH := hXA.trans hAH
  have hCount := sum_outside_contacts (H := A) hI
  have hRest := sum_le_sum (s := A \ X) (f := bareContacts G X) (g := fun _ => 2)
    (fun v hv => (show bareContacts G X v ≤ bareContacts G H v from
      card_le_card (filter_subset_filter _ hXH)).trans (hTwo v (mem_sdiff.mp hv).1).le)
  rw [hCount, sum_const, smul_eq_mul, card_sdiff_of_subset hXA] at hRest
  have hEach (v : Fin 67) (hv : v ∈ X) : 2 ≤ δ v + bareContacts G A v := by
    have h := weighted_split (G := G) hAH v
    have hk := hKeep v (hXA hv)
    have ht := hTwo v (hXA hv)
    omega
  have hs := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, sum_add_distrib] at hs
  have hMon := sum_le_sum_of_subset_of_nonneg (f := δ) hXA (fun _ _ _ => Nat.zero_le _)
  have hCard := card_le_card hXA
  omega

theorem rank_twelve_all_nine_weighted_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    {b : Fin 67} (hb : b ∈ H) (hb7 : spokes G H b = 7) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  let T := H \ A
  have hAH : A ⊆ H := filter_subset _ _
  have hTH : T ⊆ H := sdiff_subset
  have hSize : A.card + T.card = 13 := by
    dsimp only [T]
    rw [card_sdiff_of_subset hAH]
    have h := card_le_card hAH
    omega
  obtain ⟨hCases,hSix⟩ := rank_twelve_no_eight_all_nine_exterior_six ctx hH hAlpha hSp hB hb hb7
  change A.card = 7 ∨ A.card = 9 at hCases
  change ∀ v ∈ T, spokes G H v = 6 at hSix
  have hTwo (v : Fin 67) (hv : v ∈ A) : bareContacts G H v = 2 := by
    have h := all_nine_bare_degree_cut hB (hAH hv)
    have hv7 : spokes G H v = 7 := (mem_filter.mp hv).2
    omega
  have hThree (v : Fin 67) (hv : v ∈ T) : bareContacts G H v = 3 := by
    have h := all_nine_bare_degree_cut hB (hTH hv)
    have hv6 := hSix v hv
    omega
  have hAR (v : Fin 67) (hv : v ∈ A) :
      ∃ R : Finset (Fin 67), ∃ δ : ℕ, R ⊆ lows H ∧ (∀ l ∈ R, Bare G v l) ∧
        bareContacts G T v ≤ δ ∧
        90 + 5 * bareContacts G T v + 10 * δ +
          15 * (∑ l ∈ R, (bareContacts G H l - 1)) ≤ 24 * R.card ∧
        (δ = 0 → ∃ X ⊆ A, G.IsIndepSet X ∧ X.card = 6) := by
    obtain ⟨R,hr,he,δ,hk,hs,hz⟩ := all_nine_weighted_a_row
      (A := A) (T := T) ctx hH hAlpha hSp hB rfl rfl hSix hv
    exact ⟨R,δ,hr,he,hk,hs,hz⟩
  have hTR (v : Fin 67) (hv : v ∈ T) :=
    all_nine_weighted_t_row (A := A) (T := T) ctx hH hAlpha hSp hB rfl rfl hSix hv
  choose! R δ hRA using hAR
  choose! Q hQT using hTR
  have hRL (v : Fin 67) (hv : v ∈ A) := (hRA v hv).1
  have hRB (v : Fin 67) (hv : v ∈ A) := (hRA v hv).2.1
  have hKeep (v : Fin 67) (hv : v ∈ A) := (hRA v hv).2.2.1
  have hScoreA (v : Fin 67) (hv : v ∈ A) := (hRA v hv).2.2.2.1
  have hZero (v : Fin 67) (hv : v ∈ A) := (hRA v hv).2.2.2.2
  have hQL (v : Fin 67) (hv : v ∈ T) := (hQT v hv).1
  have hQB (v : Fin 67) (hv : v ∈ T) := (hQT v hv).2.1
  have hScoreT (v : Fin 67) (hv : v ∈ T) := (hQT v hv).2.2
  obtain ⟨X,hXA,hXI,Z,hZ,hZX,hZeroZ⟩ := rank_twelve_all_nine_zero_by_A ctx hH hAlpha hSp hB
  let U := lows H \ Z
  have hU : U.card ≤ 44 + X.card := by
    have h54 : (lows H).card = 54 := by simp [lows, card_sdiff_of_subset (subset_univ H), hH]
    dsimp only [U]
    rw [card_sdiff_of_subset hZ]
    omega
  have hu {v l : Fin 67} (hv : v ∈ H) (hl : l ∈ lows H) (he : Bare G v l) : l ∈ U := by
    have hp : 0 < bareContacts G H l :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, flipBare he⟩⟩
    exact mem_sdiff.mpr ⟨hl, fun hz => (Nat.ne_of_gt hp) (hZeroZ l hz)⟩
  have hR (v : Fin 67) (hv : v ∈ A) : R v ⊆ U :=
    fun l hl => hu (hAH hv) (hRL v hv hl) (hRB v hv l hl)
  have hQ (v : Fin 67) (hv : v ∈ T) : Q v ⊆ U :=
    fun l hl => hu (hTH hv) (hQL v hv hl) (hQB v hv l hl)
  have hm (l : Fin 67) (_ : l ∈ U) :
      (A.filter fun v => l ∈ R v).card + (T.filter fun v => l ∈ Q v).card ≤ bareContacts G H l := by
    have ha : (A.filter fun v => l ∈ R v).card ≤ bareContacts G A l :=
      card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,
        flipBare (hRB v (mem_filter.mp hv).1 l (mem_filter.mp hv).2)⟩
    have ht : (T.filter fun v => l ∈ Q v).card ≤ bareContacts G T l :=
      card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,
        flipBare (hQB v (mem_filter.mp hv).1 l (mem_filter.mp hv).2)⟩
    have he : bareContacts G T l + bareContacts G A l = bareContacts G H l :=
      weighted_split hAH l
    omega
  have hd (l : Fin 67) (hl : l ∈ U) : bareContacts G H l ≤ 5 := by
    have hLow := ctx.lowGrade l (mem_sdiff.mp (mem_sdiff.mp hl).1).2
    exact (show bareContacts G H l ≤ bareDegree G l from
      card_le_card (filter_subset_filter _ (subset_univ H))).trans hLow
  have hPool := LowUnion.priced_rows hR hQ hm hd
  have htSum : (∑ v ∈ A, bareContacts G T v) + (∑ v ∈ T, bareContacts G T v) =
      3 * T.card := by
    change (∑ v ∈ A, bareContacts G T v) + (∑ v ∈ H \ A, bareContacts G T v) = _
    rw [Nat.add_comm, sum_sdiff hAH, sum_bareContacts_comm,
      sum_congr rfl hThree, sum_const, smul_eq_mul, Nat.mul_comm]
  have hdSum : (∑ l ∈ U, bareContacts G H l) = 7 * A.card + 6 * T.card := by
    have hz := sum_sdiff (f := bareContacts G H) hZ
    rw [sum_eq_zero hZeroZ, add_zero, sum_bareContacts_comm (lows H) H] at hz
    have hPart := sum_sdiff (f := spokes G H) hAH
    have hSeven (v : Fin 67) (hv : v ∈ A) : spokes G H v = 7 := (mem_filter.mp hv).2
    change (∑ l ∈ U, bareContacts G H l) = ∑ v ∈ H, spokes G H v at hz
    rw [hz, ← hPart, sum_congr rfl hSeven, sum_congr rfl hSix, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul]
    change T.card * 6 + A.card * 7 = _
    omega
  rw [hdSum] at hPool
  have ha := sum_le_sum hScoreA
  have ht := sum_le_sum hScoreT
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at ha ht
  rw [Nat.mul_comm A.card 90] at ha
  rw [Nat.mul_comm T.card 30] at ht
  have hCut := weighted_a_crossing (δ := δ) hAH hTwo hKeep hXA hXI
  have hC6 (hD : (∑ v ∈ A, δ v) < A.card) : 24 ≤ 2*A.card + ∑ v ∈ A, δ v := by
    by_cases h : ∃ v ∈ A, δ v = 0
    · obtain ⟨v,hv,he⟩ := h
      obtain ⟨Y,hy,hi,h6⟩ := hZero v hv he
      have hh := weighted_a_crossing (δ := δ) hAH hTwo hKeep hy hi
      rw [h6] at hh
      exact hh
    · have he (v : Fin 67) (hv : v ∈ A) : 1 ≤ δ v :=
        Nat.one_le_iff_ne_zero.mpr (fun hh => h ⟨v,hv,hh⟩)
      have hs := sum_le_sum he
      rw [sum_const, smul_eq_mul, mul_one] at hs
      omega
  exact LowUnion.priced_contradiction hSize (by omega) hU hCut hC6 htSum ha ht hPool

theorem rank_twelve_no_eight_weighted_grade_ten_no_nine_seven
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) →
    (∃ p ∈ H, bareDegree G p = 10) ∧
    (∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7) := by
  intro H hSp
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hNo14,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  rcases rank_twelve_no_eight_original_all_grade_nine_or_grade_ten hG hHigh hNo14 hAlpha hSp with
    ⟨hB,b,hb,hb7⟩ | hTen
  · exact (rank_twelve_all_nine_weighted_impossible ctx hH hAlpha hSp hB hb hb7).elim
  · exact hTen

#print axioms weighted_a_crossing
#print axioms rank_twelve_all_nine_weighted_impossible
#print axioms rank_twelve_no_eight_weighted_grade_ten_no_nine_seven
end Erdos151.Order67
