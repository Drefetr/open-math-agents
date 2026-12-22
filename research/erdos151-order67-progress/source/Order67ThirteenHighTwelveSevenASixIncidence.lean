import Order67ThirteenHighTwelveAllNineProbeExclusive
import Order67ThirteenHighTwelveAllNineProbeUnion
import Order67ThirteenHighTwelveAllNineZeroLows
import Order67ThirteenHighTwelveRegularExclusiveRows

/-! High support bounds for the six-T family suffice to contradict the number of lows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
noncomputable def probeHighExcess (G : SimpleGraph (Fin 67)) (H S : Finset (Fin 67))
    (v : Fin 67) (r : ℕ) : ℕ :=
  ∑ q ∈ H \ S, (bareContacts G S q + (if q = v then r else 0) - 2)

open Classical in
noncomputable def probeOtherShortage (G : SimpleGraph (Fin 67)) (D S : Finset (Fin 67))
    (v : Fin 67) : ℕ :=
  ∑ q ∈ (D \ S).filter (fun q => q ≠ v ∧ ¬ Bare G v q), (2 - bareContacts G S q)

open Classical in
theorem AllNineProbe.highExcess_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67} {n t r floor : ℕ}
    (P : AllNineProbe G H v n t r floor) :
    floor + probeHighExcess G H P.high v r ≤ 5 * n + 4 * t := by
  have h := sum_le_sum (s := H \ P.high)
    (f := fun q => bareContacts G P.high q + (if q = v then r else 0) - 2)
    (g := fun q => bareContacts G P.high q + bareContacts G P.low q - 2)
    (fun q _ => by
      apply Nat.sub_le_sub_right
      apply Nat.add_le_add_left
      by_cases hq : q = v
      · simpa [hq] using P.retained_le
      · simp [hq])
  exact (Nat.add_le_add_left h _).trans P.budget

open Classical in
theorem rank_twelve_all_nine_seven_a_six_t_of_high_support_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hA7 : (H.filter (fun x => spokes G H x = 7)).card = 7)
    (hT6 : (H.filter (fun x => spokes G H x = 6)).card = 6)
    (hWidth : ∀ S ⊆ H, G.IsIndepSet S → S.card ≤ 6)
    (hADef : ∀ v ∈ H, spokes G H v = 7 →
      ∀ S ⊆ H, G.IsIndepSet S → S.card = 6 → v ∉ S →
        H.filter (Bare G v) ⊆ S → (∑ x ∈ S, (7 - spokes G H x)) ≤ 2 →
        (∀ q ∈ H \ S, bareContacts G S q ≤ 2) → (∑ x ∈ S, (7 - spokes G H x)) = 2)
    (hTBudget : ∀ v ∈ H, spokes G H v = 6 →
      ∀ (S : Finset (Fin 67)) (n t r floor : ℕ), S ⊆ H → G.IsIndepSet S → S.card = t → v ∉ S →
        ((n,t,r,floor) = (10,5,5,63) ∧ 3 ≤ bareContacts G S v ∨
         (n,t,r,floor) = (11,6,4,74) ∧ 3 ≤ bareContacts G S v ∨
         (n,t,r,floor) = (11,6,5,74) ∧ 2 ≤ bareContacts G S v ∨
         (n,t,r,floor) = (11,7,4,74) ∧ 3 ≤ bareContacts G S v) →
        floor + probeHighExcess G H S v r ≤ 5 * n + 4 * t →
        5 ≤ r ∧ 5 * n + 4 * t + probeOtherShortage G (H.filter (fun x => spokes G H x = 6)) S v ≤
          floor + probeHighExcess G H S v r + 4) :
    False := by
  let A := H.filter (fun x => spokes G H x = 7)
  let T := H.filter (fun x => spokes G H x = 6)
  change A.card = 7 at hA7
  change T.card = 6 at hT6
  have hAH : A ⊆ H := filter_subset _ _
  have hTH : T ⊆ H := filter_subset _ _
  have hARows (v : Fin 67) (hv : v ∈ A) :
      ∃ R : Finset (Fin 67), R ⊆ lows H ∧ R ⊆ TwelveHighUpper.exclusiveLows G H v ∧ 5 ≤ R.card := by
    obtain ⟨hvH,hv7⟩ := mem_filter.mp hv
    obtain ⟨P,hKeep,hDef,hCols⟩ := rank_twelve_all_nine_seven_spoke_incidence_probe ctx hH hAlpha hSp hB hvH hv7
    have hI : G.IsIndepSet P.high := P.independent.mono (by intro x hx; exact Or.inl hx)
    exact rank_twelve_all_nine_probe_deficit_two_exclusive hH hSp hB hvH P
      (hADef v hvH hv7 P.high P.high_subset hI P.width_eq P.omitted hKeep hDef hCols) hCols
  have hTRows (v : Fin 67) (hv : v ∈ T) : ∃ R ⊆ lows H, 5 ≤ R.card ∧
      (∀ l ∈ R, Bare G v l) ∧ (∑ l ∈ R, (bareContacts G T l - 1)) ≤ 4 := by
    obtain ⟨hvH,hv6⟩ := mem_filter.mp hv
    have hGet {n t r floor : ℕ} (P : AllNineProbe G H v n t r floor)
        (hShape : ((n,t,r,floor) = (10,5,5,63) ∧ 3 ≤ bareContacts G P.high v ∨
          (n,t,r,floor) = (11,6,4,74) ∧ 3 ≤ bareContacts G P.high v ∨
          (n,t,r,floor) = (11,6,5,74) ∧ 2 ≤ bareContacts G P.high v ∨
          (n,t,r,floor) = (11,7,4,74) ∧ 3 ≤ bareContacts G P.high v)) :
        ∃ R ⊆ lows H, 5 ≤ R.card ∧ (∀ l ∈ R, Bare G v l) ∧
          (∑ l ∈ R, (bareContacts G T l - 1)) ≤ 4 := by
      let R := P.low.filter (Bare G v)
      have hI : G.IsIndepSet P.high := P.independent.mono (by intro x hx; exact Or.inl hx)
      obtain ⟨hr, hCap⟩ := hTBudget v hvH hv6 P.high n t r floor
        P.high_subset hI P.width_eq P.omitted hShape P.highExcess_bound
      change 5 * n + 4 * t + probeOtherShortage G T P.high v ≤
        floor + probeHighExcess G H P.high v r + 4 at hCap
      have hc := P.retained_offcenter_incidence_bound hTH hv
      change (∑ l ∈ R, (bareContacts G T l - 1)) + probeHighExcess G H P.high v r + floor ≤
        5 * n + 4 * t + probeOtherShortage G T P.high v at hc
      exact ⟨R, (filter_subset _ _).trans P.low_subset, hr.trans P.retained_le,
        fun l hl => (mem_filter.mp hl).2, by omega⟩
    rcases rank_twelve_all_nine_six_spoke_incidence_probe ctx hH hAlpha hSp hB hvH hv6 with
      ⟨P,hp⟩ | ⟨P,hp⟩ | ⟨P,hp⟩ | ⟨P,hp⟩
    · exact hGet P (Or.inl ⟨rfl,hp⟩)
    · exact hGet P (Or.inr (Or.inl ⟨rfl,hp⟩))
    · exact hGet P (Or.inr (Or.inr (Or.inl ⟨rfl,hp⟩)))
    · exact hGet P (Or.inr (Or.inr (Or.inr ⟨rfl,hp⟩)))
  obtain ⟨E,hE,hE35,hEA⟩ := exclusive_low_rows_incidence hAH hARows
  obtain ⟨Z,hZ,hZ4,hZero⟩ := rank_twelve_all_nine_zero_lows ctx hH hAlpha hSp hB hWidth
  let R (v : Fin 67) := if hv : v ∈ T then Classical.choose (hTRows v hv) else ∅
  have hR (v : Fin 67) (hv : v ∈ T) : R v ⊆ lows H ∧ 5 ≤ (R v).card ∧
      (∀ l ∈ R v, Bare G v l) ∧ (∑ l ∈ R v, (bareContacts G T l - 1)) ≤ 4 := by
    simpa only [R, dif_pos hv] using Classical.choose_spec (hTRows v hv)
  let U := T.biUnion R
  have hU : U ⊆ lows H := fun l hl => by
    obtain ⟨v, hv, hlv⟩ := mem_biUnion.mp hl
    exact (hR v hv).1 hlv
  have hU18 : 18 ≤ U.card := by
    have hu := retained_rows_union_bound (fun v hv => (hR v hv).2.2.1)
      (fun v hv => (hR v hv).2.1) (fun v hv => (hR v hv).2.2.2)
    change 2 * (5 * T.card) ≤ 2 * U.card + 4 * T.card at hu
    omega
  have hEU : Disjoint E U := disjoint_left.mpr fun l he hu => by
    obtain ⟨t, ht, hlt⟩ := mem_biUnion.mp hu
    obtain ⟨a, ha⟩ := card_pos.mp (hEA l he)
    obtain ⟨haA, hla⟩ := mem_filter.mp ha
    have hne : a ≠ t := by
      have ha7 := (mem_filter.mp haA).2
      have ht6 := (mem_filter.mp ht).2
      exact fun h => by rw [h] at ha7; omega
    have hs : ({a,t} : Finset _) ⊆ H.filter (Bare G l) := insert_subset (mem_filter.mpr ⟨hAH haA,hla⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hTH ht,flipBare ((hR t ht).2.2.1 l hlt)⟩))
    have hh := card_le_card hs
    rw [card_pair hne] at hh
    change 2 ≤ bareContacts G H l at hh
    have h1 := (mem_filter.mp (hE he)).2
    omega
  have hEZ : Disjoint E Z := disjoint_left.mpr fun l he hz => by
    have h1 := (mem_filter.mp (hE he)).2
    have h0 := hZero l hz
    omega
  have hUZ : Disjoint U Z := disjoint_left.mpr fun l hu hz => by
    obtain ⟨t, ht, hlt⟩ := mem_biUnion.mp hu
    have hp : 0 < bareContacts G H l := card_pos.mpr
      ⟨t, mem_filter.mpr ⟨hTH ht, flipBare ((hR t ht).2.2.1 l hlt)⟩⟩
    have h0 := hZero l hz
    omega
  have hc := card_le_card (union_subset (union_subset (hE.trans (filter_subset _ _)) hU) hZ)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hEZ,hUZ⟩), card_union_of_disjoint hEU] at hc
  have h54 : (lows H).card = 54 := by simp [lows, card_sdiff_of_subset (subset_univ H), hH]
  omega

#print axioms rank_twelve_all_nine_seven_a_six_t_of_high_support_bounds
end Erdos151.Order67.RankTwelveCrossing
