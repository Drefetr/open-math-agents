import Order67ThirteenHighTwelveAllNineLowProbeBridge

/-!
Draft construction of the two families of retained rows, one row per high.
The graph probes supply lower bounds on retained lows and upper bounds
on their off-centre contacts. In the order-eleven T probe retaining five
lows the budget has enough slack to use the full degree bound directly.
-/

namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H A T : Finset (Fin 67)} {v : Fin 67}

private theorem selected_t_count_eq {S : Finset (Fin 67)}
    (hA : A = H.filter (fun x => spokes G H x = 7))
    (hT : T = H \ A) (hSix : ∀ x ∈ T, spokes G H x = 6) (hS : S ⊆ H) :
    (∑ x ∈ S, (7 - spokes G H x)) = (S ∩ T).card := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      7 - spokes G H x = if x ∈ T then 1 else 0 := by
    by_cases hxT : x ∈ T
    · rw [if_pos hxT, hSix x hxT]
    · have hxA : x ∈ A := by
        by_contra h
        apply hxT
        rw [hT]
        exact mem_sdiff.mpr ⟨hS hx, h⟩
      rw [hA] at hxA
      rw [if_neg hxT, (mem_filter.mp hxA).2]
  rw [sum_congr rfl hEach, ← sum_filter, sum_const, smul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter]

private theorem selected_t_contacts_le {S : Finset (Fin 67)}
    (hT : T = H \ A) (hKeep : H.filter (Bare G v) ⊆ S) :
    bareContacts G T v ≤ (S ∩ T).card := by
  change (T.filter (Bare G v)).card ≤ _
  apply card_le_card
  intro x hx
  obtain ⟨hxT,hvx⟩ := mem_filter.mp hx
  have hxH : x ∈ H := (mem_sdiff.mp (hT ▸ hxT : x ∈ H \ A)).1
  exact mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hxH, hvx⟩), hxT⟩

theorem all_nine_weighted_a_row
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hA : A = H.filter (fun x => spokes G H x = 7))
    (hT : T = H \ A) (hSix : ∀ x ∈ T, spokes G H x = 6) (hv : v ∈ A) :
    ∃ R ⊆ lows H, (∀ l ∈ R, Bare G v l) ∧
      ∃ δ : ℕ, bareContacts G T v ≤ δ ∧
        90 + 5 * bareContacts G T v + 10 * δ +
          15 * (∑ l ∈ R, (bareContacts G H l - 1)) ≤ 24 * R.card ∧
        (δ = 0 → ∃ X ⊆ A, G.IsIndepSet X ∧ X.card = 6) := by
  have hvA : v ∈ H.filter (fun x => spokes G H x = 7) := hA ▸ hv
  obtain ⟨hvH,hv7⟩ := mem_filter.mp hvA
  obtain ⟨P,hKeep,_,_⟩ := rank_twelve_all_nine_seven_spoke_incidence_probe
    ctx hH hAlpha hSp hB hvH hv7
  let R := P.low.filter (Bare G v)
  have hCard : 5 ≤ R.card := P.retained_le
  have hCost : (∑ l ∈ R, (bareContacts G H l - 1)) +
      (∑ x ∈ P.high, (7 - spokes G H x)) + 5 + 74 ≤ 26 + 5 * 11 :=
    P.weighted_row_cost hH hB hSp hvH
  rw [selected_t_count_eq hA hT hSix P.high_subset] at hCost
  have hSel := selected_t_contacts_le hT hKeep
  refine ⟨R, (filter_subset _ _).trans P.low_subset, fun l hl => (mem_filter.mp hl).2,
    (P.high ∩ T).card, hSel, by omega, ?_⟩
  intro hZero
  refine ⟨P.high, ?_, P.independent.mono (by intro x hx; exact Or.inl hx), P.width_eq⟩
  intro x hx
  by_contra hn
  have hxT : x ∈ T := by rw [hT]; exact mem_sdiff.mpr ⟨P.high_subset hx, hn⟩
  have hPos : 0 < (P.high ∩ T).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx,hxT⟩⟩
  omega

theorem all_nine_weighted_t_row
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hA : A = H.filter (fun x => spokes G H x = 7))
    (hT : T = H \ A) (hSix : ∀ x ∈ T, spokes G H x = 6) (hv : v ∈ T) :
    ∃ R ⊆ lows H, (∀ l ∈ R, Bare G v l) ∧
      30 + 5 * bareContacts G T v +
        5 * (∑ l ∈ R, (bareContacts G H l - 1)) ≤ 14 * R.card := by
  have hTH : T ⊆ H := by rw [hT]; exact sdiff_subset
  have hvH := hTH hv
  have hv6 := hSix v hv
  have hD : bareContacts G H v = 3 := by
    have hx := all_nine_bare_degree_cut hB hvH
    omega
  have hTV : bareContacts G T v ≤ 3 := by
    rw [← hD]
    exact card_le_card (filter_subset_filter _ hTH)
  have hRow {n s r F : ℕ} (P : AllNineProbe G H v n s r F)
      (hCases : (n = 10 ∧ r = 5 ∧ F = 63 ∧ 3 ≤ bareContacts G P.high v) ∨
        (n = 11 ∧ r = 4 ∧ F = 74 ∧ 3 ≤ bareContacts G P.high v) ∨
        (n = 11 ∧ r = 5 ∧ F = 74)) :
      ∃ R ⊆ lows H, (∀ l ∈ R, Bare G v l) ∧
        30 + 5 * bareContacts G T v +
          5 * (∑ l ∈ R, (bareContacts G H l - 1)) ≤ 14 * R.card := by
    let R := P.low.filter (Bare G v)
    have hCard : r ≤ R.card := P.retained_le
    have hCost : (∑ l ∈ R, (bareContacts G H l - 1)) +
        (∑ x ∈ P.high, (7 - spokes G H x)) + r + F ≤ 26 + 5 * n :=
      P.weighted_row_cost hH hB hSp hvH
    rw [selected_t_count_eq hA hT hSix P.high_subset] at hCost
    have hFull (hc : 3 ≤ bareContacts G P.high v) :
        bareContacts G T v ≤ (P.high ∩ T).card := by
      have he : P.high.filter (Bare G v) = H.filter (Bare G v) := by
        apply eq_of_subset_of_card_le (filter_subset_filter _ P.high_subset)
        change bareContacts G H v ≤ bareContacts G P.high v
        omega
      exact selected_t_contacts_le (G := G) (v := v) (S := P.high) hT
        (by rw [← he]; exact filter_subset _ _)
    refine ⟨R, (filter_subset _ _).trans P.low_subset, fun l hl => (mem_filter.mp hl).2, ?_⟩
    rcases hCases with ⟨hn,hr,hf,hc⟩ | ⟨hn,hr,hf,hc⟩ | ⟨hn,hr,hf⟩
    · have hSel := hFull hc
      omega
    · have hSel := hFull hc
      omega
    · omega
  rcases rank_twelve_all_nine_six_spoke_incidence_probe ctx hH hAlpha hSp hB hvH hv6 with
    ⟨P,hp⟩ | ⟨P,hp⟩ | ⟨P,_⟩ | ⟨P,hp⟩
  · exact hRow P (Or.inl ⟨rfl,rfl,rfl,hp⟩)
  · exact hRow P (Or.inr (Or.inl ⟨rfl,rfl,rfl,hp⟩))
  · exact hRow P (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  · exact hRow P (Or.inr (Or.inl ⟨rfl,rfl,rfl,hp⟩))

#print axioms all_nine_weighted_a_row
#print axioms all_nine_weighted_t_row

end Erdos151.Order67.RankTwelveCrossing
