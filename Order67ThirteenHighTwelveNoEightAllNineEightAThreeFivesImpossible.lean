import Order67ThirteenHighTwelveNoEightAllNineEightAThreeFives

/-! At eight seven-spoke highs, three five-spoke highs would form a bare triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_eight_a_three_fives_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card = 8)
    (hR3 : (H.filter (fun v => spokes G H v = 5)).card = 3) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  let T := H.filter (fun v => spokes G H v = 6)
  let R := H.filter (fun v => spokes G H v = 5)
  let D := H \ A
  let B := R.filter (fun v => 0 < bareContacts G A v)
  change A.card = 8 at hA8
  change R.card = 3 at hR3
  obtain ⟨hD, hTR, hCounts, _, _⟩ := rank_twelve_no_eight_all_nine_exterior_types ctx hH hAlpha hSp hB hA8.ge
  change D = T ∪ R at hD
  change Disjoint T R at hTR
  change A.card + T.card + R.card = 13 at hCounts
  have hT2 : T.card = 2 := by omega
  have hD5 : D.card = 5 := by rw [hD, card_union_of_disjoint hTR, hT2, hR3]
  have hBR : B ⊆ R := filter_subset _ _
  have hVD4 (v : Fin 67) (hv : v ∈ R) : bareContacts G H v = 4 := by
    obtain ⟨hvH, hv5⟩ := mem_filter.mp hv
    have h := all_nine_bare_degree_cut hB hvH
    omega
  have hInactive (v : Fin 67) (hv : v ∈ R) (hn : v ∉ B) : H.filter (Bare G v) = D.erase v := by
    have hvD : v ∈ D := hD.symm ▸ mem_union_right _ hv
    have hd (u : Fin 67) (hu : u ∈ A) : ¬ Bare G v u := by
      intro h
      exact hn (mem_filter.mpr ⟨hv, card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, h⟩⟩⟩)
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨huH, hvu⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨hvu.1.ne.symm, mem_sdiff.mpr ⟨huH, fun huA => hd u huA hvu⟩⟩
    · rw [card_erase_of_mem hvD, hD5]
      change 4 ≤ bareContacts G H v
      exact (hVD4 v hv).ge
  have hActive : 2 ≤ B.card := by
    by_contra! h
    have hc : 1 < (R \ B).card := by rw [card_sdiff_of_subset hBR, hR3]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hc
    obtain ⟨hpR, hpB⟩ := mem_sdiff.mp hp
    obtain ⟨hqR, hqB⟩ := mem_sdiff.mp hq
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card from by omega)
    have htD : t ∈ D := hD.symm ▸ mem_union_left _ ht
    have hqD : q ∈ D := hD.symm ▸ mem_union_right _ hqR
    have htp : t ≠ p := fun h => disjoint_left.mp hTR ht (h.symm ▸ hpR)
    have htq : t ≠ q := fun h => disjoint_left.mp hTR ht (h.symm ▸ hqR)
    have hpFull := hInactive p hpR hpB
    have hqFull := hInactive q hqR hqB
    have hpqB := (mem_filter.mp (hpFull.symm ▸ mem_erase.mpr ⟨hpq.symm, hqD⟩)).2
    have hpt := (mem_filter.mp (hpFull.symm ▸ mem_erase.mpr ⟨htp, htD⟩)).2
    have hqt := (mem_filter.mp (hqFull.symm ▸ mem_erase.mpr ⟨htq, htD⟩)).2
    exact hpqB.2 ⟨t, hpt.1.symm, hqt.1.symm⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < B.card from hActive)
  have hpR := hBR hp
  have hqR := hBR hq
  have hPairSub : ({p,q} : Finset _) ⊆ R := insert_subset hpR (singleton_subset_iff.mpr hqR)
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (R \ {p,q}).card from by
    rw [card_sdiff_of_subset hPairSub, hR3, card_pair hpq]
    decide)
  obtain ⟨hrR, hrOut⟩ := mem_sdiff.mp hr
  have hrp : r ≠ p := fun h => hrOut (h.symm ▸ mem_insert_self _ _)
  have hrq : r ≠ q := fun h => hrOut (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hRShape : R = {p,q,r} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hpR (insert_subset hqR (singleton_subset_iff.mpr hrR))
    · rw [card_insert_of_notMem (by simp [hpq, hrp.symm]), card_pair hrq.symm, hR3]
  have hGet {u v w : Fin 67} (hu : u ∈ B) (he : R = {u,v,w})
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
      Bare G v w ∧ bareContacts G T v = 1 ∧ bareContacts G T w = 1 := by
    obtain ⟨huR, huA⟩ := mem_filter.mp hu
    obtain ⟨a, ha⟩ := card_pos.mp huA
    obtain ⟨haA, hua⟩ := mem_filter.mp ha
    obtain ⟨haH, ha7⟩ := mem_filter.mp haA
    obtain ⟨S, hSH, hI, hS6, _, hKeep, hDef, hCols⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    have huS := hKeep (mem_filter.mpr ⟨(mem_filter.mp huR).1, flipBare hua⟩)
    exact eight_a_three_fives_omitted_pair hH hB hSp hD hT2 he huv huw hvw hSH hI hS6 huS hDef hCols
  obtain ⟨hqr, _, hr1⟩ := hGet hp hRShape hpq hrp.symm hrq.symm
  have hSwap : R = {q,p,r} := by rw [hRShape]; ext v; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨hpr, _, _⟩ := hGet hq hSwap hpq.symm hrq.symm hrp.symm
  have hrB : r ∈ B := by
    by_contra h
    have hf := hInactive r hrR h
    have hs : T ⊆ T.filter (Bare G r) := fun t ht => by
      have htr : t ≠ r := fun e => disjoint_left.mp hTR ht (e.symm ▸ hrR)
      have htD : t ∈ D := hD.symm ▸ mem_union_left _ ht
      exact mem_filter.mpr ⟨ht, (mem_filter.mp (hf.symm ▸ mem_erase.mpr ⟨htr, htD⟩)).2⟩
    have hc := card_le_card hs
    change T.card ≤ bareContacts G T r at hc
    omega
  have hSwap' : R = {r,p,q} := by rw [hRShape]; ext v; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨hpqB, _, _⟩ := hGet hrB hSwap' hrp hrq hpq
  exact hpqB.2 ⟨r, hpr.1.symm, hqr.1.symm⟩

#print axioms rank_twelve_no_eight_all_nine_eight_a_three_fives_impossible
end Erdos151.Order67
