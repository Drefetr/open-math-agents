import Order67ThirteenHighTwelveNoEightAllNineAProbe
import Order67ThirteenHighThirteenQEmpty

/-! Without six-spoke highs, a small non-A set would contain a triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare neighbor_mem_of_full_contacts)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem bare_triangle_free_small_set_no_min_degree_two {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}
    (hSize : R.card ≤ 3) (hSome : R.Nonempty) (hMin : ∀ v ∈ R, 2 ≤ bareContacts G R v) : False := by
  obtain ⟨v, hv⟩ := hSome
  let X := R.filter (Bare G v)
  have hX : 2 ≤ X.card := hMin v hv
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card from by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (X.erase x).card from by rw [card_erase_of_mem hx]; omega)
  obtain ⟨hyx, hyX⟩ := mem_erase.mp hy
  obtain ⟨hxR, hvx⟩ := mem_filter.mp hx
  obtain ⟨hyR, hvy⟩ := mem_filter.mp hyX
  have hNo : ¬ Bare G x y := fun h => h.2 ⟨v, hvx.1, hvy.1⟩
  have hs : R.filter (Bare G x) ⊆ (R.erase x).erase y := by
    intro z hz
    obtain ⟨hzR, hxz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun he => hNo (he ▸ hxz), mem_erase.mpr ⟨hxz.1.ne.symm, hzR⟩⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyR⟩), card_erase_of_mem hxR] at hc
  change bareContacts G R x ≤ R.card - 1 - 1 at hc
  have hx2 := hMin x hxR
  omega

open Classical in
theorem rank_twelve_no_eight_all_nine_no_six_small_exterior_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hNoSix : ∀ v ∈ H, spokes G H v ≠ 6)
    (hA9 : 9 ≤ (H.filter (fun v => spokes G H v = 7)).card) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  let R := H \ A
  have hAH : A ⊆ H := filter_subset _ _
  have hA11 := rank_twelve_no_eight_all_nine_at_most_eleven_a ctx hH hAlpha hSp hB
  change A.card ≤ 11 at hA11
  change 9 ≤ A.card at hA9
  have hR : 2 ≤ R.card ∧ R.card ≤ 4 := by
    have hc := card_sdiff_of_subset hAH
    change R.card = H.card - A.card at hc
    omega
  have hCut (p : Fin 67) (hp : p ∈ H) : bareContacts G H p + spokes G H p = 9 := by
    have h := (bare_row_cut (G := G) (H := H) p).1
    rwa [(bare_row_cut (G := G) (H := H) p).2, hB p hp] at h
  have hAadj (p : Fin 67) (hp : p ∈ R) : ∃ a ∈ A, Bare G p a := by
    obtain ⟨hpH, hpA⟩ := mem_sdiff.mp hp
    have h5 : spokes G H p ≤ 5 := by
      have hn7 : spokes G H p ≠ 7 := fun h => hpA (mem_filter.mpr ⟨hpH, h⟩)
      have hn6 := hNoSix p hpH
      have hs := hSp p hpH
      omega
    have hp4 := hCut p hpH
    by_contra! h
    have hs : H.filter (Bare G p) ⊆ R.erase p := by
      intro v hv
      obtain ⟨hvH, hpv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨hpv.1.ne.symm, mem_sdiff.mpr ⟨hvH, fun hvA => h v hvA hpv⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hp] at hc
    change bareContacts G H p ≤ R.card - 1 at hc
    omega
  have hR5 (p : Fin 67) (hp : p ∈ R) : spokes G H p = 5 := by
    obtain ⟨a, ha, hpa⟩ := hAadj p hp
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hSH, _, _, _, hKeep, _, hType, _⟩ :=
      rank_twelve_no_eight_all_nine_a_probe_without_six ctx hH hAlpha hSp hB hNoSix haH ha7
    obtain ⟨hpH, hpA⟩ := mem_sdiff.mp hp
    exact hType p (mem_sdiff.mpr ⟨hKeep (mem_filter.mpr ⟨hpH, flipBare hpa⟩), hpA⟩)
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < R.card from by omega)
  obtain ⟨a, ha, hpa⟩ := hAadj p hp
  obtain ⟨haH, ha7⟩ := mem_filter.mp ha
  obtain ⟨S, hSH, _, _, _, hKeep, hOne, _, hCols⟩ :=
    rank_twelve_no_eight_all_nine_a_probe_without_six ctx hH hAlpha hSp hB hNoSix haH ha7
  obtain ⟨hpH, hpA⟩ := mem_sdiff.mp hp
  have hpS : p ∈ S := hKeep (mem_filter.mpr ⟨hpH, flipBare hpa⟩)
  have hpSA : p ∈ S \ A := mem_sdiff.mpr ⟨hpS, hpA⟩
  have hEq : S \ A = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpSA) (by simpa using hOne)).symm
  have hRSub : R.erase p ⊆ H \ S := by
    intro v hv
    obtain ⟨hvp, hvR⟩ := mem_erase.mp hv
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hvR
    exact mem_sdiff.mpr ⟨hvH, fun hvS => hvp (mem_singleton.mp (hEq ▸ mem_sdiff.mpr ⟨hvS, hvA⟩))⟩
  have hCols := hCols ⟨p, hpSA⟩
  have hNoAEdge (v : Fin 67) (hv : v ∈ H \ S) (u : Fin 67) (hu : u ∈ A \ S) : ¬ Bare G v u := by
    obtain ⟨huA, huS⟩ := mem_sdiff.mp hu
    have huH := hAH huA
    have h2 := hCols u (mem_sdiff.mpr ⟨huH, huS⟩)
    have h9 := hCut u huH
    have h7 := (mem_filter.mp huA).2
    intro hvu
    have hvS := neighbor_mem_of_full_contacts hSH (by omega : bareContacts G H u ≤ bareContacts G S u)
      (mem_sdiff.mp hv).1 (flipBare hvu)
    exact (mem_sdiff.mp hv).2 hvS
  have hMin (v : Fin 67) (hv : v ∈ R.erase p) : 2 ≤ bareContacts G (R.erase p) v := by
    have hvO := hRSub hv
    have h5 := hR5 v (mem_of_mem_erase hv)
    have h9 := hCut v (mem_sdiff.mp hvO).1
    have h2 := hCols v hvO
    have he := bareContacts_union_disjoint (G := G)
      (show Disjoint S (H \ S) from disjoint_left.mpr fun z hz hz' => (mem_sdiff.mp hz').2 hz) v
    rw [union_sdiff_of_subset hSH] at he
    have hs : (H \ S).filter (Bare G v) ⊆ (R.erase p).filter (Bare G v) := by
      intro z hz
      obtain ⟨hzO, hvz⟩ := mem_filter.mp hz
      obtain ⟨hzH, hzS⟩ := mem_sdiff.mp hzO
      have hzp : z ≠ p := fun e => hzS (e ▸ hpS)
      have hzA : z ∉ A := fun h => hNoAEdge v hvO z (mem_sdiff.mpr ⟨h, hzS⟩) hvz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzp, mem_sdiff.mpr ⟨hzH, hzA⟩⟩, hvz⟩
    have hc := card_le_card hs
    change bareContacts G (H \ S) v ≤ bareContacts G (R.erase p) v at hc
    omega
  have hSize : (R.erase p).card ≤ 3 := by rw [card_erase_of_mem hp]; omega
  have hSome : (R.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  exact bare_triangle_free_small_set_no_min_degree_two hSize hSome hMin

#print axioms rank_twelve_no_eight_all_nine_no_six_small_exterior_impossible
end Erdos151.Order67
