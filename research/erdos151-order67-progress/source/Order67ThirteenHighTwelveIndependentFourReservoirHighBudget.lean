import Order67ThirteenHighTwelveIndependentFourBareMissClique

/-! An independent low four charges high contacts against the reservoir size. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H D T : Finset (Fin 67)}

theorem independent_four_reservoir_high_contact_budget
    (hFour : G.CliqueFree 4) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hDsub : D ⊆ lows H) (hSafe : ∀ V ⊆ D, Safe G V → V.card ≤ 5)
    (hTsub : T ⊆ D) (hTind : G.IsIndepSet T) (hTcard : T.card = 4) :
    D.card + (∑ x ∈ T, bareContacts G H x) ≤ 27 := by
  let O := D \ T
  let F := O.filter fun x => bareContacts G T x = 0
  let C := O.filter fun x => 0 < bareContacts G T x
  have hFC := independent_four_bare_miss_is_clique hSafe hTsub hTind hTcard
  have hF : F.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨A,hA,hAcard⟩ := exists_subset_card_eq (show 4 ≤ F.card by omega)
    have hClique : G.IsNClique 4 A := ⟨hFC.subset (coe_subset.mpr hA),hAcard⟩
    exact hFour _ hClique
  have hFsub : F ⊆ O := filter_subset _ _
  have hEq : O \ F = C := by
    ext x
    simp only [C,F,mem_sdiff,mem_filter]
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      have hn : bareContacts G T x ≠ 0 := fun hz => hx.2 ⟨hx.1,hz⟩
      omega
    · intro hx
      exact ⟨hx.1,fun hf => by have hh := hf.2; omega⟩
  have hPart := card_sdiff_add_card_eq_card hFsub
  rw [hEq] at hPart
  have hDO := card_sdiff_add_card_eq_card hTsub
  change O.card + T.card = D.card at hDO
  have hCsum : C.card ≤ ∑ x ∈ O, bareContacts G T x := by
    have hh := sum_le_sum (s := C) (f := fun _ => 1) (fun x hx => (mem_filter.mp hx).2)
    simp only [sum_const,smul_eq_mul,mul_one] at hh
    exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hOsub : O ⊆ lows H := sdiff_subset.trans hDsub
  have hPoint (x : Fin 67) (hx : x ∈ T) : bareContacts G O x + bareContacts G H x ≤ 5 := by
    have hOx : bareContacts G O x ≤ bareContacts G (lows H) x :=
      card_le_card (filter_subset_filter _ hOsub)
    have hp := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) x
    simp only [univ_inter] at hp
    change bareContacts G (lows H) x + bareContacts G H x = bareDegree G x at hp
    have hxLow := hDsub (hTsub hx)
    have hxOut : x ∉ H := (mem_sdiff.mp hxLow).2
    have hh := hLow x hxOut
    omega
  have hSum := sum_le_sum hPoint
  rw [sum_add_distrib] at hSum
  have hTotal : (∑ x ∈ T, bareContacts G O x) + (∑ x ∈ T, bareContacts G H x) ≤ 20 := by
    simpa [hTcard] using hSum
  have hCross : (∑ x ∈ O, bareContacts G T x) = ∑ x ∈ T, bareContacts G O x :=
    sum_bareContacts_comm O T
  rw [hCross] at hCsum
  omega

#print axioms independent_four_reservoir_high_contact_budget
end Erdos151.Order67.AfterIsolation
