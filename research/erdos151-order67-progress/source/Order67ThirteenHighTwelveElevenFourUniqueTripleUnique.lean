import Order67ThirteenHighTwelveElevenFourUniqueTripleGeometry

/-! The rich independent external triple is unique. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_external_triple_unique
    {G : SimpleGraph (Fin 67)} {H T K : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hTind : G.IsIndepSet T)
    (hTsub : T ⊆ (H \ bareRow G u).erase u) (hTsum : 28 ≤ ∑ x ∈ T, bareDegree G x)
    (hK3 : K.card = 3) (hKind : G.IsIndepSet K)
    (hKsub : K ⊆ (H \ bareRow G u).erase u) (hKsum : 28 ≤ ∑ x ∈ K, bareDegree G x) : T = K := by
  obtain ⟨ q, hqT, hq10, hq5, hq3, hTgrades ⟩ :=
    rank_twelve_eleven_four_unique_hub_external_triple_profile c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hTind hTsub hTsum
  obtain ⟨ r, hrK, hr10, hr5, hr3, hKgrades ⟩ :=
    rank_twelve_eleven_four_unique_hub_external_triple_profile c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hK3 hKind hKsub hKsum
  have he : q = r := rank_twelve_eleven_four_unique_hub_external_three_old_unique c hH hAlpha hSpokes
    huH hu11 hu4 hUnique (hTsub hqT) (hKsub hrK) (by omega) (by omega)
  subst r
  have hTgeom := rank_twelve_eleven_four_unique_hub_external_triple_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hTind hTsub hqT hq10
  have hKgeom := rank_twelve_eleven_four_unique_hub_external_triple_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hK3 hKind hKsub hrK hr10
  have hd : ((H \ bareRow G u).erase u) \ T = ((H \ bareRow G u).erase u) \ K := hTgeom.symm.trans hKgeom
  ext x
  have hx := congrArg (fun Z : Finset (Fin 67) => x ∈ Z) hd
  by_cases ht : x ∈ T
  · have hw := hTsub ht
    simp [mem_sdiff, hw, ht] at hx
    exact ⟨ fun _ => hx, fun _ => ht ⟩
  · by_cases hk : x ∈ K
    · have hw := hKsub hk
      simp [mem_sdiff, hw, hk, ht] at hx
    · simp [ht, hk]

#print axioms rank_twelve_eleven_four_unique_hub_external_triple_unique
end Erdos151.Order67
