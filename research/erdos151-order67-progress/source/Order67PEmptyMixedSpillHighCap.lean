import Order67PEmptyEightMixedLeafTerminal

/-! A mixed leaf terminal with low excess cannot oversaturate any unmarked high. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem mixed_local_twelve_positive_remaining_excess_bounds_high_crossings
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (h12 : J.card = 12)
    (huJ : u ∉ J) (hv : v ∈ J ∩ H) (huv : Bare G u v)
    (hRetain : 5 ≤ bareContacts G (J \ H) u)
    (hRaw : (∑ x ∈ J, bareDegree G x) ≤ 89)
    (hRem : 0 < bareRemainingExcess G H J u) :
    ∀ y ∈ (H \ J).erase u, bareContacts G (J ∩ H) y ≤ 2 := by
  intro y hy
  let e (x : Fin 67) := bareContacts G J x - 2
  let E (x : Fin 67) := bareContacts G (J ∩ H) x - 2
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
  change _ = effective G J + ∑ x ∈ univ \ J, e x at hRawEq
  have hPart := sum_erase_add (univ \ J) e (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  change (∑ x ∈ (univ \ J).erase u, e x) + (bareContacts G J u - 2) = _ at hPart
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  have hHigh : 1 ≤ bareContacts G (J ∩ H) u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
  have hPoint := single_le_sum (s := (H \ J).erase u) (f := E) (fun _ _ => Nat.zero_le _) hy
  change bareContacts G (J ∩ H) y - 2 ≤ _ at hPoint
  unfold bareRemainingExcess at hRem
  change 0 < (∑ x ∈ (univ \ J).erase u, e x) - ∑ x ∈ (H \ J).erase u, E x at hRem
  omega

#print axioms mixed_local_twelve_positive_remaining_excess_bounds_high_crossings

end Erdos151.Order67.ThirteenHighThirteen
