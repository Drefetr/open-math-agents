import Order67ThirteenHighElevenZeroSixSpokeShortages
import Order67ThirteenHighElevenZeroSixSpokeNoNineSixProfile

/-! The six- and seven-high maximum eleven profiles saturate all high columns. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_maximum_dominates_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    ∀ w ∈ H \ I, 2 ≤ bareContacts G (I ∩ H) w := by
  let S := I ∩ H
  let d := ∑ x ∈ S, (6 - spokes G H x)
  let Y := S.filter (fun x => bareDegree G x = 9)
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have h := rank_eleven_six_spoke_unmarked_shortages c hSp hI
  change effective G I + S.card + d + (∑ x ∈ H \ I, (2 - bareContacts G S x)) ≤ _ at h
  have hProfiles := (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI hI11).2
  have hSat : 7 ≤ S.card + d := by
    rcases hProfiles with ⟨h6,hY1,_⟩ | ⟨h7,_⟩
    · change S.card = 6 at h6
      change Y.card = 1 at hY1
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
      obtain ⟨hxS,hx9⟩ := mem_filter.mp hx
      have hS5 := hNo x (mem_inter.mp hxS).2 hx9
      have hD := single_le_sum (s := S) (f := fun x => 6 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
      change 6 - spokes G H x ≤ d at hD
      omega
    · change S.card = 7 at h7
      omega
  intro w hw
  have hOne := single_le_sum (s := H \ I) (f := fun x => 2 - bareContacts G S x) (fun _ _ => Nat.zero_le _) hw
  change 2 ≤ bareContacts G S w
  omega

#print axioms rank_eleven_six_spoke_no_nine_six_maximum_dominates_highs
end Erdos151.Order67
