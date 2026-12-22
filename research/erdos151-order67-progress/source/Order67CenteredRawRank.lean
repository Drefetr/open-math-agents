import Order67SoleIsolateDegreeSixRows
import Order67ZeroMarkGlobalRank

/-! The centered high cut turns a raw terminal budget into a cardinality request. -/
namespace Erdos151.Order67

open Finset

def centeredSpokeDeficit (L : DegreeSixLabel) (S : Finset (Fin 14)) : Nat :=
  ∑ i ∈ S, (7 - L.spokes i)

/-- The center contributes its full crossing count once. Every other
omitted high contributes two, plus excess and minus shortage. -/
theorem centered_high_cut_identity (L : DegreeSixLabel) (x : Fin 14) (S : Finset (Fin 14))
    (hSymm : ∀ i j, j ∈ L.neighbors i ↔ i ∈ L.neighbors j)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i)
    (hCenter : x ∉ S) (hSpokes : ∀ i ∈ S, L.spokes i ≤ 7) :
    (∑ i ∈ S, L.grade i) + centeredSpokeDeficit L S + L.shortage x S =
      5 * S.card + 26 + L.crossings x S + L.excess x S := by
  classical
  let O := (univ \ S).erase x
  let cross := fun j : Fin 14 => L.crossings j S
  have hx : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hCenter⟩
  have hPositive : 0 < (univ \ S).card := card_pos.mpr ⟨x, hx⟩
  have hSize : (univ \ S).card + S.card = 14 := by
    simpa using card_sdiff_add_card_inter (univ : Finset (Fin 14)) S
  have hErase : O.card = (univ \ S).card - 1 := card_erase_of_mem hx
  have hOff : O.card + S.card = 13 := by omega
  have hCut : (∑ i ∈ S, (L.neighbors i).card) = (∑ j ∈ O, cross j) + cross x := by
    have hAll : (∑ i ∈ S, (L.neighbors i).card) = ∑ j ∈ univ \ S, cross j := by
      simpa only [cross, DegreeSixLabel.crossings, inter_comm] using
        zero_mark_global_high_cut L.neighbors S hSymm hInd
    exact hAll.trans (sum_erase_add (univ \ S) cross hx).symm
  have hBalance : (∑ j ∈ O, cross j) + L.shortage x S = 2 * O.card + L.excess x S := by
    change (∑ j ∈ O, cross j) + (∑ j ∈ O, (2 - cross j)) = 2 * O.card + ∑ j ∈ O, (cross j - 2)
    rw [← sum_add_distrib, show 2 * O.card = ∑ _ ∈ O, (2 : Nat) by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by omega
  have hSpokeSum : (∑ i ∈ S, L.spokes i) + centeredSpokeDeficit L S = 7 * S.card := by
    unfold centeredSpokeDeficit
    rw [← sum_add_distrib, show 7 * S.card = ∑ _ ∈ S, (7 : Nat) by simp [Nat.mul_comm]]
    exact sum_congr rfl fun i hi => by have := hSpokes i hi; omega
  have hGrade : (∑ i ∈ S, L.grade i) = (∑ i ∈ S, (L.neighbors i).card) + ∑ i ∈ S, L.spokes i :=
    sum_add_distrib
  change (∑ i ∈ S, L.grade i) + centeredSpokeDeficit L S + L.shortage x S =
    5 * S.card + 26 + cross x + L.excess x S
  omega

/-- For an independent high support the centered raw inequality is exactly
a bound on selected deficits and off-center shortages. -/
theorem centered_raw_rank_iff_budget (L : DegreeSixLabel) (x : Fin 14) (S : Finset (Fin 14))
    (hSymm : ∀ i j, j ∈ L.neighbors i ↔ i ∈ L.neighbors j)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i)
    (hCenter : x ∉ S) (hSpokes : ∀ i ∈ S, L.spokes i ≤ 7)
    {order floor : Nat} (hWidth : S.card ≤ order) :
    floor + L.excess x S ≤ 5 * (order - S.card) + (∑ i ∈ S, L.grade i) ↔
      floor + centeredSpokeDeficit L S + L.shortage x S ≤ 5 * order + 26 + L.crossings x S := by
  have hCut := centered_high_cut_identity L x S hSymm hInd hCenter hSpokes
  omega

end Erdos151.Order67
