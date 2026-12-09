import Order67ThirteenHighTenNineSixSpoke

/-!
# Thirteen highs at independence ten: the `(6,9)` successor high bare-sum bound

The `(6,9)` successor `K` is a maximum ten-set with five selected highs and five
selected lows, omitting the centre and retaining five low bare spokes.  The local
ten floor `63` and the excess `>= 3` at the centre force

`∑_{K∩H} bareDegree >= 41`

(the five highs carry the bare sum after the five lows contribute at most 25).
This is the first quantitative ingredient of the `(6,9)` equality profile.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private swap_two ordinaryContacts)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The five highs of a `(6,9)` successor carry bare sum at least 41. -/
theorem thirteen_ten_six_spoke_high_bare_sum_ge
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hvK : v ∉ K) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v) :
    41 ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
  classical
  have hLocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  -- excess at the centre
  have hContactsK : 5 ≤ bareContacts G K v := by
    have hsub : (K \ H).filter (Bare G v) ⊆ K.filter (Bare G v) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    exact hKeep.trans (card_le_card hsub)
  have hCharge := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvK⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ a ∈ K, bareDegree G a) =
    (∑ x ∈ univ \ K, min (bareContacts G K x) 2) +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
  have hEx : 3 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by omega
  have hBge : 66 ≤ ∑ a ∈ K, bareDegree G a := by omega
  -- split off the five lows
  have hSplit : (∑ a ∈ K, bareDegree G a) =
      (∑ a ∈ K \ H, bareDegree G a) + ∑ a ∈ K ∩ H, bareDegree G a := by
    have := sum_sdiff (f := fun a => bareDegree G a)
      (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at this
    exact this.symm
  have hLows5 : (K \ H).card = 5 := by
    have hpart := card_sdiff_add_card_inter K H
    omega
  have hLowSum : (∑ a ∈ K \ H, bareDegree G a) ≤ 25 := by
    have h := sum_le_sum (s := K \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    rw [sum_const, smul_eq_mul] at h
    rw [hLows5] at h
    norm_num at h
    exact h
  omega

#print axioms thirteen_ten_six_spoke_high_bare_sum_ge

end

end Erdos151.Order67.ElevenHighThirteen
