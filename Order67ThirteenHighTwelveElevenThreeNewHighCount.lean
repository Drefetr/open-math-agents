import Order67ThirteenHighTwelveElevenThreeNoNewHigh

/-! New high anchors in a maximum successor of an (11,3) bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
/-- A maximum successor of the bare row of an (11,3) hub selects one or two
new highs, and every new high has seven low spokes. -/
theorem rank_twelve_eleven_three_successor_new_high_count
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    let N := (J ∩ H) \ bareRow G u
    1 ≤ N.card ∧ N.card ≤ 2 ∧ ∀ x ∈ N, spokes G H x = 7 := by
  let B := bareRow G u
  let N := (J ∩ H) \ B
  have hNot := rank_twelve_eleven_three_successor_selects_new_high c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hNpos : 1 ≤ N.card := by
    have hn : N.Nonempty := by
      by_contra hn
      have he : N = ∅ := not_nonempty_iff_eq_empty.mp hn
      apply hNot
      exact sdiff_eq_empty_iff_subset.mp he
    exact card_pos.mpr hn
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hAdded := (enlargement_chain_bounds hChain).2.2
  have hNsub : N ⊆ J \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hNcap := card_le_card hNsub
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  change 1 ≤ N.card ∧ N.card ≤ 2 ∧ ∀ x ∈ N, spokes G H x = 7
  refine ⟨hNpos, by omega, ?_⟩
  intro x hx
  exact hSat.2.2.2 x (mem_sdiff.mp hx).1

open Classical in
/-- If a maximum successor selects at most one new high, every omitted high
outside the hub row has a bare high contact from the eight retained old highs. -/
theorem rank_twelve_eleven_three_one_new_high_omitted_external_sees_old_high
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hwH : w ∈ H) (hwu : w ≠ u) (hwB : w ∉ bareRow G u) (hwJ : w ∉ J) :
    1 ≤ bareContacts G (bareRow G u ∩ H) w := by
  let B := bareRow G u
  let S := B ∩ H
  let N := (J ∩ H) \ B
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans hu11
  have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hKeep : S ⊆ J := hSat.2.1
  have hRet2 : bareContacts G (J \ H) u = 2 := hSat.2.2.1
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal hJ12
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨huH, huJ⟩)
  change effective G J + bareContacts G (J \ H) u + spokeDeficit G H J +
    markedShortage G H J u ≤ 5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
  have hDef : spokeDeficit G H J = (J ∩ H).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ J ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hJ12, hH, hDef] at hBudget
  have hShort0 : markedShortage G H J u = 0 := by omega
  have hAt := single_le_sum (s := (H \ J).erase u)
    (f := fun x => 2 - bareContacts G (J ∩ H) x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwJ⟩⟩)
  change 2 - bareContacts G (J ∩ H) w ≤ markedShortage G H J u at hAt
  have hTotal : 2 ≤ bareContacts G (J ∩ H) w := by omega
  have hOldEq : (J ∩ H) ∩ B = S := by
    ext x
    simp only [S, mem_inter]
    constructor
    · rintro ⟨⟨_, hxH⟩, hxB⟩
      exact ⟨hxB, hxH⟩
    · rintro ⟨hxB, hxH⟩
      have hxS : x ∈ S := mem_inter.mpr ⟨hxB, hxH⟩
      exact ⟨⟨hKeep hxS, hxH⟩, hxB⟩
  have hPart := bareContacts_partition (I := J ∩ H) (H := B) (G := G) w
  change bareContacts G N w + bareContacts G ((J ∩ H) ∩ B) w = bareContacts G (J ∩ H) w at hPart
  rw [hOldEq] at hPart
  have hNcap : bareContacts G N w ≤ 1 := by
    change (N.filter (Bare G w)).card ≤ 1
    have hc := card_le_card (filter_subset (Bare G w) N)
    change (N.filter (Bare G w)).card ≤ N.card at hc
    change N.card ≤ 1 at hNew
    omega
  change 1 ≤ bareContacts G S w
  omega

open Classical in
/-- With one new high, each omitted external high is a spoke of an old (9,7)
high and has at most one bare high contact inside the external set. -/
theorem rank_twelve_eleven_three_one_new_high_omitted_external_probe
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hwH : w ∈ H) (hwu : w ≠ u) (hwB : w ∉ bareRow G u) (hwJ : w ∉ J) :
    (∃ x ∈ bareRow G u ∩ H, Bare G w x ∧ bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      bareContacts G ((H \ bareRow G u).erase u) w ≤ 1 := by
  have hContacts := rank_twelve_eleven_three_one_new_high_omitted_external_sees_old_high c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hwH hwu hwB hwJ
  obtain ⟨x, hx⟩ := card_pos.mp (by change 0 < bareContacts G (bareRow G u ∩ H) w; omega)
  have hxBH := (mem_filter.mp hx).1
  have hwx := (mem_filter.mp hx).2
  have hxH := (mem_inter.mp hxBH).2
  have hux := (mem_filter.mp (mem_inter.mp hxBH).1).2
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hx7 := hSat.2.2.2 x (mem_inter.mpr ⟨hSat.2.1 hxBH, hxH⟩)
  have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
    huH hwH hwu hxH hx7 hux hwx
  have hxw : Bare G x w := ⟨hwx.1.symm, fun ⟨z, hxz, hwz⟩ => hwx.2 ⟨z, hwz, hxz⟩⟩
  have hExternal := rank_twelve_eleven_three_nine_seven_other_spoke_external_degree_le_one c hH hAlpha hSpokes
    huH hu11 hu3 hxH hux hx9 hx7 hwH hxw hwu
  exact ⟨⟨x, hxBH, hwx, hx9, hx7⟩, hExternal⟩

#print axioms rank_twelve_eleven_three_one_new_high_omitted_external_probe
#print axioms rank_twelve_eleven_three_one_new_high_omitted_external_sees_old_high
#print axioms rank_twelve_eleven_three_successor_new_high_count
end Erdos151.Order67
