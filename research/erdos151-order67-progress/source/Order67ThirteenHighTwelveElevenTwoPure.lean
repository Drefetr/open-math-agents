import Order67ThirteenHighTwelveElevenTwoNoD

/-! Purity of a rank-twelve (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A rank-twelve (11,2) high is pure. -/
theorem rank_twelve_eleven_two_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2) :
    ∀ z, G.Adj u z → Bare G u z := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hRet : bareContacts G (B \ H) u = 2 := by
    have he : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  intro z huz
  by_contra hzNot
  have hzB : z ∉ B := fun hz => hzNot (mem_filter.mp hz).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj z x := by
    intro x hx hzx
    exact (mem_filter.mp hx).2.2 ⟨z, huz.symm, hzx⟩
  let I := insert z B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI12 : I.card = 12 := by simp [I, hzB, hB11]
  have hRetI : 2 ≤ bareContacts G (I \ H) u := by
    have hs : B \ H ⊆ I \ H := fun x hx => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hc := card_le_card (filter_subset_filter (Bare G u) hs)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at hc
    omega
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI12, hH, hDef] at hBudget
  have hDelta0 : (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 0 := by omega
  have hShort0 : markedShortage G H I u = 0 := by omega
  have hSome : (W \ I).Nonempty := by
    by_contra hn
    have he : W \ I = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs : W ⊆ I := sdiff_eq_empty_iff_subset.mp he
    have hs' : W ⊆ {z} := by
      intro x hx
      have hxI := hs hx
      have hxB := (mem_sdiff.mp (mem_of_mem_erase hx)).2
      rcases mem_insert.mp hxI with rfl | hxB'
      · simp
      · exact (hxB hxB').elim
    have hc := card_le_card hs'
    simp at hc
    omega
  obtain ⟨w, hw⟩ := hSome
  have hwW := (mem_sdiff.mp hw).1
  have hwI := (mem_sdiff.mp hw).2
  have hwu : w ≠ u := ne_of_mem_erase hwW
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hContacts : bareContacts G (I ∩ H) w ≤ 1 := by
    have hs : (I ∩ H).filter (Bare G w) ⊆ {z} := by
      intro x hx
      have hxIH := (mem_filter.mp hx).1
      have hwx := (mem_filter.mp hx).2
      have hxI := (mem_inter.mp hxIH).1
      have hxH := (mem_inter.mp hxIH).2
      rcases mem_insert.mp hxI with hxz | hxB
      · simpa [hxz]
      · have hx7 : spokes G H x = 7 := by
          have ht := single_le_sum (s := I ∩ H) (f := fun y => 7 - spokes G H y)
            (fun _ _ => Nat.zero_le _) hxIH
          have hs := hSpokes x hxH
          omega
        have hux : Bare G u x := (mem_filter.mp hxB).2
        have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
          huH hwH hwu hxH hx7 hux hwx
        exact (rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes
          huH hu11 hu2 hxH hux hx9 hx7).elim
    have hc := card_le_card hs
    change ((I ∩ H).filter (Bare G w)).card ≤ 1 at hc
    exact hc
  have hOne := single_le_sum (s := (H \ I).erase u)
    (f := fun x => 2 - bareContacts G (I ∩ H) x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwI⟩⟩)
  change (2 - bareContacts G (I ∩ H) w) ≤ markedShortage G H I u at hOne
  omega

#print axioms rank_twelve_eleven_two_pure
end Erdos151.Order67
