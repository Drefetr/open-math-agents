import Order67ThirteenHighElevenUniqueSmallHubOldAProfile
/-! The independent exterior triple has exactly one ten-five high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_unique_small_hub_old_A_exterior_R
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (ha : a ∈ H.filter (Bare G p)) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    let W := H \ insert p (H.filter (Bare G p))
    ∃ q ∈ W, bareDegree G q = 10 ∧ spokes G H q = 5 ∧
      ∀ x ∈ W.erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let W := H \ insert p (H.filter (Bare G p))
  obtain ⟨_,hW3,hWind,hSum,hDef,hNoD⟩ :=
    rank_eleven_unique_small_hub_old_A_exterior_profile c hH hAlpha hpH hp11 hp2 hUnique ha ha9 ha7
  change W.card = 3 at hW3
  change 28 ≤ ∑ x ∈ W, bareDegree G x at hSum
  change (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 at hDef
  have hWGrade : ∀ x ∈ W, bareDegree G x ≤ 10 := by
    intro x hx
    have hxH := (mem_sdiff.mp hx).1
    have hxp : x ≠ p := fun he => (mem_sdiff.mp hx).2 (he ▸ mem_insert_self _ _)
    exact hUnique x hxH hxp
  have hExists : ∃ x ∈ W, bareDegree G x = 10 := by
    by_contra hn
    push_neg at hn
    have hh : (∑ x ∈ W, bareDegree G x) ≤ 9 * W.card := by
      have hh := sum_le_sum (s := W) (f := bareDegree G) (g := fun _ => 9) (by
        intro x hx
        have hb := hWGrade x hx
        have hne := hn x hx
        omega)
      simpa [Nat.mul_comm] using hh
    omega
  obtain ⟨q,hq,hq10⟩ := hExists
  have hqH := (mem_sdiff.mp hq).1
  have hqCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hqH hq10
  have hqNo := hNoD q hq hq10
  have hqTerm := single_le_sum (s := W) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hq
  have hq5 : spokes G H q = 5 := by omega
  have hOthersDef : (∑ x ∈ W.erase q, (7 - spokes G H x)) = 0 := by
    have hh := sum_erase_add (s := W) (f := fun x => 7 - spokes G H x) hq
    omega
  have hRestCard : (W.erase q).card = 2 := by rw [card_erase_of_mem hq,hW3]
  have hRest9 : ∀ x ∈ W.erase q, bareDegree G x = 9 := by
    intro x hx
    have hxDef := single_le_sum (s := W.erase q) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hxW := mem_of_mem_erase hx
    have hxH := (mem_sdiff.mp hxW).1
    have hb := hWGrade x hxW
    have h10cap := fun he => thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH he
    have hraw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
    have hle9 : bareDegree G x ≤ 9 := by
      by_contra hn
      have he : bareDegree G x = 10 := by omega
      have := h10cap he
      omega
    have hErase := sum_erase_add (s := W) (f := bareDegree G) hq
    have hRestCap : (∑ y ∈ (W.erase q).erase x, bareDegree G y) ≤ 9 * ((W.erase q).erase x).card := by
      have hh := sum_le_sum (s := (W.erase q).erase x) (f := bareDegree G) (g := fun _ => 9) (by
        intro y hy
        have hyrest := mem_of_mem_erase hy
        have hydef := single_le_sum (s := W.erase q) (f := fun z => 7 - spokes G H z)
          (fun _ _ => Nat.zero_le _) hyrest
        have hyW := mem_of_mem_erase hyrest
        have hyH := (mem_sdiff.mp hyW).1
        have hyb := hWGrade y hyW
        by_contra hn
        have he : bareDegree G y = 10 := by omega
        have hc := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hyH he
        omega)
      simpa [Nat.mul_comm] using hh
    have hOther := sum_erase_add (s := W.erase q) (f := bareDegree G) hx
    have hc : ((W.erase q).erase x).card = 1 := by rw [card_erase_of_mem hx,hRestCard]
    omega
  refine ⟨q,hq,hq10,hq5,?_⟩
  intro x hx
  have hxDef := single_le_sum (s := W.erase q) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hx
  have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hCap : spokes G H x ≤ 7 := by
    have h := c.spokesCap x hxH
    by_contra! hn
    have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,by omega⟩⟩
    omega
  exact ⟨hRest9 x hx, by omega⟩
#print axioms rank_eleven_unique_small_hub_old_A_exterior_R
end Erdos151.Order67
