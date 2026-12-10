import Order67ThirteenHighTwelveElevenFourHubsNonbare

/-! Three (11,4) hubs exceed the local row excess budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_no_three_eleven_four_hubs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hwH : w ∈ H) (hwu : w ≠ u) (hwv : w ≠ v) (hw11 : bareDegree G w = 11) (hw4 : spokes G H w = 4) : False := by
  let B := bareRow G u
  let U := B ∩ H
  let Z := ((H.erase u).erase v).erase w
  have huv := rank_twelve_eleven_four_hubs_nonbare c hH hAlpha hSpokes huH hu11 hu4 hvH hvu hv11 hv4
  have huw := rank_twelve_eleven_four_hubs_nonbare c hH hAlpha hSpokes huH hu11 hu4 hwH hwu hw11 hw4
  have hvw := rank_twelve_eleven_four_hubs_nonbare c hH hAlpha hSpokes hvH hv11 hv4 hwH hwv hw11 hw4
  have hSym : ∀ a b : Fin 67, Bare G a b → Bare G b a := by
    intro a b hab
    exact ⟨ hab.1.symm, fun ⟨ z, hbz, haz ⟩ => hab.2 ⟨ z, haz, hbz ⟩ ⟩
  have huB : u ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hvB : v ∉ B := fun hx => huv (mem_filter.mp hx).2
  have hwB : w ∉ B := fun hx => huw (mem_filter.mp hx).2
  have hZ10 : Z.card = 10 := by
    change (((H.erase u).erase v).erase w).card = 10
    rw [card_erase_of_mem (mem_erase.mpr ⟨ hwv, mem_erase.mpr ⟨ hwu, hwH ⟩ ⟩),
      card_erase_of_mem (mem_erase.mpr ⟨ hvu, hvH ⟩), card_erase_of_mem huH, hH]
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hUsub : U ⊆ Z := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxB := (mem_inter.mp hx).1
    have hxu : x ≠ u := fun he => huB (he ▸ hxB)
    have hxv : x ≠ v := fun he => hvB (he ▸ hxB)
    have hxw : x ≠ w := fun he => hwB (he ▸ hxB)
    exact mem_erase.mpr ⟨ hxw, mem_erase.mpr ⟨ hxv, mem_erase.mpr ⟨ hxu, hxH ⟩ ⟩ ⟩
  have hShared : ∀ r ∈ ({v,w} : Finset (Fin 67)), 4 ≤ bareContacts G B r := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    have hrH : r ∈ H := by rcases hr with rfl | rfl <;> assumption
    have hr11 : bareDegree G r = 11 := by rcases hr with rfl | rfl <;> assumption
    have hr4 : spokes G H r = 4 := by rcases hr with rfl | rfl <;> assumption
    let V := bareRow G r ∩ H
    have hV7 : V.card = 7 := by
      have hc := (bare_row_cut (G := G) (H := H) r).1
      change V.card + spokes G H r = bareDegree G r at hc
      omega
    have hVsub : V ⊆ Z := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hrx := (mem_filter.mp (mem_inter.mp hx).1).2
      have hxu : x ≠ u := by
        intro he
        subst x
        rcases hr with rfl | rfl
        · exact huv (hSym _ _ hrx)
        · exact huw (hSym _ _ hrx)
      have hxv : x ≠ v := by
        intro he
        subst x
        rcases hr with rfl | rfl
        · exact hrx.1.ne rfl
        · exact hvw (hSym _ _ hrx)
      have hxw : x ≠ w := by
        intro he
        subst x
        rcases hr with rfl | rfl
        · exact hvw hrx
        · exact hrx.1.ne rfl
      exact mem_erase.mpr ⟨ hxw, mem_erase.mpr ⟨ hxv, mem_erase.mpr ⟨ hxu, hxH ⟩ ⟩ ⟩
    have hUnionsub : U ∪ V ⊆ Z := union_subset hUsub hVsub
    have hUnionCap := card_le_card hUnionsub
    have hUnion := card_union_add_card_inter U V
    have hInter : 4 ≤ (U ∩ V).card := by omega
    have hSub : U ∩ V ⊆ B.filter (Bare G r) := by
      intro x hx
      exact mem_filter.mpr ⟨ (mem_inter.mp (mem_inter.mp hx).1).1,
        (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).2).1).2 ⟩
    have hh := card_le_card hSub
    change (U ∩ V).card ≤ bareContacts G B r at hh
    omega
  have hvContact := hShared v (by simp)
  have hwContact := hShared w (by simp)
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hAll : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have he : B.filter (Bare G u) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB11]
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({u,v,w} : Finset (Fin 67))) (t := univ \ B)
    (f := fun x => bareContacts G B x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hvu.symm, hwu.symm, hwv.symm] at hEx
  have hBudget := rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4
  have hDelta := hBudget.1
  change (∑ x ∈ U, (7 - spokes G H x)) ≤ 3 at hDelta
  have hRawBound := rank_twelve_no_eight_raw_deficit_bound c hH hAlpha hSpokes (I := B)
  change (∑ x ∈ B, bareDegree G x) ≤ 5 * B.card + 4 * U.card +
    (∑ x ∈ U, (7 - spokes G H x)) at hRawBound
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hLocal := rank_twelve_eleven_four_bare_row_local c hH hAlpha hSpokes huH hu11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  omega

#print axioms rank_twelve_no_three_eleven_four_hubs
end Erdos151.Order67
