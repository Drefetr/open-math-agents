import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Tight rooted budgets identify the other high columns and private lows. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint

open Finset SimpleGraph
open ElevenHighThirteen (effective)
open RankTwelveCrossing (flipBare)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem rooted_saturation (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J)
    (hTight : e.floor + e.retainedLow x + e.deficit = 5 * e.J.card + 26 + e.markCount)
    (hRaw : e.raw ≤ e.floor + (e.totalContacts x - 2)) :
    (∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) ∧
    (∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) := by
  let O := H \ e.J
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hBal := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H,
    ← sum_erase_add O (bareContacts G (e.J \ H)) hxO] at hBal
  change effective G e.J + ((∑ y ∈ O.erase x, e.retainedLow y) + e.retainedLow x) +
    _ + e.lowExcess + (∑ y ∈ O, (2 - e.totalContacts y)) + e.deficit = _ at hBal
  have hF := e.floor_le ctx
  have hLowZero : (∑ y ∈ O.erase x, e.retainedLow y) = 0 := by omega
  have hShortZero : (∑ y ∈ O, (2 - e.totalContacts y)) = 0 := by omega
  have hyLow (y : Fin 67) (hy : y ∈ O.erase x) : e.retainedLow y = 0 := by
    have h := single_le_sum (s := O.erase x) (f := e.retainedLow) (fun _ _ => Nat.zero_le _) hy
    omega
  have hyOrd (y : Fin 67) (hy : y ∈ O.erase x) : 2 ≤ e.totalContacts y := by
    have h := single_le_sum (s := O) (f := fun a => 2 - e.totalContacts a)
      (fun _ _ => Nat.zero_le _) (mem_erase.mp hy).2
    omega
  have hJRaw := bareDegree_sum_eq_effective_add_excess e.independent
  change e.raw = effective G e.J + (∑ y ∈ univ \ e.J, (e.totalContacts y - 2)) at hJRaw
  have hxOut : x ∈ univ \ e.J := mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
  rw [← sum_erase_add _ (fun y => e.totalContacts y - 2) hxOut] at hJRaw
  have hExZero : (∑ y ∈ (univ \ e.J).erase x, (e.totalContacts y - 2)) = 0 := by omega
  constructor
  · intro y hy
    have hyO : y ∈ O.erase x := hy
    have hyRest : y ∈ (univ \ e.J).erase x := by
      obtain ⟨hne,hym⟩ := mem_erase.mp hyO
      exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hym).2⟩⟩
    have hUp := single_le_sum (s := (univ \ e.J).erase x) (f := fun a => e.totalContacts a - 2)
      (fun _ _ => Nat.zero_le _) hyRest
    have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) y
    change e.retainedLow y + bareContacts G (e.J ∩ H) y = e.totalContacts y at hPart
    have h0 := hyLow y hyO
    have h2 := hyOrd y hyO
    omega
  · intro l hl y hy hly
    by_contra hne
    have hyJ : y ∉ e.J := fun hyJ => e.independent (mem_sdiff.mp hl).1 hyJ hly.1.ne hly.1
    have hyO : y ∈ O.erase x := mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hy,hyJ⟩⟩
    have hHit : 0 < e.retainedLow y := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,flipBare hly⟩⟩
    have h0 := hyLow y hyO
    omega

#print axioms rooted_saturation

end Erdos151.Order67.LocalEndpoint.Endpoint
