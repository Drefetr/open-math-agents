import Order67ThirteenHighTwelveEightTenIsolateTerminal

/-! The selected high anchors of an isolate terminal give exactly two contacts to every omitted high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)
open RankTwelveCrossing (sum_outside_contacts)

open Classical in
theorem rank_twelve_eight_ten_isolate_columns
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (hH : H.card = 13) (hv : v ∈ eightTenHighs G H)
    (hIsol : bareContacts G (eightTenHighs G H) v = 0)
    (hJ : G.IsIndepSet J) (hJ6 : (J ∩ H).card = 6)
    (hEx : (J ∩ H) \ eightTenHighs G H = (H \ eightTenHighs G H).filter (Bare G v))
    (hRet : bareContacts G (J \ H) v = 6)
    (hGrade : (∑ x ∈ J ∩ H, bareDegree G x) = 60)
    (hSp : (∑ x ∈ J ∩ H, spokes G H x) = 46)
    (hOff : ∀ w ≠ v, bareContacts G J w ≤ 2) :
    ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2 := by
  let P := eightTenHighs G H
  let S := J ∩ H
  let O := H \ J
  have hP : P ⊆ H := filter_subset _ _
  have hvH := hP hv
  obtain ⟨_,hv8,hv10⟩ := mem_filter.mp hv
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ O := mem_sdiff.mpr ⟨hvH,hvJ⟩
  have hDHigh (x : Fin 67) : bareContacts G H x + spokes G H x = bareDegree G x := by
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hHighSum : (∑ x ∈ S, bareContacts G H x) = 14 := by
    have h : (∑ x ∈ S, (bareContacts G H x + spokes G H x)) = ∑ x ∈ S, bareDegree G x :=
      sum_congr rfl (fun x _ => hDHigh x)
    rw [sum_add_distrib] at h
    change (∑ x ∈ S, bareDegree G x) = 60 at hGrade
    change (∑ x ∈ S, spokes G H x) = 46 at hSp
    rw [hGrade,hSp] at h
    omega
  have hR : ((H \ P).filter (Bare G v)).card = 2 := by
    have hPart := bareContacts_partition (G := G) (I := H) (H := P) v
    rw [inter_eq_right.mpr hP] at hPart
    change bareContacts G (H \ P) v = 2
    change bareContacts G P v = 0 at hIsol
    have h := hDHigh v
    omega
  have hvS : bareContacts G S v = 2 := by
    have hSub : (H \ P).filter (Bare G v) ⊆ S.filter (Bare G v) := by
      intro x hx
      have hS : x ∈ S \ P := hEx.symm ▸ hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp hS).1,(mem_filter.mp hx).2⟩
    have hLo := card_le_card hSub
    have hHi := card_le_card (filter_subset_filter (Bare G v) (show S ⊆ H from inter_subset_right))
    change bareContacts G S v ≤ bareContacts G H v at hHi
    change _ ≤ bareContacts G S v at hLo
    have h := hDHigh v
    omega
  have hCap (w : Fin 67) (hw : w ∈ O) : bareContacts G S w ≤ 2 := by
    by_cases hz : w = v
    · simpa [hz] using hvS.le
    · exact (card_le_card (filter_subset_filter (Bare G w) (show S ⊆ J from inter_subset_left))).trans (hOff w hz)
  have hO7 : O.card = 7 := by
    have h := card_sdiff_add_card_inter H J
    rw [inter_comm,hJ6,hH] at h
    change O.card + 6 = 13 at h
    omega
  have hCross : (∑ x ∈ O, bareContacts G S x) = 14 := by
    have he : O = H \ S := by ext x; simp [O,S]
    have hI : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
    rw [he,sum_outside_contacts (H := H) hI,hHighSum]
  intro w hw
  have hW := hCap w hw
  have hRest := sum_le_sum (s := O.erase w) (f := bareContacts G S) (g := fun _ => (2 : ℕ))
    (fun x hx => hCap x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,hO7] at hRest
  have hSum := sum_erase_add O (bareContacts G S) hw
  rw [hCross] at hSum
  change bareContacts G S w = 2
  omega

#print axioms rank_twelve_eight_ten_isolate_columns
end Erdos151.Order67
