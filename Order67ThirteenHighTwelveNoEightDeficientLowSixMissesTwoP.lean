import Order67ThirteenHighTwelveNoEightNineATwoPDeficientAContacts

/-! A low-grade six-spoke exterior high misses both P highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem deficient_low_six_misses_two_p
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {p r x : Fin 67}
    (hAsub : A ⊆ H) (hpH : p ∈ H) (hrH : r ∈ H) (hpr : p ≠ r)
    (hpA : p ∉ A) (hrA : r ∉ A)
    (hx8 : bareDegree G x ≤ 8) (hx6 : spokes G H x = 6)
    (hA1 : 1 ≤ (A.filter (Bare G x)).card)
    (hAp : ¬ Bare G x p → 2 ≤ (A.filter (Bare G x)).card)
    (hAr : ¬ Bare G x r → 2 ≤ (A.filter (Bare G x)).card) :
    ¬ Bare G x p ∧ ¬ Bare G x r := by
  let N := A.filter (Bare G x)
  let T := H.filter (Bare G x)
  have hT2 : T.card ≤ 2 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : T.card = (bareRow G x ∩ H).card := by
      unfold T bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hNsub : N ⊆ T := filter_subset_filter _ hAsub
  have hpN : p ∉ N := by intro h; exact hpA (mem_filter.mp h).1
  have hrN : r ∉ N := by intro h; exact hrA (mem_filter.mp h).1
  have hOne (u : Fin 67) (huH : u ∈ H) (huN : u ∉ N) (hxu : Bare G x u) :
      N.card + 1 ≤ T.card := by
    have hs : insert u N ⊆ T := insert_subset (mem_filter.mpr ⟨huH,hxu⟩) hNsub
    have hc := card_le_card hs
    rw [card_insert_of_notMem huN] at hc
    omega
  have hTwo (hxp : Bare G x p) (hxr : Bare G x r) : N.card + 2 ≤ T.card := by
    have hpNr : p ∉ insert r N := by simp [hpr, hpN]
    have hs : insert p (insert r N) ⊆ T :=
      insert_subset (mem_filter.mpr ⟨hpH,hxp⟩) (insert_subset (mem_filter.mpr ⟨hrH,hxr⟩) hNsub)
    have hc := card_le_card hs
    rw [card_insert_of_notMem hpNr, card_insert_of_notMem hrN] at hc
    omega
  change 1 ≤ N.card at hA1
  have hAp' : ¬ Bare G x p → 2 ≤ N.card := hAp
  have hAr' : ¬ Bare G x r → 2 ≤ N.card := hAr
  constructor
  . intro hxp
    by_cases hxr : Bare G x r
    . have hh := hTwo hxp hxr; omega
    . have hh := hOne p hpH hpN hxp; have hl := hAr' hxr; omega
  . intro hxr
    by_cases hxp : Bare G x p
    . have hh := hTwo hxp hxr; omega
    . have hh := hOne r hrH hrN hxr; have hl := hAp' hxp; omega

#print axioms deficient_low_six_misses_two_p
end Erdos151.Order67
