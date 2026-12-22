import Order67ThirteenHighTwelveNoPMixedLeafSets

/-! Probes at the three double centers bound contacts to all seven leaves. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem no_p_mixed_three_other_probe_low_cap
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)} {p l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hX : X ⊆ H) (hp : p ∈ X) (hB3 : (X.erase p).card = 3)
    (hProbes : ∀ q ∈ X.erase p, ∃ J : Finset (Fin 67), (X.erase q).biUnion (noPMixedLeaves G H) ⊆ J ∧
      bareContacts G J l ≤ 2)
    (hpL : 1 ≤ bareContacts G (noPMixedLeaves G H p) l) :
    bareContacts G (X.biUnion (noPMixedLeaves G H)) l ≤ 2 := by
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  let B := X.erase p
  let d := bareContacts G V l
  have hCol (q : Fin 67) (hq : q ∈ B) : d ≤ bareContacts G (L q) l + 2 := by
    obtain ⟨J,hSub,hCap⟩ := hProbes q hq
    have hLe := card_le_card (filter_subset_filter (Bare G l) hSub)
    change bareContacts G ((X.erase q).biUnion L) l ≤ bareContacts G J l at hLe
    have h := no_p_mixed_leaf_union_erase_contacts (l := l) ctx hH hAlpha hP hX (mem_of_mem_erase hq)
    change bareContacts G ((X.erase q).biUnion L) l + bareContacts G (L q) l = d at h
    omega
  have hS := sum_le_sum (s := B) (f := fun _ => d) hCol
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,show B.card = 3 from hB3] at hS
  have h := no_p_mixed_leaf_union_erase_contacts (l := l) ctx hH hAlpha hP hX hp
  rw [no_p_mixed_leaf_union_contacts ctx hH hAlpha hP ((erase_subset _ _).trans hX)] at h
  change (∑ q ∈ B, bareContacts G (L q) l) + bareContacts G (L p) l = d at h
  change 1 ≤ bareContacts G (L p) l at hpL
  change d ≤ 2
  omega

#print axioms no_p_mixed_three_other_probe_low_cap
end Erdos151.Order67
