import Order67ThirteenHighTwelveNoPMixedLeafSets

/-! Four double stars with saturated complementary probes admit at most two leaf contacts per low. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_four_double_star_low_cap
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)} {l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hX : X ⊆ H) (hX4 : X.card = 4)
    (hProbes : ∀ p ∈ X, ∃ J : Finset (Fin 67), (X.erase p).biUnion (noPMixedLeaves G H) ⊆ J ∧
      bareContacts G J l ≤ 2) : bareContacts G (X.biUnion (noPMixedLeaves G H)) l ≤ 2 := by
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  let d := bareContacts G V l
  have hPart (p : Fin 67) (hp : p ∈ X) : d = bareContacts G (L p) l + bareContacts G ((X.erase p).biUnion L) l := by
    rw [Nat.add_comm]
    exact (no_p_mixed_leaf_union_erase_contacts ctx hH hAlpha hP hX hp).symm
  have hCol (p : Fin 67) (hp : p ∈ X) : d ≤ bareContacts G (L p) l + 2 := by
    obtain ⟨J,hSub,hCap⟩ := hProbes p hp
    have hLo := card_le_card (filter_subset_filter (Bare G l) hSub)
    change bareContacts G ((X.erase p).biUnion L) l ≤ bareContacts G J l at hLo
    rw [hPart p hp]
    omega
  have hAdd : d = ∑ p ∈ X, bareContacts G (L p) l :=
    no_p_mixed_leaf_union_contacts ctx hH hAlpha hP hX
  have hSum := sum_le_sum (s := X) (f := fun _ => d) hCol
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hX4,← hAdd] at hSum
  change d ≤ 2
  omega

#print axioms rank_twelve_four_double_star_low_cap
end Erdos151.Order67
