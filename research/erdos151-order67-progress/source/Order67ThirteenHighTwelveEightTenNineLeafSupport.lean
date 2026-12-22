import Order67ThirteenHighTwelveEightTenNinePaths

/-! A nine-family leaf terminal selects its own middle vertex and all four other leaves. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_nine_leaf_support
    {G : SimpleGraph (Fin 67)} {H S J : Finset (Fin 67)} {v m : Fin 67}
    (hSP : S ⊆ eightTenHighs G H) (hS6 : S.card = 6)
    (hLeaf : ∀ x ∈ S, bareContacts G (eightTenHighs G H \ S) x = 1)
    (hMid : ∀ y ∈ eightTenHighs G H \ S, bareContacts G S y = 2)
    (hvS : v ∈ S) (hm : m ∈ eightTenHighs G H \ S) (hvm : Bare G v m)
    (hJ : G.IsIndepSet J) (hKeep : bareRow G v ∩ H ⊆ J)
    (hSel : 5 ≤ (J ∩ eightTenHighs G H).card) :
    J ∩ eightTenHighs G H = insert m (S \ S.filter (Bare G m)) := by
  let P := eightTenHighs G H
  let T := P \ S
  let U := J ∩ T
  let X := J ∩ S
  let Y := J ∩ P
  have hPH : P ⊆ H := filter_subset _ _
  have hmH := hPH (mem_sdiff.mp hm).1
  have hmJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvm⟩,hmH⟩)
  have hmU : m ∈ U := mem_inter.mpr ⟨hmJ,hm⟩
  have hJoin : X ∪ U = Y := by
    change (J ∩ S) ∪ (J ∩ (P \ S)) = J ∩ P
    rw [← inter_union_distrib_left,union_sdiff_of_subset hSP]
  have hDisj : Disjoint X U := disjoint_left.mpr fun x hx hu =>
    (mem_sdiff.mp (mem_inter.mp hu).2).2 (mem_inter.mp hx).2
  have hCard : X.card + U.card = Y.card := by rw [← card_union_of_disjoint hDisj,hJoin]
  have hCross (u : Fin 67) (hu : u ∈ U) : bareContacts G (S \ X) u = 2 := by
    have he : (S \ X).filter (Bare G u) = S.filter (Bare G u) := by
      ext x
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      · intro h
        obtain ⟨hxS,hux⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxS, fun hx => hJ (mem_inter.mp hu).1 (mem_inter.mp hx).1 hux.1.ne hux.1⟩,hux⟩
    exact (congrArg card he).trans (hMid u (mem_inter.mp hu).2)
  have hLo : (∑ u ∈ U, bareContacts G (S \ X) u) = U.card * 2 := by
    rw [show (∑ u ∈ U, bareContacts G (S \ X) u) = ∑ _u ∈ U, (2 : ℕ) from sum_congr rfl hCross,
      sum_const,smul_eq_mul]
  have hUp := sum_le_sum (s := S \ X) (f := bareContacts G U) (g := fun _ => (1 : ℕ)) (fun x hx =>
    (card_le_card (filter_subset_filter (Bare G x) (show U ⊆ T from inter_subset_right))).trans
      (hLeaf x (mem_sdiff.mp hx).1).le)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (show X ⊆ S from inter_subset_right),hS6] at hUp
  rw [sum_bareContacts_comm (S \ X) U,hLo] at hUp
  change 5 ≤ Y.card at hSel
  have hU1 : U.card = 1 := by have hh := card_pos.mpr ⟨m,hmU⟩; omega
  have hU : U = {m} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hmU)
    rw [hU1,card_singleton]
  have hX4 : X.card = 4 := by omega
  have hB : (S.filter (Bare G m)).card = 2 := hMid m hm
  have hSX : X ⊆ S \ S.filter (Bare G m) := fun x hx => by
    obtain ⟨hxJ,hxS⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxS,fun h => hJ hmJ hxJ (mem_filter.mp h).2.1.ne (mem_filter.mp h).2.1⟩
  have hX : X = S \ S.filter (Bare G m) := eq_of_subset_of_card_le hSX (by
    rw [card_sdiff_of_subset (filter_subset _ _),hS6,hB,hX4])
  change Y = _
  rw [← hJoin,hX,hU,union_comm,singleton_union]

#print axioms rank_twelve_eight_ten_nine_leaf_support
end Erdos151.Order67
