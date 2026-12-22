import Order67ThirteenHighTwelveSevenElevenTypes

/-! The degree saturation fixes each off-center high column of a seven-spoke degree-eleven terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (sum_outside_contacts)

open Classical in
theorem rank_twelve_seven_eleven_terminal_columns
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hS6 : (J ∩ H).card = 6)
    (hKeep : bareRow G v ∩ H ⊆ J) (hContacts : 10 ≤ bareContacts G J v)
    (hDef : spokeDeficit G H J = 2) (hRaw : (∑ x ∈ J, bareDegree G x) = 92) :
    ∀ q ∈ (H \ J).erase v, bareContacts G (J ∩ H) q = 2 := by
  let S := J ∩ H
  let P := eightTenHighs G H
  let Q := H.filter (fun x => bareDegree G x = 11 ∧ spokes G H x = 7)
  let O := (H \ J).erase v
  have hSInd : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
  obtain ⟨hTypes,hP4,hQ2⟩ := rank_twelve_seven_eleven_terminal_types ctx hH hAlpha hJ12 hS6 hDef hRaw
  change S ⊆ P ∪ Q at hTypes
  change (S ∩ P).card = 4 at hP4
  change (S ∩ Q).card = 2 at hQ2
  have hDHigh (x : Fin 67) : bareContacts G H x + spokes G H x = bareDegree G x := by
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hPSum : (∑ x ∈ S ∩ P, bareContacts G H x) = 8 := calc
    _ = ∑ _x ∈ S ∩ P, (2 : ℕ) := sum_congr rfl fun x hx => by
      obtain ⟨_,hc,hb⟩ := mem_filter.mp (mem_inter.mp hx).2
      have h := hDHigh x
      omega
    _ = _ := by simp [hP4]
  have hQSum : (∑ x ∈ S ∩ Q, bareContacts G H x) = 8 := calc
    _ = ∑ _x ∈ S ∩ Q, (4 : ℕ) := sum_congr rfl fun x hx => by
      obtain ⟨_,hb,hc⟩ := mem_filter.mp (mem_inter.mp hx).2
      have h := hDHigh x
      omega
    _ = _ := by simp [hQ2]
  have hDisj : Disjoint (S ∩ P) (S ∩ Q) := disjoint_left.mpr fun x hp hq => by
    have h10 := (mem_filter.mp (mem_inter.mp hp).2).2.2
    have h11 := (mem_filter.mp (mem_inter.mp hq).2).2.1
    omega
  have hSum : (∑ x ∈ S, bareContacts G H x) = 16 := by
    have he : (S ∩ P) ∪ (S ∩ Q) = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hTypes]
    rw [← he, sum_union hDisj,hPSum,hQSum]
  have hvJ : v ∉ J := by
    intro hv
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < bareContacts G J v by omega)
    obtain ⟨hwJ,hvw⟩ := mem_filter.mp hw
    exact hJ hv hwJ hvw.1.ne hvw.1
  have hvO : v ∈ H \ J := mem_sdiff.mpr ⟨hvH,hvJ⟩
  have hV4 : bareContacts G S v = 4 := by
    have h := hDHigh v
    have hS : S.filter (Bare G v) = H.filter (Bare G v) := by
      apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
      intro y hy
      obtain ⟨hyH,hvy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvy⟩,hyH⟩),hyH⟩,hvy⟩
    have he : bareContacts G S v = bareContacts G H v := congrArg card hS
    omega
  have hCross : (∑ x ∈ H \ J, bareContacts G S x) = 16 := by
    have he : H \ J = H \ S := by ext x; simp [S] <;> tauto
    rw [he,sum_outside_contacts (H := H) hSInd,hSum]
  have hOSum : (∑ x ∈ O, bareContacts G S x) = 12 := by
    have he := sum_erase_add (H \ J) (bareContacts G S) hvO
    change (∑ x ∈ O, bareContacts G S x) + _ = _ at he
    rw [hCross,hV4] at he
    omega
  have hO6 : O.card = 6 := by
    have hh := card_sdiff_add_card_inter H J
    rw [inter_comm,hS6,hH] at hh
    change ((H \ J).erase v).card = 6
    rw [card_erase_of_mem hvO]
    omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hR := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hR
  rw [hRaw] at hR
  have hLe (q : Fin 67) (hq : q ∈ O) : bareContacts G S q ≤ 2 := by
    obtain ⟨hne,hqO⟩ := mem_erase.mp hq
    have hSub : ({q,v} : Finset _) ⊆ univ \ J := insert_subset
      (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hqO).2⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩))
    have he := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2) hSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hne]),sum_singleton] at he
    have h := card_le_card (filter_subset_filter (Bare G q) (show S ⊆ J from inter_subset_left))
    change bareContacts G S q ≤ bareContacts G J q at h
    omega
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S O
  have h0 : (∑ x ∈ O, (bareContacts G S x - 2)) = 0 := sum_eq_zero fun x hx => by have h := hLe x hx; omega
  rw [hOSum,hO6,h0] at hBalance
  intro q hq
  have h := single_le_sum (s := O) (f := fun x => 2 - bareContacts G S x) (fun _ _ => Nat.zero_le _) hq
  have hUp := hLe q hq
  change bareContacts G S q = 2
  omega

#print axioms rank_twelve_seven_eleven_terminal_columns
end Erdos151.Order67
