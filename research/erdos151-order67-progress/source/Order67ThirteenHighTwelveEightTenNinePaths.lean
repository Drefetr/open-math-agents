import Order67ThirteenHighTwelveEightTenAtMostNine

/-! At nine eight-spoke tens, their high graph consists of three paths of order three. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)
open RankTwelveCrossing (sum_outside_contacts)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem rank_twelve_eight_ten_nine_paths
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) :
    let P := eightTenHighs G H
    let F := P.biUnion (exclusiveLows G H)
    42 ≤ F.card ∧
      ∃ S ⊆ P, G.IsIndepSet S ∧ S.card = 6 ∧
        (∀ x ∈ S, bareContacts G (P \ S) x = 1 ∧ bareContacts G (H \ P) x = 1) ∧
        (∀ y ∈ P \ S, bareContacts G S y = 2) := by
  intro P F
  change P.card = 9 at h9
  have hPH : P ⊆ H := filter_subset _ _
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hSupply := rank_twelve_eight_ten_family_supply ctx hH hAlpha hNoQ
  change 4 * P.card + (∑ v ∈ P, bareContacts G (H \ P) v) ≤ F.card at hSupply
  have hProbe (v : Fin 67) (hv : v ∈ P) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
        bareRow G v ∩ H ⊆ J ∧ 6 ≤ bareContacts G (J \ H) v ∧
        6 ≤ (J ∩ P).card + spokeDeficit G H J ∧ F.card ≤ 33 + 2 * (J ∩ P).card := by
    obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,h12,h6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
    obtain ⟨_,hSel,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ h12 h6 hRet.ge hTot
    exact ⟨J,hJ,h12,h6,hKeep,hRet.ge,hSel,rank_twelve_eight_ten_family_coverage ctx hJ h12 h6⟩
  have hSubset (J : Finset (Fin 67)) : J ∩ P ⊆ J ∩ H :=
    fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hPH (mem_inter.mp hx).2⟩
  have hExists : ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ H).card = 6 ∧ (J ∩ P).card = 6 := by
    by_contra hn
    have hFive (v : Fin 67) (hv : v ∈ P) : 5 ≤ (exclusiveLows G H v).card := by
      obtain ⟨J,hJ,hJ12,hJ6,_,hRet,hSel,_⟩ := hProbe v hv
      have hCap := card_le_card (hSubset J)
      have hneq : (J ∩ P).card ≠ 6 := fun h => hn ⟨J,hJ,hJ6,h⟩
      have he := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha (hPH hv) hJ hJ12 hJ6 hRet
      omega
    have hDisj : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
      intro x hx y hy hne
      exact Finset.disjoint_left.mpr fun l hlx hly =>
        hne.symm ((mem_filter.mp hlx).2.2 y (hPH hy) (mem_filter.mp hly).2.1)
    have hSum := sum_le_sum (s := P) (f := fun _ => (5 : ℕ)) (g := fun v => (exclusiveLows G H v).card) hFive
    rw [sum_const,smul_eq_mul,← card_biUnion hDisj,h9] at hSum
    change 9 * 5 ≤ F.card at hSum
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨J,hJ,_,hJ6,_,_,_,hCap⟩ := hProbe v hv
    have hLe := card_le_card (hSubset J)
    have hneq : (J ∩ P).card ≠ 6 := fun h => hn ⟨J,hJ,hJ6,h⟩
    omega
  obtain ⟨J,hJ,_,hSel⟩ := hExists
  let S := J ∩ P
  let T := P \ S
  have hSP : S ⊆ P := inter_subset_right
  have hS6 : S.card = 6 := hSel
  have hSI : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
  have hOut := rank_twelve_eight_ten_support_outside_sum hSP hSI
  change 2 * S.card ≤ 2 * (P.card - S.card) + (∑ v ∈ S, bareContacts G (H \ P) v) at hOut
  have hOutUp := sum_le_sum_of_subset_of_nonneg (f := bareContacts G (H \ P)) hSP (fun _ _ _ => Nat.zero_le _)
  have h42 : 42 ≤ F.card := by omega
  have hOutOne (v : Fin 67) (hv : v ∈ P) : bareContacts G (H \ P) v ≤ 1 := by
    obtain ⟨K,_,_,hK6,hKeep,_,_,hCap⟩ := hProbe v hv
    have hK5 : 5 ≤ (K ∩ P).card := by omega
    have hs : (H \ P).filter (Bare G v) ⊆ (K ∩ H) \ (K ∩ P) := by
      intro x hx
      obtain ⟨hx,hvx⟩ := mem_filter.mp hx
      obtain ⟨hxH,hxP⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvx⟩,hxH⟩),hxH⟩,
        fun h => hxP (mem_inter.mp h).2⟩
    have h := card_le_card hs
    rw [card_sdiff_of_subset (hSubset K),hK6] at h
    change bareContacts G (H \ P) v ≤ _ at h
    omega
  have hSat (x : Fin 67) (hx : x ∈ S) : bareContacts G (H \ P) x = 1 := by
    have hUpper := hOutOne x (hSP hx)
    have h := sum_le_sum (s := S.erase x) (f := bareContacts G (H \ P)) (g := fun _ => (1 : ℕ))
      (fun y hy => hOutOne y (hSP (mem_of_mem_erase hy)))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx,hS6] at h
    have he := sum_erase_add S (bareContacts G (H \ P)) hx
    omega
  have hP2 (x : Fin 67) (hx : x ∈ P) : bareContacts G H x = 2 := by
    obtain ⟨_,hx8,hx10⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hT1 (x : Fin 67) (hx : x ∈ S) : bareContacts G T x = 1 := by
    have h1 := bareContacts_partition (G := G) (I := H) (H := P) x
    rw [inter_eq_right.mpr hPH,hP2 x (hSP hx),hSat x hx] at h1
    have h2 := bareContacts_partition (G := G) (I := P) (H := S) x
    rw [inter_eq_right.mpr hSP] at h2
    have hZero : bareContacts G S x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
      exact hSI hx hyS hxy.1.ne hxy.1
    change bareContacts G T x + bareContacts G S x = bareContacts G P x at h2
    omega
  refine ⟨h42,S,hSP,hSI,hS6,fun x hx => ⟨hT1 x hx,hSat x hx⟩,?_⟩
  have hT3 : T.card = 3 := by change (P \ S).card = 3; rw [card_sdiff_of_subset hSP,h9,hS6]
  have hSum : (∑ y ∈ T, bareContacts G S y) = 6 := by
    rw [sum_bareContacts_comm T S, show (∑ x ∈ S, bareContacts G T x) = ∑ _x ∈ S, (1 : ℕ) from sum_congr rfl hT1,
      sum_const,smul_eq_mul,mul_one,hS6]
  have hCap (y : Fin 67) (hy : y ∈ T) : bareContacts G S y ≤ 2 :=
    (card_le_card (filter_subset_filter (Bare G y) (hSP.trans hPH))).trans (hP2 y (mem_sdiff.mp hy).1).le
  intro y hy
  have h := sum_le_sum (s := T.erase y) (f := bareContacts G S) (g := fun _ => (2 : ℕ))
    (fun x hx => hCap x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hy,hT3] at h
  have hc := sum_erase_add T (bareContacts G S) hy
  have hu := hCap y hy
  omega

#print axioms rank_twelve_eight_ten_nine_paths
end Erdos151.Order67
