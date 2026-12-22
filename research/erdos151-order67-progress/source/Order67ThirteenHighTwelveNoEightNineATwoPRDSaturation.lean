import Order67ThirteenHighTwelveNoEightFourHighBareSaturatedDegrees
import Order67ThirteenHighTwelveNoEightANoFiveAndDeficient

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_r_d_saturation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 5)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    :
    let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    let O := H \ A
    let Np := A.filter (Bare G p)
    let Nr := A.filter (Bare G r)
    let Nq := A.filter (Bare G q)
    let Ns := A.filter (Bare G s)
    Np.card = 3 ∧ Nr.card = 3 ∧ Nq.card = 2 ∧ Ns.card = 1 ∧
      A = (Np ∪ Nr) ∪ (Nq ∪ Ns) ∧
      bareContacts G O p = 2 ∧ bareContacts G O r = 2 ∧
      bareContacts G O q = 2 ∧ bareContacts G O s = 2 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpqNe : p ≠ q := by intro he; subst q; omega
  have hpsNe : p ≠ s := by intro he; subst s; omega
  have hrqNe : r ≠ q := by intro he; subst q; omega
  have hrsNe : r ≠ s := by intro he; subst s; omega
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hqA : q ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hsA : s ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,q,s} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrA⟩
    . exact mem_sdiff.mpr ⟨hqH, hqA⟩
    . exact mem_sdiff.mpr ⟨hsH, hsA⟩
  have hPair4 : ({p,r,q,s} : Finset (Fin 67)).card = 4 := by
    simp [hpr, hpqNe, hpsNe, hrqNe, hrsNe, hqs]
  have hOut : H \ A = {p,r,q,s} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  let Nq := A.filter (Bare G q)
  let Ns := A.filter (Bare G s)
  have hPdisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  have hRdisj : Disjoint Nq Ns := by
    apply Finset.disjoint_left.mpr
    intro x hxq hxs
    have hxA := (mem_filter.mp hxq).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_five_spoke_and_deficient_neighbor c hH hAlpha hSpokes hqH (by omega) hsH (by omega) hqs
      (mem_filter.mp hxA).1 ht.1 ht.2 (hSym q x (mem_filter.mp hxq).2) (hSym s x (mem_filter.mp hxs).2)
  have hPRdisj : Disjoint (Np ∪ Nr) (Nq ∪ Ns) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxR
    rcases mem_union.mp hxP with hxP | hxP <;> rcases mem_union.mp hxR with hxR | hxR
    all_goals
      have hxA := (mem_filter.mp hxP).1
      have ht := (mem_filter.mp hxA).2
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hpqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxP).2) (hSym q x (mem_filter.mp hxR).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hsH (by omega) hpsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxP).2) (hSym s x (mem_filter.mp hxR).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hqH (by omega) hrqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxP).2) (hSym q x (mem_filter.mp hxR).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hsH (by omega) hrsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxP).2) (hSym s x (mem_filter.mp hxR).2)
  have hSub : (Np ∪ Nr) ∪ (Nq ∪ Ns) ⊆ A :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (union_subset (filter_subset _ _) (filter_subset _ _))
  have hSumA := card_le_card hSub
  rw [card_union_of_disjoint hPRdisj, card_union_of_disjoint hPdisj, card_union_of_disjoint hRdisj] at hSumA
  have hRows := four_high_exterior_rows (G := G) hpr hpqNe hpsNe hrqNe hrsNe hqs
  have hExtCap := four_high_bare_edge_indicator_cap (G := G) p r q s
  dsimp only at hRows
  rw [← hOut] at hRows
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hvType.1 hvType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hvType.1 hvType.2).2
  have hCut (x : Fin 67) : bareContacts G H x + spokes G H x = bareDegree G x := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hPart (x : Fin 67) : bareContacts G (H \ A) x + bareContacts G A x = bareContacts G H x := by
    have hh := bareContacts_partition (G := G) (I := H) (H := A) x
    rw [inter_eq_right.mpr hAsub] at hh
    exact hh
  have hpCut := hCut p
  have hrCut := hCut r
  have hqCut := hCut q
  have hsCut := hCut s
  have hpPart := hPart p
  have hrPart := hPart r
  have hqPart := hPart q
  have hsPart := hPart s
  change bareContacts G (H \ A) p + Np.card = bareContacts G H p at hpPart
  change bareContacts G (H \ A) r + Nr.card = bareContacts G H r at hrPart
  change bareContacts G (H \ A) q + Nq.card = bareContacts G H q at hqPart
  change bareContacts G (H \ A) s + Ns.card = bareContacts G H s at hsPart
  change A.card = 9 at hA9
  have hFour : (if Bare G p r then 1 else 0) + (if Bare G p q then 1 else 0) +
      (if Bare G p s then 1 else 0) + (if Bare G r q then 1 else 0) +
      (if Bare G r s then 1 else 0) + (if Bare G q s then 1 else 0) = 4 := by
    omega
  have hDeg := four_high_bare_saturated_degrees (G := G) p r q s hFour
  have hpN : Np.card = 3 := by omega
  have hrN : Nr.card = 3 := by omega
  have hqN : Nq.card = 2 := by omega
  have hsN : Ns.card = 1 := by omega
  have hAeq : A = (Np ∪ Nr) ∪ (Nq ∪ Ns) := by
    apply (eq_of_subset_of_card_le hSub ?_).symm
    rw [card_union_of_disjoint hPRdisj, card_union_of_disjoint hPdisj, card_union_of_disjoint hRdisj]
    omega
  have hpO : bareContacts G (H \ A) p = 2 := by omega
  have hrO : bareContacts G (H \ A) r = 2 := by omega
  have hqO : bareContacts G (H \ A) q = 2 := by omega
  have hsO : bareContacts G (H \ A) s = 2 := by omega
  exact ⟨hpN, hrN, hqN, hsN, hAeq, hpO, hrO, hqO, hsO⟩

#print axioms rank_twelve_no_eight_nine_a_two_p_r_d_saturation
end Erdos151.Order67
