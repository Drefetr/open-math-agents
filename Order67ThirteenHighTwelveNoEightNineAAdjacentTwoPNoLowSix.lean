import Order67ThirteenHighTwelveNoEightTwoDDenseNeighborhoods
import Order67ThirteenHighTwelveNoEightNineATwoPDeficientCommonLowSix
import Order67ThirteenHighTwelveNoEightNineANonadjacentTwoPNoLowSix

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_adjacent_two_p_no_low_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q ≤ 8) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s ≤ 9) (hs6 : spokes G H s ≤ 6) (hqs : q ≠ s)
    (hprBare : Bare G p r) : False := by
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
  have hContacts := rank_twelve_no_eight_nine_a_two_p_deficient_a_contact_lower c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH (by omega) (by omega) hsH hs9 hs6 hqs
  have hqContact := hContacts q (by simp)
  have hqMiss := deficient_low_six_misses_two_p hAsub hpH hrH hpr hpA hrA hq9 hq6
    hqContact.1 hqContact.2.1 hqContact.2.2
  let Nq := A.filter (Bare G q)
  have hq2 : 2 ≤ Nq.card := hqContact.2.1 hqMiss.1
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hvType.1 hvType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hvType.1 hvType.2).2
  have hpRow5 : (bareRow G p ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hrRow5 : (bareRow G r ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) r).1; omega
  have hpSub : bareRow G p ∩ H ⊆ insert r (insert s Np) := by
    intro x hx
    have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hxA, hpx⟩))
    . have hxO : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
      rw [hOut] at hxO
      simp only [mem_insert, mem_singleton] at hxO
      rcases hxO with rfl | rfl | rfl | rfl
      . exact False.elim (hpx.1.ne rfl)
      . simp
      . exact False.elim (hqMiss.1 (hSym _ _ hpx))
      . simp
  have hrSub : bareRow G r ∩ H ⊆ insert p (insert s Nr) := by
    intro x hx
    have hrx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hxA, hrx⟩))
    . have hxO : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
      rw [hOut] at hxO
      simp only [mem_insert, mem_singleton] at hxO
      rcases hxO with rfl | rfl | rfl | rfl
      . simp
      . exact False.elim (hrx.1.ne rfl)
      . exact False.elim (hqMiss.2 (hSym _ _ hrx))
      . simp
  have hp3 : 3 ≤ Np.card := by
    have hc := card_le_card hpSub
    have h1 := card_insert_le r (insert s Np)
    have h2 := card_insert_le s Np
    omega
  have hr3 : 3 ≤ Nr.card := by
    have hc := card_le_card hrSub
    have h1 := card_insert_le p (insert s Nr)
    have h2 := card_insert_le s Nr
    omega
  have hSNotBoth : ¬ (Bare G p s ∧ Bare G r s) := by
    intro h
    exact hprBare.2 ⟨s, h.1.1.symm, h.2.1.symm⟩
  have hPsum : 7 ≤ Np.card + Nr.card := by
    by_cases hps : Bare G p s
    . have hrs : ¬ Bare G r s := fun he => hSNotBoth ⟨hps,he⟩
      have hSub : bareRow G r ∩ H ⊆ insert p Nr := by
        intro x hx
        rcases mem_insert.mp (hrSub hx) with he | hx'
        . exact mem_insert.mpr (Or.inl he)
        . rcases mem_insert.mp hx' with he | hxN
          . subst x
            exact False.elim (hrs (mem_filter.mp (mem_inter.mp hx).1).2)
          . exact mem_insert_of_mem hxN
      have hc := card_le_card hSub
      have hi := card_insert_le p Nr
      omega
    . have hSub : bareRow G p ∩ H ⊆ insert r Np := by
        intro x hx
        rcases mem_insert.mp (hpSub hx) with he | hx'
        . exact mem_insert.mpr (Or.inl he)
        . rcases mem_insert.mp hx' with he | hxN
          . subst x
            exact False.elim (hps (mem_filter.mp (mem_inter.mp hx).1).2)
          . exact mem_insert_of_mem hxN
      have hc := card_le_card hSub
      have hi := card_insert_le r Np
      omega
  have hPdisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  have hQdisj : Disjoint (Np ∪ Nr) Nq := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxq
    have hxA := (mem_filter.mp hxq).1
    have ht := (mem_filter.mp hxA).2
    rcases mem_union.mp hxP with hxp | hxr
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hpqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym q x (mem_filter.mp hxq).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hqH (by omega) hrqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxr).2) (hSym q x (mem_filter.mp hxq).2)
  let Ns := A.filter (Bare G s)
  have hsContact := hContacts s (by simp)
  have hs2 : 2 ≤ Ns.card := by
    by_cases hsp : Bare G s p
    . have hsr : ¬ Bare G s r := by
        intro he
        exact hSNotBoth ⟨hSym s p hsp, hSym s r he⟩
      exact hsContact.2.2 hsr
    . exact hsContact.2.1 hsp
  have hSdisj : Disjoint (Np ∪ Nr) Ns := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxs
    have hxA := (mem_filter.mp hxs).1
    have ht := (mem_filter.mp hxA).2
    rcases mem_union.mp hxP with hxp | hxr
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hsH hs6 hpsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym s x (mem_filter.mp hxs).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hsH hs6 hrsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxr).2) (hSym s x (mem_filter.mp hxs).2)
  let B := A \ (Np ∪ Nr)
  have hPsub : Np ∪ Nr ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hBcard : B.card ≤ 2 := by
    have hc := card_sdiff_add_card_inter A (Np ∪ Nr)
    rw [inter_eq_right.mpr hPsub, card_union_of_disjoint hPdisj] at hc
    change B.card + (Np.card + Nr.card) = A.card at hc
    omega
  have hqSub : Nq ⊆ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun he => (Finset.disjoint_left.mp hQdisj) he hx⟩
  have hsSub : Ns ⊆ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun he => (Finset.disjoint_left.mp hSdisj) he hx⟩
  have hDense := two_d_dense_neighborhoods_meet_cover B Nq Ns hqSub hsSub (by omega) (Or.inl (by omega))
  obtain ⟨a, haQ, haS⟩ := hDense.1
  have haA := (mem_filter.mp haQ).1
  have haType := (mem_filter.mp haA).2
  exact rank_twelve_no_eight_nine_a_two_p_deficient_common_low_six_impossible c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
    (mem_filter.mp haA).1 haType.1 haType.2 (hSym q a (mem_filter.mp haQ).2) (hSym s a (mem_filter.mp haS).2)

#print axioms rank_twelve_no_eight_nine_a_adjacent_two_p_no_low_six
end Erdos151.Order67
