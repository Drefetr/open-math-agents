import Order67ThirteenHighTwelveNoEightNineATwoPTwoDExternalCaps

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_two_d_not_adjacent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    (hqsBare : Bare G q s) : False := by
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
  have hCaps := rank_twelve_no_eight_nine_a_two_p_two_d_external_caps c hH hAlpha hSpokes hA9
    hpH hp10 hrH hr10 hpr hqH hq9 hq6 hsH hs9 hs6 hqs
  have hqCaps := hCaps q (by simp)
  have hsCaps := hCaps s (by simp)
  have hpO : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpA⟩
  have hrO : r ∈ H \ A := mem_sdiff.mpr ⟨hrH, hrA⟩
  have hqO : q ∈ H \ A := mem_sdiff.mpr ⟨hqH, hqA⟩
  have hsO : s ∈ H \ A := mem_sdiff.mpr ⟨hsH, hsA⟩
  have hqMiss := adjacent_d_external_misses_both_p hpO hrO hsO hpr hpsNe hrsNe hqsBare
    hqCaps.1 hqCaps.2.1 hqCaps.2.2
  have hsMiss := adjacent_d_external_misses_both_p hpO hrO hqO hpr hpqNe hrqNe (hSym q s hqsBare)
    hsCaps.1 hsCaps.2.1 hsCaps.2.2
  have hExtOne (x y : Fin 67)
      (hOther : ∀ z ∈ H \ A, z ≠ x → z ≠ y → ¬ Bare G x z) :
      bareContacts G (H \ A) x ≤ 1 := by
    have hSub : (H \ A).filter (Bare G x) ⊆ {y} := by
      intro z hz
      have hzO := (mem_filter.mp hz).1
      have hxz := (mem_filter.mp hz).2
      by_cases he : z = y
      . exact mem_singleton.mpr he
      . have hzx : z ≠ x := fun h => hxz.1.ne h.symm
        exact False.elim (hOther z hzO hzx he hxz)
    have hc := card_le_card hSub
    simpa [bareContacts] using hc
  have hpExt : bareContacts G (H \ A) p ≤ 1 := by
    apply hExtOne p r
    intro z hz hzp hzr hpz
    rw [hOut] at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    . exact hzp rfl
    . exact hzr rfl
    . exact hqMiss.1 (hSym _ _ hpz)
    . exact hsMiss.1 (hSym _ _ hpz)
  have hrExt : bareContacts G (H \ A) r ≤ 1 := by
    apply hExtOne r p
    intro z hz hzr hzp hrz
    rw [hOut] at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    . exact hzp rfl
    . exact hzr rfl
    . exact hqMiss.2 (hSym _ _ hrz)
    . exact hsMiss.2 (hSym _ _ hrz)
  have hqExt : bareContacts G (H \ A) q ≤ 1 := hqCaps.2.1 hqMiss.1
  have hsExt : bareContacts G (H \ A) s ≤ 1 := hsCaps.2.1 hsMiss.1
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hvType.1 hvType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hvType.1 hvType.2).2
  have hLowBound (x : Fin 67) (hxDeg : bareDegree G x = 10 ∧ spokes G H x = 5 ∨
      bareDegree G x = 9 ∧ spokes G H x = 6) (hExt : bareContacts G (H \ A) x ≤ 1) :
      (if bareDegree G x = 10 then 4 else 2) ≤ bareContacts G A x := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    have ht := bareContacts_partition (G := G) (I := H) (H := A) x
    rw [inter_eq_right.mpr hAsub] at ht
    rcases hxDeg with h | h
    . simp [h.1]; omega
    . have hn : bareDegree G x ≠ 10 := by omega
      simp [hn]; omega
  have hp4 := hLowBound p (Or.inl ⟨hp10,hp5⟩) hpExt
  have hr4 := hLowBound r (Or.inl ⟨hr10,hr5⟩) hrExt
  have hq2 := hLowBound q (Or.inr ⟨hq9,hq6⟩) hqExt
  have hs2 := hLowBound s (Or.inr ⟨hs9,hs6⟩) hsExt
  simp [hp10] at hp4
  simp [hr10] at hr4
  have hqNot10 : bareDegree G q ≠ 10 := by omega
  have hsNot10 : bareDegree G s ≠ 10 := by omega
  simp [hqNot10] at hq2
  simp [hsNot10] at hs2
  let Nq := A.filter (Bare G q)
  let Ns := A.filter (Bare G s)
  have hPdisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  have hDdisj : Disjoint Nq Ns := by
    apply Finset.disjoint_left.mpr
    intro x hxq hxs
    exact hqsBare.2 ⟨x, (mem_filter.mp hxq).2.1.symm, (mem_filter.mp hxs).2.1.symm⟩
  have hPDdisj : Disjoint (Np ∪ Nr) (Nq ∪ Ns) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxD
    rcases mem_union.mp hxP with hxP | hxP <;> rcases mem_union.mp hxD with hxD | hxD
    all_goals
      have hxA := (mem_filter.mp hxP).1
      have ht := (mem_filter.mp hxA).2
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hpqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxP).2) (hSym q x (mem_filter.mp hxD).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hsH (by omega) hpsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym p x (mem_filter.mp hxP).2) (hSym s x (mem_filter.mp hxD).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hqH (by omega) hrqNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxP).2) (hSym q x (mem_filter.mp hxD).2)
    . exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hsH (by omega) hrsNe
        (mem_filter.mp hxA).1 ht.1 ht.2 (hSym r x (mem_filter.mp hxP).2) (hSym s x (mem_filter.mp hxD).2)
  have hAllSub : (Np ∪ Nr) ∪ (Nq ∪ Ns) ⊆ A := by
    exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _))
  have hc := card_le_card hAllSub
  rw [card_union_of_disjoint hPDdisj, card_union_of_disjoint hPdisj, card_union_of_disjoint hDdisj] at hc
  change 4 ≤ Np.card at hp4
  change 4 ≤ Nr.card at hr4
  change 2 ≤ Nq.card at hq2
  change 2 ≤ Ns.card at hs2
  omega

#print axioms rank_twelve_no_eight_nine_a_two_p_two_d_not_adjacent
end Erdos151.Order67
