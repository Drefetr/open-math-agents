import Order67ThirteenHighTwelveNoEightNineASquarePContactCap

/-! The exterior square with two P and two D cannot occur at nine A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_two_d_square_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs6 : spokes G H s = 6) (hqs : q ≠ s)
    (hpq : Bare G p q) (hps : Bare G p s) (hrq : Bare G r q) (hrs : Bare G r s) : False := by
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
  have hprNot : ¬ Bare G p r := fun he => he.2 ⟨q, hpq.1.symm, hrq.1.symm⟩
  have hqsNot : ¬ Bare G q s := fun he => he.2 ⟨p, hpq.1, hps.1⟩
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hvType.1 hvType.2).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hvType.1 hvType.2).2
  have hRow (t : Fin 67) (htH : t ∈ H) (ht10 : bareDegree G t = 10)
      (ht5 : spokes G H t = 5) (htq : Bare G t q) (hts : Bare G t s)
      (hOther : ∀ x ∈ H \ A, x ≠ t → x ≠ q → x ≠ s → ¬ Bare G t x) :
      (A.filter (Bare G t)).card = 3 := by
    let N := A.filter (Bare G t)
    have hqN : q ∉ N := by simp [N, hqA]
    have hsN : s ∉ N := by simp [N, hsA]
    have hqInsert : q ∉ insert s N := by simp [hqs, hqN]
    have hEq : bareRow G t ∩ H = insert q (insert s N) := by
      ext x
      constructor
      . intro hx
        have htx := (mem_filter.mp (mem_inter.mp hx).1).2
        have hxH := (mem_inter.mp hx).2
        by_cases hxA : x ∈ A
        . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hxA, htx⟩))
        . by_cases hxq : x = q
          . exact mem_insert.mpr (Or.inl hxq)
          . by_cases hxs : x = s
            . exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl hxs)))
            . have hxt : x ≠ t := fun he => htx.1.ne he.symm
              exact False.elim (hOther x (mem_sdiff.mpr ⟨hxH, hxA⟩) hxt hxq hxs htx)
      . intro hx
        rcases mem_insert.mp hx with rfl | hx
        . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, htq⟩, hqH⟩
        . rcases mem_insert.mp hx with rfl | hx
          . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hts⟩, hsH⟩
          . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, hAsub (mem_filter.mp hx).1⟩
    have hc := (bare_row_cut (G := G) (H := H) t).1
    rw [hEq, card_insert_of_notMem hqInsert, card_insert_of_notMem hsN] at hc
    change N.card = 3
    omega
  have hpOther : ∀ x ∈ H \ A, x ≠ p → x ≠ q → x ≠ s → ¬ Bare G p x := by
    intro x hx hxp hxq hxs hpx
    rw [hOut] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact hxp rfl
    . exact hprNot hpx
    . exact hxq rfl
    . exact hxs rfl
  have hrOther : ∀ x ∈ H \ A, x ≠ r → x ≠ q → x ≠ s → ¬ Bare G r x := by
    intro x hx hxr hxq hxs hrx
    rw [hOut] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    . exact hprNot (hSym _ _ hrx)
    . exact hxr rfl
    . exact hxq rfl
    . exact hxs rfl
  have hpN3 : Np.card = 3 := hRow p hpH hp10 hp5 hpq hps hpOther
  have hrN3 : Nr.card = 3 := hRow r hrH hr10 hr5 hrq hrs hrOther
  have hDisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have hxt := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 hxt.1 hxt.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  let Nq := A.filter (Bare G q)
  have hqRow3 : (bareRow G q ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1; omega
  have hqSub : bareRow G q ∩ H ⊆ insert p (insert r Nq) := by
    intro x hx
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hxA, hqx⟩))
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with rfl | rfl | rfl | rfl
      . simp
      . simp
      . exact False.elim (hqx.1.ne rfl)
      . exact False.elim (hqsNot hqx)
  have hqPos : 0 < Nq.card := by
    have hc := card_le_card hqSub
    have h1 := card_insert_le p (insert r Nq)
    have h2 := card_insert_le r Nq
    omega
  obtain ⟨a, haNq⟩ := card_pos.mp hqPos
  have haA := (mem_filter.mp haNq).1
  have haq := hSym q a (mem_filter.mp haNq).2
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have haNp : a ∉ Np := by
    intro ha
    exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hpH hp10 hqH (by omega) hpqNe
      haH haType.1 haType.2 (hSym p a (mem_filter.mp ha).2) haq
  have haNr : a ∉ Nr := by
    intro ha
    exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes hrH hr10 hqH (by omega) hrqNe
      haH haType.1 haType.2 (hSym r a (mem_filter.mp ha).2) haq
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haq⟩, hqH⟩)
  have hpJ : p ∉ J := fun hp => (hJ hp hqJ hpqNe) hpq.1
  have hrJ : r ∉ J := fun hr => (hJ hr hqJ hrqNe) hrq.1
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hPure : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . have ht := (mem_filter.mp hxA).2.1; omega
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with rfl | rfl | rfl | rfl
      . exact False.elim (hpJ hxJ)
      . exact False.elim (hrJ hxJ)
      . omega
      . omega
  have hpa : p ≠ a := by intro he; subst a; omega
  have hra : r ≠ a := by intro he; subst a; omega
  have hpCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hpJ hpa
  have hrCapJ := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess c hH hAlpha haH hJ hLocal hJ11 hWidth hRet hTotal hPure hrJ hra
  let C := J ∩ H
  have hpCap : bareContacts G C p ≤ 2 := (card_le_card (filter_subset_filter (Bare G p) inter_subset_left)).trans hpCapJ
  have hrCap : bareContacts G C r ≤ 2 := (card_le_card (filter_subset_filter (Bare G r) inter_subset_left)).trans hrCapJ
  have hqC : q ∈ C := mem_inter.mpr ⟨hqJ, hqH⟩
  have hpBound := nine_a_square_p_contact_cap (N := Np) hqC hpq hps hqs (by simp [Np, hqA]) (by simp [Np, hsA])
    (fun x hx => (mem_filter.mp hx).2) hpCap
  have hrBound := nine_a_square_p_contact_cap (N := Nr) hqC hrq hrs hqs (by simp [Nr, hqA]) (by simp [Nr, hsA])
    (fun x hx => (mem_filter.mp hx).2) hrCap
  have hSupport : C ⊆ insert q (insert s A) := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem hxA)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with rfl | rfl | rfl | rfl
      . exact False.elim (hpJ hxJ)
      . exact False.elim (hrJ hxJ)
      . simp
      . simp
  exact nine_a_exterior_square_support_impossible A Np Nr C a q s hA9'
    (filter_subset _ _) (filter_subset _ _) hpN3 hrN3 hDisj haA haNp haNr
    (fun ha => haJ (mem_inter.mp ha).1) hSupport hWidth ⟨hpBound.1, hrBound.1⟩
    (fun hs => ⟨hpBound.2 hs, hrBound.2 hs⟩)

#print axioms rank_twelve_no_eight_nine_a_two_p_two_d_square_impossible
end Erdos151.Order67
