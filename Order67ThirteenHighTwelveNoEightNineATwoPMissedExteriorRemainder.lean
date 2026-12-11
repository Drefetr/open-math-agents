import Order67ThirteenHighTwelveNoEightNineATwoPForcesLowSevenSpoke

/-! A low exterior high missing both P restricts the non-P-neighborhood A remainder. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_p_missed_exterior_remainder
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r x y v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hxH : x ∈ H) (hxp : x ≠ p) (hxr : x ≠ r)
    (hxA : x ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hyH : y ∈ H) (hyp : y ≠ p) (hyr : y ≠ r) (hyx : y ≠ x)
    (hyA : y ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hpx : ¬ Bare G p x) (hrx : ¬ Bare G r x)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    let Np := A.filter (Bare G p)
    let Nr := A.filter (Bare G r)
    (Bare G p r → (A \ (Np ∪ Nr)).card ≤ 2) ∧
      (¬ Bare G p r → (A \ (Np ∪ Nr)).card ≤ 1) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA9' : A.card = 9 := hA9
  have hOut4 : (H \ A).card = 4 := by rw [card_sdiff_of_subset hAsub, hH, hA9']
  have hPairSub : ({p,r,x,y} : Finset (Fin 67)) ⊆ H \ A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrA⟩
    . exact mem_sdiff.mpr ⟨hxH, hxA⟩
    . exact mem_sdiff.mpr ⟨hyH, hyA⟩
  have hPair4 : ({p,r,x,y} : Finset (Fin 67)).card = 4 := by
    simp [hpr, Ne.symm hxp, Ne.symm hyp, Ne.symm hxr, Ne.symm hyr, Ne.symm hyx]
  have hOut : H \ A = {p,r,x,y} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hSym : ∀ z w, Bare G z w → Bare G w z := by
    intro z w h; exact ⟨h.1.symm, fun ⟨t, hwt, hzt⟩ => h.2 ⟨t, hzt, hwt⟩⟩
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hv9 hv7).2
  have hpRow5 : (bareRow G p ∩ H).card = 5 := by have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hrRow5 : (bareRow G r ∩ H).card = 5 := by have hc := (bare_row_cut (G := G) (H := H) r).1; omega
  have hpSub : bareRow G p ∩ H ⊆ insert r (insert y Np) := by
    intro z hz
    have hpz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hzH := (mem_inter.mp hz).2
    by_cases hzA : z ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hzA,hpz⟩))
    . have hzO : z ∈ H \ A := mem_sdiff.mpr ⟨hzH,hzA⟩
      rw [hOut] at hzO
      simp only [mem_insert, mem_singleton] at hzO
      rcases hzO with rfl | rfl | rfl | rfl
      . exact False.elim (hpz.1.ne rfl)
      . simp
      . exact False.elim (hpx hpz)
      . simp
  have hrSub : bareRow G r ∩ H ⊆ insert p (insert y Nr) := by
    intro z hz
    have hrz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hzH := (mem_inter.mp hz).2
    by_cases hzA : z ∈ A
    . exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hzA,hrz⟩))
    . have hzO : z ∈ H \ A := mem_sdiff.mpr ⟨hzH,hzA⟩
      rw [hOut] at hzO
      simp only [mem_insert, mem_singleton] at hzO
      rcases hzO with rfl | rfl | rfl | rfl
      . simp
      . exact False.elim (hrz.1.ne rfl)
      . exact False.elim (hrx hrz)
      . simp
  have hp3 : 3 ≤ Np.card := by
    have hc := card_le_card hpSub
    have h1 := card_insert_le r (insert y Np)
    have h2 := card_insert_le y Np
    omega
  have hr3 : 3 ≤ Nr.card := by
    have hc := card_le_card hrSub
    have h1 := card_insert_le p (insert y Nr)
    have h2 := card_insert_le y Nr
    omega
  have hPdisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro z hzp hzr
    have hzA := (mem_filter.mp hzp).1
    have ht := (mem_filter.mp hzA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hzA).1 ht.1 ht.2 (hSym p z (mem_filter.mp hzp).2) (hSym r z (mem_filter.mp hzr).2)
  let B := A \ (Np ∪ Nr)
  have hPsub : Np ∪ Nr ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hBsum : B.card + (Np.card + Nr.card) = 9 := by
    have hc := card_sdiff_add_card_inter A (Np ∪ Nr)
    rw [inter_eq_right.mpr hPsub, card_union_of_disjoint hPdisj] at hc
    change B.card + (Np.card + Nr.card) = A.card at hc
    omega
  have hpSingle (hpy : ¬ Bare G p y) : bareRow G p ∩ H ⊆ insert r Np := by
    intro z hz
    rcases mem_insert.mp (hpSub hz) with he | hz'
    . exact mem_insert.mpr (Or.inl he)
    . rcases mem_insert.mp hz' with he | hzN
      . subst z; exact False.elim (hpy (mem_filter.mp (mem_inter.mp hz).1).2)
      . exact mem_insert_of_mem hzN
  have hrSingle (hry : ¬ Bare G r y) : bareRow G r ∩ H ⊆ insert p Nr := by
    intro z hz
    rcases mem_insert.mp (hrSub hz) with he | hz'
    . exact mem_insert.mpr (Or.inl he)
    . rcases mem_insert.mp hz' with he | hzN
      . subst z; exact False.elim (hry (mem_filter.mp (mem_inter.mp hz).1).2)
      . exact mem_insert_of_mem hzN
  constructor
  . intro hprBare
    have hNoBoth : ¬ (Bare G p y ∧ Bare G r y) := by
      intro h; exact hprBare.2 ⟨y,h.1.1.symm,h.2.1.symm⟩
    by_cases hpy : Bare G p y
    . have hry : ¬ Bare G r y := fun he => hNoBoth ⟨hpy,he⟩
      have hc := card_le_card (hrSingle hry)
      have hi := card_insert_le p Nr
      change B.card ≤ 2
      omega
    . have hc := card_le_card (hpSingle hpy)
      have hi := card_insert_le r Np
      change B.card ≤ 2
      omega
  . intro hprNot
    have hpSub' : bareRow G p ∩ H ⊆ insert y Np := by
      intro z hz
      rcases mem_insert.mp (hpSub hz) with he | hz'
      . subst z; exact False.elim (hprNot (mem_filter.mp (mem_inter.mp hz).1).2)
      . exact hz'
    have hrSub' : bareRow G r ∩ H ⊆ insert y Nr := by
      intro z hz
      rcases mem_insert.mp (hrSub hz) with he | hz'
      . subst z; exact False.elim (hprNot (hSym _ _ (mem_filter.mp (mem_inter.mp hz).1).2))
      . exact hz'
    have hpc := card_le_card hpSub'
    have hrc := card_le_card hrSub'
    have hpi := card_insert_le y Np
    have hri := card_insert_le y Nr
    change B.card ≤ 1
    omega

#print axioms rank_twelve_no_eight_nine_a_two_p_missed_exterior_remainder
end Erdos151.Order67
