import Order67ThirteenHighTwelveNoEightTenAPTerminalSelectedExternalV
import Order67ThirteenHighTwelveNoEightPAEdgeBipartition

/-! At ten A, inactivity of one external high forces inactivity of the other. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_one_inactive_forces_other
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hrH : r ∈ H) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrNotA : r ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hqInactive : ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G x q) :
    ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G x r := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G q ∩ H
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA10' : A.card = 10 := hA10
  have hOut3 : (H \ A).card = 3 := by rw [card_sdiff_of_subset hAsub, hH, hA10']
  have hTripleSub : ({p,q,r} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx
    . subst x; exact mem_sdiff.mpr ⟨hpH, hpNotA⟩
    . subst x; exact mem_sdiff.mpr ⟨hqH, hqNotA⟩
    . subst x; exact mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hTriple3 : ({p,q,r} : Finset (Fin 67)).card = 3 := by simp [Ne.symm hqp, Ne.symm hrp, Ne.symm hrq]
  have hOut : H \ A = {p,q,r} := (eq_of_subset_of_card_le hTripleSub (by omega)).symm
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hBsub : B ⊆ ({p,r} : Finset (Fin 67)) := by
    intro x hx
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    have hxNotA : x ∉ A := fun hxA => (hqInactive x hxA) (hSym q x hqx)
    have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxNotA⟩
    rw [hOut] at hxOut
    simp only [mem_insert, mem_singleton] at hxOut ⊢
    rcases hxOut with he | he | he
    . exact Or.inl he
    . exact False.elim (hqx.1.ne he.symm)
    . exact Or.inr he
  obtain ⟨p', hp'H, hp'10, a, haH, ha9, ha7, hap'⟩ :=
    rank_twelve_no_eight_a_grade_ten_exists_p_a_edge c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  have hpp' := rank_twelve_no_eight_ten_a_unique_grade_ten c hH hAlpha hSpokes hA10 hpH hp10 hp'H hp'10 hvH hv9 hv7
  subst p'
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  let T := J ∩ H
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap'⟩, hpH⟩)
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap' hJ hLocal hJ11 hWidth hKeep hRet
  have hqa : q ≠ a := by intro he; subst q; exact hqNotA (mem_filter.mpr ⟨haH, ha9, ha7⟩)
  intro x hxA hxr
  have hxH := (mem_filter.mp hxA).1
  have hxType := (mem_filter.mp hxA).2
  have hrType := rank_twelve_no_eight_ten_a_active_non_p_profile c hH hAlpha hSpokes hA10
    hpH hp10 hrH hrp hrNotA hxH hxType.1 hxType.2 hxr
  by_cases hqJ : q ∈ J
  . have hqType := rank_twelve_no_eight_ten_a_p_terminal_selected_external_v c hH hAlpha hSpokes
      hA10 hpH hp10 hpJ hqH hqp hqJ hqNotA haH ha9 ha7 hJ hLocal hJ11 hWidth hRet hTotal
    have hqRow1 : B.card = 1 := by
      have hc := (bare_row_cut (G := G) (H := H) q).1
      change B.card + spokes G H q = bareDegree G q at hc
      omega
    have hpNotB : p ∉ B := by
      intro hpB
      have hqpBare := (mem_filter.mp (mem_inter.mp hpB).1).2
      exact (hJ hqJ hpJ hqp) hqpBare.1
    have hBsubR : B ⊆ {r} := by
      intro z hz
      have hz' := hBsub hz
      simp only [mem_insert, mem_singleton] at hz'
      rcases hz' with he | he
      . subst z; exact False.elim (hpNotB hz)
      . exact mem_singleton.mpr he
    have hBnon : B.Nonempty := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨z, hzB⟩ := hBnon
    have hzr : z = r := mem_singleton.mp (hBsubR hzB)
    subst z
    have hqrBare := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hrHigh2 : 2 ≤ (bareRow G r ∩ H).card := by
      have hs : ({q,x} : Finset (Fin 67)) ⊆ bareRow G r ∩ H := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz | hz
        . subst z; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym q r hqrBare⟩, hqH⟩
        . subst z; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym x r hxr⟩, hxH⟩
      have hxq : x ≠ q := by intro he; subst x; exact hqNotA hxA
      have h2 : ({q,x} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hxq]
      have hc := card_le_card hs
      omega
    have hrCut := (bare_row_cut (G := G) (H := H) r).1
    have hrD : bareDegree G r = 9 ∧ spokes G H r = 6 := by rcases hrType with h | h <;> omega
    have hParity := rank_twelve_no_eight_ten_a_external_high_degree_odd_sum c hH hAlpha hSpokes hA10
      hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hvH hv9 hv7
    have hqEq : bareContacts G H q = B.card := by
      unfold B bareContacts bareRow
      congr 1; ext z; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    have hrEq : bareContacts G H r = (bareRow G r ∩ H).card := by
      unfold bareContacts bareRow
      congr 1; ext z; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    obtain ⟨k, hk⟩ := hParity
    omega
  . have hqHigh := hShort.2 q (mem_sdiff.mpr ⟨hqH, hqJ⟩) hqa
    change 2 ≤ bareContacts G T q at hqHigh
    have hContactSub : T.filter (Bare G q) ⊆ ({p,r} : Finset (Fin 67)) := by
      intro z hz
      exact hBsub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, (mem_inter.mp (mem_filter.mp hz).1).2⟩)
    have hPair2 : ({p,r} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hrp]
    have hEq : T.filter (Bare G q) = {p,r} := eq_of_subset_of_card_le hContactSub (by
      change ({p,r} : Finset (Fin 67)).card ≤ bareContacts G T q
      omega)
    have hrFilter : r ∈ T.filter (Bare G q) := hEq.symm ▸ (by simp : r ∈ ({p,r} : Finset (Fin 67)))
    have hrJ : r ∈ J := (mem_inter.mp (mem_filter.mp hrFilter).1).1
    have hqrBare := (mem_filter.mp hrFilter).2
    have hrV := rank_twelve_no_eight_ten_a_p_terminal_selected_external_v c hH hAlpha hSpokes
      hA10 hpH hp10 hpJ hrH hrp hrJ hrNotA haH ha9 ha7 hJ hLocal hJ11 hWidth hRet hTotal
    have hSub : ({q,x} : Finset (Fin 67)) ⊆ bareRow G r ∩ H := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz
      . subst z; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym q r hqrBare⟩, hqH⟩
      . subst z; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym x r hxr⟩, hxH⟩
    have hxq : x ≠ q := by intro he; subst x; exact hqNotA hxA
    have h2 : ({q,x} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hxq]
    have hc := card_le_card hSub
    have hrCut := (bare_row_cut (G := G) (H := H) r).1
    omega

#print axioms rank_twelve_no_eight_ten_a_one_inactive_forces_other
end Erdos151.Order67
