import Order67ThirteenHighTwelveNoEightTenAAllTerminalsSelectP

/-! Ten A highs cannot coexist with a grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hA10' : A.card = 10 := hA10
  have hOut3 : (H \ A).card = 3 := by rw [card_sdiff_of_subset hAsub, hH, hA10']
  have hNonQ : ((H \ A).erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hpOut, hOut3]; omega)
  obtain ⟨q, hq⟩ := hNonQ
  have hqp : q ≠ p := (mem_erase.mp hq).1
  have hqOut := (mem_erase.mp hq).2
  have hqH := (mem_sdiff.mp hqOut).1
  have hqNotA := (mem_sdiff.mp hqOut).2
  have hNonR : (((H \ A).erase p).erase q).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hq, card_erase_of_mem hpOut, hOut3]; omega)
  obtain ⟨r, hr⟩ := hNonR
  have hrq : r ≠ q := (mem_erase.mp hr).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
  have hrOut := (mem_erase.mp (mem_erase.mp hr).2).2
  have hrH := (mem_sdiff.mp hrOut).1
  have hrNotA := (mem_sdiff.mp hrOut).2
  have hTripleSub : ({p,q,r} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx
    . subst x; exact hpOut
    . subst x; exact hqOut
    . subst x; exact hrOut
  have hTriple3 : ({p,q,r} : Finset (Fin 67)).card = 3 := by simp [Ne.symm hqp, Ne.symm hrp, Ne.symm hrq]
  have hOut : H \ A = {p,q,r} := (eq_of_subset_of_card_le hTripleSub (by omega)).symm
  have hInactive := rank_twelve_no_eight_ten_a_external_highs_inactive c hH hAlpha hSpokes hA10
    hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hvH hv9 hv7
  let Bp := bareRow G p ∩ H
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hBp5 : Bp.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change Bp.card + spokes G H p = bareDegree G p at hc
    omega
  have hNonA : (Bp ∩ A).Nonempty := by
    by_contra hn
    have he : Bp ∩ A = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs : Bp ⊆ H \ A := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hxNotA : x ∉ A := by
        intro hxA
        have hx' : x ∈ Bp ∩ A := mem_inter.mpr ⟨hx, hxA⟩
        rw [he] at hx'
        simpa using hx'
      exact mem_sdiff.mpr ⟨hxH, hxNotA⟩
    have hc := card_le_card hs
    omega
  obtain ⟨a, ha⟩ := hNonA
  have haBp := (mem_inter.mp ha).1
  have haA := (mem_inter.mp ha).2
  have hpa := (mem_filter.mp (mem_inter.mp haBp).1).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨z, haz, hpz⟩ => hpa.2 ⟨z, hpz, haz⟩⟩
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  let Ba := bareRow G a ∩ H
  have hBa2 : Ba.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) a).1
    change Ba.card + spokes G H a = bareDegree G a at hc
    omega
  have hpBa : p ∈ Ba := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap⟩, hpH⟩
  have hNonW : (Ba.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hpBa, hBa2]; omega)
  obtain ⟨w, hw⟩ := hNonW
  have hwp : w ≠ p := (mem_erase.mp hw).1
  have hwBa := (mem_erase.mp hw).2
  have hwH := (mem_inter.mp hwBa).2
  have haw := (mem_filter.mp (mem_inter.mp hwBa).1).2
  have hwA : w ∈ A := by
    by_contra hwA
    have hwOut : w ∈ H \ A := mem_sdiff.mpr ⟨hwH, hwA⟩
    rw [hOut] at hwOut
    simp only [mem_insert, mem_singleton] at hwOut
    rcases hwOut with he | he | he
    . exact hwp he
    . subst w; exact (hInactive.1 a haA) haw
    . subst w; exact (hInactive.2 a haA) haw
  have hwType := (mem_filter.mp hwA).2
  have hwa : Bare G w a := ⟨haw.1.symm, fun ⟨z, hwz, haz⟩ => haw.2 ⟨z, haz, hwz⟩⟩
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hwH hwType.1 hwType.2
  have haJ : a ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwa⟩, haH⟩)
  have hpJ := rank_twelve_no_eight_ten_a_every_terminal_selects_p c hH hAlpha hSpokes hA10
    hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hwH hwType.1 hwType.2 hJ hLocal hJ11 hWidth hRet hTotal
  exact (hJ haJ hpJ hap.1.ne) hap.1

#print axioms rank_twelve_no_eight_ten_a_no_grade_ten
end Erdos151.Order67
