import Order67ThirteenHighElevenSixHubCycleExcluded

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

private theorem bareSymmSixLuna {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

/-- A six-vertex induced bare graph in which every hub has two hub-neighbours
has no independent four-set. -/
theorem six_hub_regular_two_has_alpha_le_three_luna
    {G : SimpleGraph (Fin 67)} {P : Finset (Fin 67)}
    (hP : P.card = 6)
    (hdeg : ∀ p ∈ P, (P.filter (Bare G p)).card = 2) :
    ∀ A : Finset (Fin 67), A ⊆ P →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y) → A.card ≤ 3 := by
  classical
  intro A hAP hAind
  by_contra hLarge
  have hfour : 4 ≤ A.card := by omega
  have hEeq : (P \ A).card + A.card = P.card :=
    Finset.card_sdiff_add_card_eq_card hAP
  have hNsubset (x : Fin 67) (hx : x ∈ A) : P.filter (Bare G x) ⊆ P \ A := by
    intro y hy
    have hyP := (mem_filter.mp hy).1
    have hyBare := (mem_filter.mp hy).2
    have hyNotA : y ∉ A := by
      intro hyT
      have hxy : x ≠ y := by
        intro he
        subst y
        exact G.irrefl hyBare.1
      exact hAind x hx y hyT hxy hyBare
    exact mem_sdiff.mpr ⟨hyP,hyNotA⟩
  have hApos : 0 < A.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hApos
  have hNcardA : (P.filter (Bare G a)).card = 2 := hdeg a (hAP ha)
  have hNleE := card_le_card (hNsubset a ha)
  have hEcard : (P \ A).card = 2 := by rw [hNcardA] at hNleE; omega
  have hNeighbor (x : Fin 67) (hx : x ∈ A) (b : Fin 67) (hb : b ∈ P \ A) :
      Bare G x b := by
    have hNcard : (P.filter (Bare G x)).card = 2 := hdeg x (hAP hx)
    by_contra hbN
    have hNsub : P.filter (Bare G x) ⊆ (P \ A).erase b := by
      intro y hy
      have hyE := hNsubset x hx hy
      have hyne : y ≠ b := by
        intro he
        subst y
        exact hbN (mem_filter.mp hy).2
      exact mem_erase.mpr ⟨hyne,hyE⟩
    have hcard := card_le_card hNsub
    have hErase : ((P \ A).erase b).card = 1 := by
      rw [card_erase_of_mem hb,hEcard]
    rw [hNcard,hErase] at hcard
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (P \ A).card)
  have hAsub : A ⊆ P.filter (Bare G b) := by
    intro x hx
    have hxb := hNeighbor x hx b hb
    exact mem_filter.mpr ⟨hAP hx,bareSymmSixLuna hxb⟩
  have hbig := card_le_card hAsub
  have hbP := (mem_sdiff.mp hb).1
  have hdegB := hdeg b hbP
  rw [hdegB] at hbig
  omega

/-- The six-hub incidence exclusion applies whenever every (9,6) hub has two
bare neighbours among the six hubs. -/
theorem rank_eleven_exact_six_regular_hubs_impossible_luna
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6)
    (hPdegree : ∀ p ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6),
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 2) : False := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hPAlpha := six_hub_regular_two_has_alpha_le_three_luna (G := G) hHub hPdegree
  exact rank_eleven_exact_six_hub_cycle_impossible c hH hAlpha hSp hGrade hHub hPdegree hPAlpha

/-- In the general exact-six case, every hub has one or two neighbors inside
the six-hub set. The only possibility for degree two to fail is a c=4
exception with a c=5 old neighbor. -/
theorem rank_eleven_exact_six_hub_degrees_one_two_luna
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6) :
    ∀ p ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6),
      1 ≤ ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card ∧
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card ≤ 2 := by
  classical
  intro p hp
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let R := bareRow G p ∩ H
  let U := R.filter (fun x => spokes G H x = 6)
  have hpH := (mem_filter.mp hp).1
  have hp6 := (mem_filter.mp hp).2.2
  have hRowCard : R.card = 3 := by
    have hcut := (bare_row_cut (G := G) (H := H) p).1
    change R.card + spokes G H p = bareDegree G p at hcut
    rw [hGrade p hpH, hp6] at hcut
    omega
  obtain ⟨q,hq,hqCase,hOthers,hThree,hFour⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hpH hp6
  have hqR : q ∈ R := hq
  have hqNotU : q ∉ U := by
    intro hqU
    have hqsp := (mem_filter.mp hqU).2
    rcases hqCase with h3 | h4 <;> omega
  have hUeq : U = P.filter (Bare G p) := by
    ext x
    constructor
    · intro hx
      have hxR := (mem_filter.mp hx).1
      have hxBare : Bare G p x := by simpa [bareRow] using (mem_inter.mp hxR).1
      have hxH := (mem_inter.mp hxR).2
      have hx6 := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxH,⟨hGrade x hxH,hx6⟩⟩,hxBare⟩
    · intro hx
      have hxP := (mem_filter.mp hx).1
      have hxBare := (mem_filter.mp hx).2
      have hxH := (mem_filter.mp hxP).1
      have hx6 := (mem_filter.mp hxP).2.2
      have hxrow : x ∈ bareRow G p := by simpa [bareRow] using hxBare
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxrow,hxH⟩,hx6⟩
  have hUpper : U.card ≤ 2 := by
    have hsub : U ⊆ R.erase q := by
      intro x hx
      have hxR := (mem_filter.mp hx).1
      have hxne : x ≠ q := by intro he; subst x; exact hqNotU hx
      exact mem_erase.mpr ⟨hxne,hxR⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hqR,hRowCard] at hcard
    exact hcard
  have hLower : 1 ≤ U.card := by
    rcases hqCase with hq3 | hq4
    · have hrest : R.erase q ⊆ U := by
        intro x hx
        have hxR := (mem_erase.mp hx).2
        have hxne := (mem_erase.mp hx).1
        have hx6 := hThree hq3 x hxR hxne
        exact mem_filter.mpr ⟨hxR,hx6⟩
      have hcard := card_le_card hrest
      rw [card_erase_of_mem hqR,hRowCard] at hcard
      omega
    · obtain ⟨x,hxR,hxne,hx6⟩ := hFour hq4
      have hxU : x ∈ U := mem_filter.mpr ⟨hxR,hx6⟩
      have hpos : 0 < U.card := card_pos.mpr ⟨x,hxU⟩
      omega
  rw [← hUeq]
  exact ⟨hLower,hUpper⟩

#print axioms six_hub_regular_two_has_alpha_le_three_luna
#print axioms rank_eleven_exact_six_regular_hubs_impossible_luna
#print axioms rank_eleven_exact_six_hub_degrees_one_two_luna
end Erdos151.Order67
