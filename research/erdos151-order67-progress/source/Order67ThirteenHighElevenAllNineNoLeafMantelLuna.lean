import Order67ThirteenHighElevenBareMantelTransferLuna
import Order67ThirteenHighElevenAllNineHubCountLuna
import Order67ThirteenHighElevenExactlyFiveHubsImpossible
import Order67ThirteenHighElevenExceptionServedHubTerminal

/-! The all-nine six-spoke no-leaf branch reaches the Mantel census on the
actual thirteen-high bare graph. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

private theorem bareSymmForNoLeaf {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩

/-- If the all-nine c=6 hub graph had no degree-one vertex, its exterior
bare graph would have one of the three numerical shapes in the Mantel census. -/
theorem rank_eleven_all_nine_six_hub_no_leaf_mantel_cases
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hNoLeaf : ∀ p ∈ allNineSixHubs (G := G) H,
      bareContacts G (allNineSixHubs (G := G) H) p = 2) :
    let Qs : Finset {x : Fin 67 // x ∈ H} :=
      H.attach \ H.attach.filter (fun x => x.1 ∈ allNineSixHubs (G := G) H)
    Qs.card = 2 ∨
      (Qs.card = 3 ∧ ((bareHighGraph G H).induce (Qs : Set _)).edgeFinset.card = 2) ∨
      (Qs.card = 7 ∧ ((bareHighGraph G H).induce (Qs : Set _)).edgeFinset.card = 12) := by
  classical
  let P0 := allNineSixHubs (G := G) H
  have hP0sub : P0 ⊆ H := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hP0card : 6 ≤ P0.card := by
    simpa [P0, allNineSixHubs] using
      rank_eleven_all_grade_nine_six_spoke_hubs_at_least_six c hH hAlpha hSp hGrade
  have hCross (p : Fin 67) (hp : p ∈ P0) :
      bareContacts G (H \ P0) p = 1 := by
    have hpH := (mem_filter.mp hp).1
    have hp6 := (mem_filter.mp hp).2.2
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    have hTotal : bareContacts G H p = 3 := by
      have hCard := (bare_row_cut (G := G) (H := H) p).2
      rw [hGrade p hpH,hp6,hCard] at hCut
      exact by omega
    have hPart := bareContacts_partition (G := G) (I := H) (H := P0) p
    rw [Finset.inter_eq_right.mpr hP0sub] at hPart
    rw [hNoLeaf p hp] at hPart
    omega
  have hQdegree (q : Fin 67) (hq : q ∈ H \ P0) :
      4 ≤ bareContacts G H q := by
    have hqH := (mem_sdiff.mp hq).1
    have hqNotP : q ∉ P0 := (mem_sdiff.mp hq).2
    have hq6 : spokes G H q ≤ 5 := by
      have hcap := hSp q hqH
      by_contra hn
      have : spokes G H q = 6 := by omega
      exact hqNotP (mem_filter.mpr ⟨hqH,⟨hGrade q hqH,this⟩⟩)
    have hcut := (bare_row_cut (G := G) (H := H) q).1
    have hrow := (bare_row_cut (G := G) (H := H) q).2
    rw [hGrade q hqH] at hcut
    rw [hrow] at hcut
    omega
  have hPnonempty : P0.Nonempty := by
    have : 0 < P0.card := by omega
    exact card_pos.mp this
  obtain ⟨p,hp⟩ := hPnonempty
  have hpH := (mem_filter.mp hp).1
  have hp6 := (mem_filter.mp hp).2.2
  have hpPContacts : (P0.filter (Bare G p)).card = 2 := by
    simpa [bareContacts] using hNoLeaf p hp
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (P0.filter (Bare G p)).card)
  have hrP := (mem_filter.mp hr).1
  have hpr := (mem_filter.mp hr).2
  have hrH := (mem_filter.mp hrP).1
  have hr6 := (mem_filter.mp hrP).2.2
  obtain ⟨q₁,hq₁row,hq₁case,_,_,_⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hpH hp6
  obtain ⟨q₂,hq₂row,hq₂case,_,_,_⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hrH hr6
  have hq₁Q : q₁ ∈ H \ P0 := by
    refine mem_sdiff.mpr ⟨(mem_inter.mp hq₁row).2,?_⟩
    intro hqP
    have hq6 := (mem_filter.mp hqP).2.2
    rcases hq₁case with h3 | h4 <;> omega
  have hq₂Q : q₂ ∈ H \ P0 := by
    refine mem_sdiff.mpr ⟨(mem_inter.mp hq₂row).2,?_⟩
    intro hqP
    have hq6 := (mem_filter.mp hqP).2.2
    rcases hq₂case with h3 | h4 <;> omega
  have hne : q₁ ≠ q₂ := by
    intro he
    subst q₂
    have hpq : Bare G p q₁ := by simpa [bareRow] using (mem_inter.mp hq₁row).1
    have hrq : Bare G r q₁ := by simpa [bareRow] using (mem_inter.mp hq₂row).1
    have hprBare : Bare G p r := hpr
    exact hprBare.2 ⟨q₁,hpq.1.symm,hrq.1.symm⟩
  have hq₁degree : 5 ≤ bareContacts G H q₁ := by
    have hq₁H := (mem_sdiff.mp hq₁Q).1
    have hcut := (bare_row_cut (G := G) (H := H) q₁).1
    have hrow := (bare_row_cut (G := G) (H := H) q₁).2
    rw [hGrade q₁ hq₁H] at hcut
    rw [hrow] at hcut
    rcases hq₁case with h3 | h4 <;> omega
  have hq₂degree : 5 ≤ bareContacts G H q₂ := by
    have hq₂H := (mem_sdiff.mp hq₂Q).1
    have hcut := (bare_row_cut (G := G) (H := H) q₂).1
    have hrow := (bare_row_cut (G := G) (H := H) q₂).2
    rw [hGrade q₂ hq₂H] at hcut
    rw [hrow] at hcut
    rcases hq₂case with h3 | h4 <;> omega
  simpa [P0] using rank_eleven_bare_no_leaf_mantel_transfer
    hH hP0sub hP0card hCross hQdegree q₁ q₂ hq₁Q hq₂Q hne hq₁degree hq₂degree

#print axioms rank_eleven_all_nine_six_hub_no_leaf_mantel_cases

end Erdos151.Order67
