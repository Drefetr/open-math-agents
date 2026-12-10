import Order67PEmptySevenMixedIsolateTerminal

/-! Common inactive companion in the exceptional (2,2,2,0,0,0) case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_isolate_three_inactive_common_companion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let R := X.filter fun y => bareContacts G U y = 0
    let A := X.filter fun y => bareContacts G U y = 2
    ∀ z ∈ U, bareContacts G H z = 0 → R.card = 3 → A.Nonempty →
    ∃ q ∈ R, bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      (∀ p ∈ A, bareDegree G p = 10 ∧ spokes G H p = 6 ∧ ¬ G.Adj p q ∧
        ∀ r ∈ R.erase q, Bare G p r ∧ Bare G q r) := by
  intro U X R A z hz hz0 hR3 hA
  have hPair (p q r : Fin 67) (hpq : p ≠ q)
      (h : bareContacts G ({p,q} : Finset (Fin 67)) r = 2) :
      Bare G p r ∧ Bare G q r := by
    let F := ({p,q} : Finset (Fin 67)).filter (Bare G r)
    have hEq : F = {p,q} := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [card_pair hpq]; exact h.ge)
    have hp : p ∈ F := by rw [hEq]; simp
    have hq : q ∈ F := by rw [hEq]; simp
    exact ⟨⟨(mem_filter.mp hp).2.1.symm,
      fun ⟨c,hcp,hcr⟩ => (mem_filter.mp hp).2.2 ⟨c,hcr,hcp⟩⟩,
      ⟨(mem_filter.mp hq).2.1.symm,fun ⟨c,hcq,hcr⟩ => (mem_filter.mp hq).2.2 ⟨c,hcr,hcq⟩⟩⟩
  have hTerm (p : Fin 67) (hp : p ∈ A) :
      bareDegree G p = 10 ∧ spokes G H p = 6 ∧
      ∃ q ∈ R, ¬ G.Adj p q ∧ bareDegree G q = 9 ∧ spokes G H q = 7 ∧
        ∀ r ∈ R.erase q, Bare G p r ∧ Bare G q r := by
    obtain ⟨hpX,hp2⟩ := mem_filter.mp hp
    obtain ⟨hp10,hp6,q,hqX,hpq,hNot,hq0,hq9,hq7,hCross⟩ :=
      noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
        hCount z hz hz0 p hpX hp2
    refine ⟨hp10,hp6,q,mem_filter.mpr ⟨hqX,hq0⟩,hNot,hq9,hq7,?_⟩
    intro r hr
    obtain ⟨hrq,hrR⟩ := mem_erase.mp hr
    obtain ⟨hrX,hr0⟩ := mem_filter.mp hrR
    have hrp : r ≠ p := fun e => by subst r; omega
    have hrOut : r ∈ X \ ({p,q} : Finset (Fin 67)) := mem_sdiff.mpr ⟨hrX,by simp [hrp,hrq]⟩
    have hh := hCross r hrOut
    change bareContacts G ({p,q} : Finset (Fin 67)) r + bareContacts G U r = 2 at hh
    exact hPair p q r hpq (by omega)
  obtain ⟨p,hp⟩ := hA
  obtain ⟨_,_,q,hq,_,hq9,hq7,hqEdges⟩ := hTerm p hp
  refine ⟨q,hq,hq9,hq7,?_⟩
  intro a ha
  obtain ⟨ha10,ha6,b,hb,hab,_,_,hbEdges⟩ := hTerm a ha
  have he : b = q := by
    by_contra hbq
    have hSub : ({b,q} : Finset (Fin 67)) ⊆ R := insert_subset hb (singleton_subset_iff.mpr hq)
    obtain ⟨r,hr⟩ := card_pos.mp (by
      rw [card_sdiff_of_subset hSub,card_pair hbq,hR3]; decide :
      0 < (R \ ({b,q} : Finset (Fin 67))).card)
    obtain ⟨hrR,hrOut⟩ := mem_sdiff.mp hr
    have hrb : r ≠ b := fun h => hrOut (h ▸ mem_insert_self b {q})
    have hrq : r ≠ q := by
      intro he
      subst r
      exact hrOut (by simp)
    have hqb := (hqEdges b (mem_erase.mpr ⟨hbq,hb⟩)).2
    have hqr := (hqEdges r (mem_erase.mpr ⟨hrq,hrR⟩)).2
    have hbr := (hbEdges r (mem_erase.mpr ⟨hrb,hrR⟩)).2
    exact hqb.2 ⟨r,hqr.1.symm,hbr.1.symm⟩
  subst b
  exact ⟨ha10,ha6,hab,hbEdges⟩

#print axioms noP_seven_mixed_isolate_three_inactive_common_companion

end Erdos151.Order67.ThirteenHighThirteen
