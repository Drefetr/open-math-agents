import Order67ThirteenHighElevenExceptionServedHubTerminal

/-! The exact selected high anchors in an exceptional hub's local ten force
the global (9,6)-hub population lower bounds. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

/-- A c=3 exception forces four other selected (9,6) hubs in its served
hub's terminal ten, while c=4 forces at least three. -/
theorem rank_eleven_exception_global_hub_population_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hp : p ∈ H) (hp6 : spokes G H p = 6) :
    ∃ q ∈ bareRow G p ∩ H, (spokes G H q = 3 ∨ spokes G H q = 4) ∧
      (spokes G H q = 3 → 5 ≤ (H.filter (fun x => spokes G H x = 6)).card) ∧
      (spokes G H q = 4 → 4 ≤ (H.filter (fun x => spokes G H x = 6)).card) := by
  obtain ⟨q,hq,hCase,_,_,_⟩ :=
    rank_eleven_all_grade_nine_nine_six_hub_exception_structure
      c hH hAlpha hSp hGrade hp hp6
  obtain ⟨J,hJ,_,_,_,hOld,hqJ,_,_,hThree,hFour⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hp hp6 hq hCase
  have hpNotJ : p ∉ J := by
    intro hpJ
    have hBare : Bare G p q := (mem_filter.mp (mem_inter.mp hq).1).2
    have hpq : p ≠ q := by
      intro he
      subst q
      exact G.irrefl hBare.1
    exact hJ hpJ hqJ hpq hBare.1
  let P := H.filter (fun x => spokes G H x = 6)
  have hpP : p ∈ P := mem_filter.mpr ⟨hp,hp6⟩
  have hPcard (S : Finset (Fin 67)) (hSsub : S ⊆ J ∩ H)
      (hScap : ∀ x ∈ S, spokes G H x = 6) (hSmin : 4 ≤ S.card) :
      5 ≤ P.card := by
    have hSsub' : S ⊆ P.erase p := by
      intro x hx
      have hxJH := hSsub hx
      have hxH := (mem_inter.mp hxJH).2
      have hx6 := hScap x hx
      have hxne : x ≠ p := by
        intro he
        subst x
        exact hpNotJ (mem_inter.mp hxJH).1
      exact mem_erase.mpr ⟨hxne,mem_filter.mpr ⟨hxH,hx6⟩⟩
    have hcard := card_le_card hSsub'
    have hErase := card_erase_of_mem hpP
    omega
  have hPcardThree (S : Finset (Fin 67)) (hSsub : S ⊆ J ∩ H)
      (hScap : ∀ x ∈ S, spokes G H x = 6) (hSmin : 3 ≤ S.card) :
      4 ≤ P.card := by
    have hSsub' : S ⊆ P.erase p := by
      intro x hx
      have hxJH := hSsub hx
      have hxH := (mem_inter.mp hxJH).2
      have hx6 := hScap x hx
      have hxne : x ≠ p := by
        intro he
        subst x
        exact hpNotJ (mem_inter.mp hxJH).1
      exact mem_erase.mpr ⟨hxne,mem_filter.mpr ⟨hxH,hx6⟩⟩
    have hcard := card_le_card hSsub'
    have hErase := card_erase_of_mem hpP
    omega
  refine ⟨q,hq,hCase,?_,?_⟩
  · intro hq3
    let S := (J ∩ H).filter (fun x => spokes G H x = 6)
    exact hPcard S (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
      (by rw [hThree hq3])
  · intro hq4
    let S := (J ∩ H).filter (fun x => spokes G H x = 6)
    exact hPcardThree S (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
      (hFour hq4)

#print axioms rank_eleven_exception_global_hub_population_lower

end Erdos151.Order67
