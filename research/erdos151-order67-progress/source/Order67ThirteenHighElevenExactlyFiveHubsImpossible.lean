import Order67ThirteenHighElevenExceptionGlobalHubCount
import Order67ThirteenHighElevenFiveHubShapeCheck
import Order67ManyHighUpperGrades
import Order67ThirteenHighElevenExactlyFourHubsImpossible

/-! The five-hub case is ruled out by the triangle-free degree profile of
the bare graph induced on the (9,6) hubs. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem rank_eleven_exactly_five_nine_six_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 5) :
    False := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hPcard : P.card = 5 := hHub
  let label : Fin 5 ≃ P :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hPcard)).symm
  let B : SimpleGraph (Fin 5) := {
    Adj i j := Bare G (label i).val (label j).val
    symm := ⟨fun i j h => ⟨h.1.symm, fun hz => by
      rcases hz with ⟨w,hwi,hwj⟩
      exact h.2 ⟨w,hwj,hwi⟩⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  have hTri : AtlasTriangleFree B := by
    intro i j k hij hjk hki
    change Bare G (label i).val (label j).val at hij
    change Bare G (label j).val (label k).val at hjk
    change Bare G (label k).val (label i).val at hki
    exact hij.2 ⟨(label k).val,hki.1,hjk.1.symm⟩
  have hProfile : FiveHubSimpleProfile B := by
    constructor
    · intro i
      let p := (label i).val
      have hpP : p ∈ P := (label i).property
      have hpH : p ∈ H := (mem_filter.mp hpP).1
      have hp6 : spokes G H p = 6 := (mem_filter.mp hpP).2.2
      obtain ⟨q,hq,hqCase,hqAtLeast,hqThree,hqFour⟩ :=
        rank_eleven_all_grade_nine_nine_six_hub_exception_structure
          c hH hAlpha hSp hGrade hpH hp6
      have hRowCard : (bareRow G p ∩ H).card = 3 := by
        have hcut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) p).1
        change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hcut
        have hpGrade := hGrade p hpH
        omega
      have hqNotSix : spokes G H q ≠ 6 := by
        rcases hqCase with hq3 | hq4 <;> omega
      have hNbrMap :
          (Finset.univ.filter (fun j : Fin 5 => B.Adj i j)).map label.toEmbedding =
            (Finset.univ.filter (fun x : P => Bare G p x.val)) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨j,hij,hjx⟩
          have hj : label j = x := hjx
          subst x
          exact hij
        · intro hBare
          refine ⟨label.symm x, ?_, ?_⟩
          · change Bare G p (label (label.symm x)).val
            simpa using hBare
          · simp
      have hNbrCard :
          (Finset.univ.filter (fun j : Fin 5 => B.Adj i j)).card =
            (Finset.univ.filter (fun x : P => Bare G p x.val)).card := by
        rw [← card_map, hNbrMap]
      let eP : P ↪ Fin 67 := Function.Embedding.subtype (fun x => x ∈ P)
      have hPMap :
          (Finset.univ.filter (fun x : P => Bare G p x.val)).map eP =
            ((bareRow G p ∩ H).filter (fun x => spokes G H x = 6)) := by
        ext x
        simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨y,hy,rfl⟩
          have hyP := y.property
          simp only [P, mem_filter] at hyP
          have hrow : y.val ∈ bareRow G p := by simpa [bareRow] using hy
          exact ⟨mem_inter.mpr ⟨hrow,hyP.1⟩,hyP.2.2⟩
        · rintro ⟨hxRow,hx6⟩
          have hxH := (mem_inter.mp hxRow).2
          have hxP : x ∈ P := by
            apply mem_filter.mpr
            exact ⟨hxH,hGrade x hxH,hx6⟩
          refine ⟨⟨x,hxP⟩, ?_, rfl⟩
          have hBare : Bare G p x := by
            have hxBare : x ∈ bareRow G p := (mem_inter.mp hxRow).1
            simpa [bareRow] using hxBare
          exact hBare
      have hNbrRowCard :
          (Finset.univ.filter (fun x : P => Bare G p x.val)).card =
            ((bareRow G p ∩ H).filter (fun x => spokes G H x = 6)).card := by
        rw [← card_map, hPMap]
      have hUupper :
          ((bareRow G p ∩ H).filter (fun x => spokes G H x = 6)).card ≤ 2 := by
        have hSub : (bareRow G p ∩ H).filter (fun x => spokes G H x = 6) ⊆
            (bareRow G p ∩ H).erase q := by
          intro x hx
          have hxRow := (mem_filter.mp hx).1
          have hx6 := (mem_filter.mp hx).2
          have hxne : x ≠ q := by
            intro he
            subst x
            exact hqNotSix hx6
          exact mem_erase.mpr ⟨hxne,hxRow⟩
        have hle := card_le_card hSub
        have hErase : ((bareRow G p ∩ H).erase q).card = 2 := by
          rw [card_erase_of_mem hq,hRowCard]
        rw [hErase] at hle
        exact hle
      have hUlower :
          1 ≤ ((bareRow G p ∩ H).filter (fun x => spokes G H x = 6)).card := by
        rcases hqCase with hq3 | hq4
        · have hAll := hqThree hq3
          have hRowMinus : 0 < ((bareRow G p ∩ H).erase q).card := by
            rw [card_erase_of_mem hq,hRowCard]
            omega
          obtain ⟨x,hx⟩ := card_pos.mp hRowMinus
          have hxRow := (mem_erase.mp hx).2
          have hxne := (mem_erase.mp hx).1
          have hx6 := hAll x hxRow hxne
          have hxU : x ∈ (bareRow G p ∩ H).filter (fun z => spokes G H z = 6) :=
            mem_filter.mpr ⟨hxRow,hx6⟩
          exact card_pos.mpr ⟨x,hxU⟩
        · obtain ⟨x,hxRow,hxne,hx6⟩ := hqFour hq4
          have hxU : x ∈ (bareRow G p ∩ H).filter (fun z => spokes G H z = 6) :=
            mem_filter.mpr ⟨hxRow,hx6⟩
          exact card_pos.mpr ⟨x,hxU⟩
      change 1 ≤ (Finset.univ.filter (fun j : Fin 5 => B.Adj i j)).card ∧
        (Finset.univ.filter (fun j : Fin 5 => B.Adj i j)).card ≤ 2
      rw [hNbrCard, hNbrRowCard]
      exact ⟨hUlower,hUupper⟩
    · intro i
      let p := (label i).val
      have hpP : p ∈ P := (label i).property
      have hpH : p ∈ H := (mem_filter.mp hpP).1
      have hp6 : spokes G H p = 6 := (mem_filter.mp hpP).2.2
      obtain ⟨q,hq,hqCase,_,_⟩ :=
        rank_eleven_all_grade_nine_nine_six_hub_exception_structure
          c hH hAlpha hSp hGrade hpH hp6
      obtain ⟨J,hJ,_,_,_,_,hqJ,_,_,hThree,hFour⟩ :=
        rank_eleven_exception_served_hub_ten_profile
          c hH hAlpha hSp hGrade hpH hp6 hq hqCase
      have hpNotJ : p ∉ J := by
        intro hpJ
        have hpq : Bare G p q := (mem_filter.mp (mem_inter.mp hq).1).2
        have hpqNe : p ≠ q := by
          intro he
          subst q
          exact G.irrefl hpq.1
        exact hJ hpJ hqJ hpqNe hpq.1
      let T := (J ∩ H).filter (fun x => spokes G H x = 6)
      have hTLower : 3 ≤ T.card := by
        rcases hqCase with hq3 | hq4
        · have hEq := hThree hq3
          simp [T] at hEq ⊢
          omega
        · have hge := hFour hq4
          simpa [T] using hge
      have hTsub : T ⊆ P.erase p := by
        intro x hx
        have hxJH := (mem_filter.mp hx).1
        have hxH := (mem_inter.mp hxJH).2
        have hx6 := (mem_filter.mp hx).2
        have hxP : x ∈ P := mem_filter.mpr ⟨hxH,hGrade x hxH,hx6⟩
        have hxne : x ≠ p := by
          intro he
          subst x
          exact hpNotJ (mem_inter.mp hxJH).1
        exact mem_erase.mpr ⟨hxne,hxP⟩
      have hTthree : ∃ U ⊆ T, U.card = 3 := Finset.exists_subset_card_eq hTLower
      obtain ⟨U,hUT,hUcard⟩ := hTthree
      obtain ⟨a,b,d,hab,hac,hbc,hUeq⟩ := Finset.card_eq_three.mp hUcard
      have haT : a ∈ T := hUT (by simp [hUeq])
      have hbT : b ∈ T := hUT (by simp [hUeq])
      have hdT : d ∈ T := hUT (by simp [hUeq])
      have haErase := hTsub haT
      have hbErase := hTsub hbT
      have hdErase := hTsub hdT
      have haP := (mem_erase.mp haErase).2
      have hbP := (mem_erase.mp hbErase).2
      have hdP := (mem_erase.mp hdErase).2
      have haJ : a ∈ J := (mem_inter.mp (mem_filter.mp haT).1).1
      have hbJ : b ∈ J := (mem_inter.mp (mem_filter.mp hbT).1).1
      have hdJ : d ∈ J := (mem_inter.mp (mem_filter.mp hdT).1).1
      refine ⟨label.symm ⟨a, haP⟩, label.symm ⟨b, hbP⟩, label.symm ⟨d, hdP⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro he; apply hab; exact congrArg Subtype.val (label.symm.injective he)
      · intro he; apply hac; exact congrArg Subtype.val (label.symm.injective he)
      · intro he; apply hbc; exact congrArg Subtype.val (label.symm.injective he)
      · intro he
        have he' := congrArg label he
        have : p = a := by simpa [p] using congrArg Subtype.val he'
        exact (mem_erase.mp haErase).1 this.symm
      · intro he
        have he' := congrArg label he
        have : p = b := by simpa [p] using congrArg Subtype.val he'
        exact (mem_erase.mp hbErase).1 this.symm
      · intro he
        have he' := congrArg label he
        have : p = d := by simpa [p] using congrArg Subtype.val he'
        exact (mem_erase.mp hdErase).1 this.symm
      · intro hadj
        have hrel : Bare G a b := by
          change Bare G (label (label.symm ⟨a,haP⟩)).val
            (label (label.symm ⟨b,hbP⟩)).val at hadj
          simpa using hadj
        exact hJ haJ hbJ (fun he => hab he) hrel.1
      · intro hadj
        have hrel : Bare G a d := by
          change Bare G (label (label.symm ⟨a,haP⟩)).val
            (label (label.symm ⟨d,hdP⟩)).val at hadj
          simpa using hadj
        exact hJ haJ hdJ (fun he => hac he) hrel.1
      · intro hadj
        have hrel : Bare G b d := by
          change Bare G (label (label.symm ⟨b,hbP⟩)).val
            (label (label.symm ⟨d,hdP⟩)).val at hadj
          simpa using hadj
        exact hJ hbJ hdJ (fun he => hbc he) hrel.1
  exact five_hub_triangle_free_profile_impossible B hTri hProfile

theorem rank_eleven_all_grade_nine_six_spoke_hubs_at_least_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9) :
    6 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  have hFive := rank_eleven_all_grade_nine_six_spoke_hubs_at_least_five
    c hH hAlpha hSp hGrade
  by_contra hn
  have hEq : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 5 := by omega
  exact rank_eleven_exactly_five_nine_six_hubs_impossible c hH hAlpha hSp hGrade hEq

#print axioms rank_eleven_exactly_five_nine_six_hubs_impossible
#print axioms rank_eleven_all_grade_nine_six_spoke_hubs_at_least_six

end Erdos151.Order67
