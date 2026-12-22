import Order67ThirteenHighElevenSixHubIndependentFourShape
import Order67ThirteenHighElevenExceptionGlobalHubCount
import Order67ManyHighUpperGrades
import Order67TriangleFreeAtlasEightComplete

/-! In the exact six-hub case, three-spoke exceptions can serve at most two
hubs: each such hub demands an independent four-set in the induced hub graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

private def localSixNeighborSet (B : SimpleGraph (Fin 6)) [DecidableRel B.Adj]
    (v : Fin 6) : Finset (Fin 6) := Finset.univ.filter (B.Adj v)

/-- The ambient bare-edge relation itself is triangle-free: the third vertex
of a bare triangle would be a common neighbor of either of its edges. -/
theorem bare_edges_triangle_free {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b d : Fin n} (hab : Bare G a b) (hbd : Bare G b d) (hda : Bare G d a) :
    False := by
  exact hab.2 ⟨d,hda.1,hbd.1.symm⟩

theorem rank_eleven_exact_six_three_spoke_served_roots_card_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6) :
    ((H.filter (fun p => bareDegree G p = 9 ∧ spokes G H p = 6)).filter
      fun p => ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3).card ≤ 2 := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hPcard : P.card = 6 := hHub
  let label : Fin 6 ≃ P :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hPcard)).symm
  let B : SimpleGraph (Fin 6) := {
    Adj i j := Bare G (label i).val (label j).val
    symm := ⟨fun i j h => ⟨h.1.symm, fun ⟨w,hwi,hwj⟩ => h.2 ⟨w,hwj,hwi⟩⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  have hTri : AtlasTriangleFree B := by
    intro i j k hij hjk hki
    change Bare G (label i).val (label j).val at hij
    change Bare G (label j).val (label k).val at hjk
    change Bare G (label k).val (label i).val at hki
    exact bare_edges_triangle_free hij hjk hki
  let S := Finset.univ.filter (fun i : Fin 6 =>
    ∃ q ∈ bareRow G (label i).val ∩ H, spokes G H q = 3)
  have hDegree : ∀ i, 1 ≤ (localSixNeighborSet B i).card ∧
      (localSixNeighborSet B i).card ≤ 2 := by
    intro i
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
        (Finset.univ.filter (fun j : Fin 6 => B.Adj i j)).map label.toEmbedding =
          (Finset.univ.filter (fun x : P => Bare G p x.val)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨j,hij,hjx⟩
        subst x
        exact hij
      · intro hBare
        refine ⟨label.symm x, ?_, ?_⟩
        · change Bare G p (label (label.symm x)).val
          simpa using hBare
        · simp
    have hNbrCard :
        (Finset.univ.filter (fun j : Fin 6 => B.Adj i j)).card =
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
        have hxP : x ∈ P := mem_filter.mpr ⟨hxH,hGrade x hxH,hx6⟩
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
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxRow,hx6⟩⟩
      · obtain ⟨x,hxRow,hxne,hx6⟩ := hqFour hq4
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxRow,hx6⟩⟩
    change 1 ≤ (Finset.univ.filter (fun j : Fin 6 => B.Adj i j)).card ∧
      (Finset.univ.filter (fun j : Fin 6 => B.Adj i j)).card ≤ 2
    rw [hNbrCard,hNbrRowCard]
    exact ⟨hUlower,hUupper⟩
  have hSProfile : ∀ i ∈ S, ∃ A : Finset (Fin 6), A.card = 4 ∧ i ∉ A ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ B.Adj a b := by
    intro i hiS
    obtain ⟨q,hq,hq3⟩ := (mem_filter.mp hiS).2
    let p := (label i).val
    have hpP : p ∈ P := (label i).property
    have hpH : p ∈ H := (mem_filter.mp hpP).1
    have hp6 : spokes G H p = 6 := (mem_filter.mp hpP).2.2
    obtain ⟨J,hJ,_,_,_,_,hqJ,_,_,hThree,_⟩ :=
      rank_eleven_exception_served_hub_ten_profile
        c hH hAlpha hSp hGrade hpH hp6 hq (Or.inl hq3)
    have hpNotJ : p ∉ J := by
      intro hpJ
      have hpq : Bare G p q := by simpa [bareRow] using (mem_inter.mp hq).1
      have hpqne : p ≠ q := by
        intro he
        subst q
        exact G.irrefl hpq.1
      exact hJ hpJ hqJ hpqne hpq.1
    let T := (J ∩ H).filter (fun x => spokes G H x = 6)
    have hTcard : T.card = 4 := by simpa [T] using hThree hq3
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
    let eT : {x // x ∈ T} ↪ Fin 6 := {
      toFun := fun z => label.symm ⟨z.val,(mem_erase.mp (hTsub z.property)).2⟩
      inj' := by
        intro z w h
        have hp : (⟨z.val,(mem_erase.mp (hTsub z.property)).2⟩ : P) =
            ⟨w.val,(mem_erase.mp (hTsub w.property)).2⟩ := by
          simpa using congrArg label h
        have hv : z.val = w.val := congrArg (fun y : P => y.val) hp
        exact Subtype.ext hv }
    let A := Finset.univ.map eT
    have hAcard : A.card = 4 := by
      simp [A,Fintype.card_coe,hTcard]
    have hiNotA : i ∉ A := by
      intro hiA
      obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hiA
      have hz' : label.symm ⟨z.val,(mem_erase.mp (hTsub z.property)).2⟩ =
          label.symm ⟨p,hpP⟩ := by
        change label.symm ⟨z.val,(mem_erase.mp (hTsub z.property)).2⟩ = i at hz
        simpa [p] using hz
      have hzval : z.val = p := congrArg Subtype.val (label.symm.injective hz')
      have hzJ : z.val ∈ J := (mem_inter.mp (mem_filter.mp z.property).1).1
      have hpJ : p ∈ J := by simpa [hzval] using hzJ
      exact hpNotJ hpJ
    have hAind : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ B.Adj a b := by
      intro a ha b hb hab hadj
      obtain ⟨z,_,hza⟩ := Finset.mem_map.mp ha
      obtain ⟨w,_,hwb⟩ := Finset.mem_map.mp hb
      have hne : z.val ≠ w.val := by
        intro he
        apply hab
        calc
          a = eT z := hza.symm
          _ = eT w := congrArg eT (Subtype.ext he)
          _ = b := hwb
      have hzJ : z.val ∈ J := (mem_inter.mp (mem_filter.mp z.property).1).1
      have hwJ : w.val ∈ J := (mem_inter.mp (mem_filter.mp w.property).1).1
      have hBare : Bare G z.val w.val := by
        have hadj' : B.Adj (eT z) (eT w) := by rw [hza,hwb]; exact hadj
        change Bare G (label (label.symm
          ⟨z.val,(mem_erase.mp (hTsub z.property)).2⟩)).val
          (label (label.symm ⟨w.val,(mem_erase.mp (hTsub w.property)).2⟩)).val at hadj'
        simpa using hadj'
      exact hJ hzJ hwJ hne hBare.1
    exact ⟨A,hAcard,hiNotA,hAind⟩
  have hSbound := six_hub_independent_four_roots_card_le_two B hDegree S hSProfile
  let eP : P ↪ Fin 67 := Function.Embedding.subtype (fun p => p ∈ P)
  let e : Fin 6 ↪ Fin 67 := label.toEmbedding.trans eP
  have hMap : S.map e = P.filter
      (fun p => ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3) := by
    ext p
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hq,hEq⟩
      subst p
      have hqi : ∃ q ∈ bareRow G (label i).val ∩ H, spokes G H q = 3 := by
        simpa [S] using hq
      exact ⟨(label i).property,hqi⟩
    · rintro ⟨hpP,hq⟩
      refine ⟨label.symm ⟨p,hpP⟩,?_,?_⟩
      · simpa [S] using hq
      · simp [e,eP]
  have hcard : S.card =
      (P.filter (fun p => ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3)).card := by
    rw [← card_map,hMap]
  change (P.filter (fun p => ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3)).card ≤ 2
  omega

#print axioms rank_eleven_exact_six_three_spoke_served_roots_card_le_two

/-- In a genuine c=4 terminal ten, the selected six-spoke hubs include all
bare hub-neighbors of the served root. They form an independent set of size
at least three, omitting the root itself. -/
theorem rank_eleven_exact_six_c4_terminal_hub_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6)
    {p q : Fin 67}
    (hp : p ∈ H) (hp6 : spokes G H p = 6)
    (hq : q ∈ bareRow G p ∩ H) (hq4 : spokes G H q = 4) :
    ∃ T : Finset (Fin 67),
      T ⊆ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).erase p ∧
      3 ≤ T.card ∧ T.card ≤ 4 ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Bare G x y) ∧
      (∀ x ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6),
        Bare G p x → x ∈ T) := by
  obtain ⟨J,hJ,_,_,hWidth,hOld,hqJ,_,_,_,hFour⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hp hp6 hq (Or.inr hq4)
  have hpNotJ : p ∉ J := by
    intro hpJ
    have hpq : Bare G p q := by simpa [bareRow] using (mem_inter.mp hq).1
    have hpqne : p ≠ q := by
      intro he
      subst q
      exact G.irrefl hpq.1
    exact hJ hpJ hqJ hpqne hpq.1
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let T := (J ∩ H).filter (fun x => spokes G H x = 6)
  have hTcard : 3 ≤ T.card := by simpa [T] using hFour hq4
  have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,(mem_inter.mp hq).2⟩
  have hTsubErase : T ⊆ (J ∩ H).erase q := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hx6 := (mem_filter.mp hx).2
    have hxne : x ≠ q := by intro he; subst x; omega
    exact mem_erase.mpr ⟨hxne,hxJH⟩
  have hTupper : T.card ≤ 4 := by
    have hcard := card_le_card hTsubErase
    rw [card_erase_of_mem hqJH,hWidth] at hcard
    omega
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
  have hTind : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Bare G x y := by
    intro x hx y hy hne hxy
    have hxJ := (mem_inter.mp (mem_filter.mp hx).1).1
    have hyJ := (mem_inter.mp (mem_filter.mp hy).1).1
    exact hJ hxJ hyJ hne hxy.1
  have hNeighbors : ∀ x ∈ P, Bare G p x → x ∈ T := by
    intro x hxP hpx
    have hxH := (mem_filter.mp hxP).1
    have hx6 := (mem_filter.mp hxP).2.2
    have hxrow : x ∈ bareRow G p := by simpa [bareRow] using hpx
    have hxne : x ≠ q := by
      intro he
      subst x
      omega
    have hxrowH : x ∈ bareRow G p ∩ H := mem_inter.mpr ⟨hxrow,hxH⟩
    have hxJ : x ∈ J := hOld hxrowH
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hx6⟩
  exact ⟨T,by simpa [P] using hTsub,hTcard,hTupper,hTind,
    by simpa [P] using hNeighbors⟩

#print axioms rank_eleven_exact_six_c4_terminal_hub_neighbors

end Erdos151.Order67
