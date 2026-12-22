import Order67ThirteenHighElevenSixHubLeafRows
import Order67BareContactParity

/-! A six-hub cycle is excluded by the actual high-row incidence counts and
the parity of the seven exceptional high vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

private theorem bareSymm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

/-- In a triangle-free bare graph on seven vertices, at most three vertices
can have four or more bare contacts inside those seven vertices. -/
theorem bare_seven_support_high_degree_card_le_three
    {G : SimpleGraph (Fin 67)} {E : Finset (Fin 67)} (hE : E.card = 7) :
    (E.filter (fun x => 4 ≤ bareContacts G E x)).card ≤ 3 := by
  let S := E.filter (fun x => 4 ≤ bareContacts G E x)
  have hNoEdge : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Bare G x y := by
    intro x hx y hy hxy hBare
    let X := E.filter (Bare G x)
    let Y := E.filter (Bare G y)
    have hDisj : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro z hzX hzY
      have hxz := (mem_filter.mp hzX).2
      have hyz := (mem_filter.mp hzY).2
      exact hBare.2 ⟨z,hxz.1.symm,hyz.1.symm⟩)
    have hXcard : X.card = bareContacts G E x := by rfl
    have hYcard : Y.card = bareContacts G E y := by rfl
    have hXlow : 4 ≤ X.card := by rw [hXcard]; exact (mem_filter.mp hx).2
    have hYlow : 4 ≤ Y.card := by rw [hYcard]; exact (mem_filter.mp hy).2
    have hXYsub : X ∪ Y ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
    have hXYcard := card_le_card hXYsub
    rw [card_union_of_disjoint hDisj] at hXYcard
    omega
  have hSind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Bare G x y := hNoEdge
  by_contra! hLarge
  have hSbig : 4 ≤ S.card := hLarge
  have hOutside (x : Fin 67) (hx : x ∈ S) :
      bareContacts G E x ≤ (E \ S).card := by
    have hSub : (E.filter (Bare G x)) ⊆ E \ S := by
      intro y hy
      have hyE := (mem_filter.mp hy).1
      apply mem_sdiff.mpr
      refine ⟨hyE,?_⟩
      intro hyS
      have hne : y ≠ x := by
        intro he
        subst y
        exact (G.irrefl ((mem_filter.mp hy).2).1)
      exact hSind x hx y hyS hne.symm ((mem_filter.mp hy).2)
    have hcard := card_le_card hSub
    change bareContacts G E x ≤ (E \ S).card
    simpa [bareContacts] using hcard
  have hle : (E \ S).card ≤ 3 := by
    rw [card_sdiff_of_subset (show S ⊆ E from filter_subset _ _),hE]
    omega
  have hContr : 4 ≤ (E \ S).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    have hxS : x ∈ S := hx
    have hxHigh := (mem_filter.mp hxS).2
    exact le_trans hxHigh (hOutside x hxS)
  omega

/-- The original exact-six lane cannot have a six-cycle as its induced bare
hub graph. `hPAlpha` is the actual C6 independent-set bound. -/
theorem rank_eleven_exact_six_hub_cycle_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6)
    (hPdegree : ∀ p ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6),
      ((H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).filter
        (Bare G p)).card = 2)
    (hPAlpha : ∀ A : Finset (Fin 67),
      A ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y) → A.card ≤ 3) :
    False := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let E := H \ P
  have hPcard : P.card = 6 := hHub
  have hPsub : P ⊆ H := filter_subset _ _
  have hEcard : E.card = 7 := by
    change (H \ P).card = 7
    rw [card_sdiff_of_subset hPsub,hH,hPcard]
  have hProw (p : Fin 67) (hp : p ∈ P) :
      (P.filter (Bare G p)).card = 2 := by
    exact hPdegree p hp
  have hRowCard (p : Fin 67) (hp : p ∈ P) :
      (bareRow G p ∩ H).card = 3 := by
    have hpH := (mem_filter.mp hp).1
    have hp6 := (mem_filter.mp hp).2.2
    have hcut := (bare_row_cut (G := G) (H := H) p).1
    change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hcut
    have hpGrade := hGrade p hpH
    omega
  have hUeq (p : Fin 67) (hp : p ∈ P) :
      ((bareRow G p ∩ H).filter (fun x => spokes G H x = 6)) =
        P.filter (Bare G p) := by
    ext x
    constructor
    · intro hx
      have hxR := (mem_filter.mp hx).1
      have hxBare : Bare G p x := by
        simpa [bareRow] using (mem_inter.mp hxR).1
      have hxH := (mem_inter.mp hxR).2
      have hx6 := (mem_filter.mp hx).2
      have hxP : x ∈ P := mem_filter.mpr ⟨hxH,⟨hGrade x hxH,hx6⟩⟩
      exact mem_filter.mpr ⟨hxP,hxBare⟩
    · intro hx
      have hxP := (mem_filter.mp hx).1
      have hxBare := (mem_filter.mp hx).2
      have hxH := (mem_filter.mp hxP).1
      have hx6 := (mem_filter.mp hxP).2.2
      have hxrow : x ∈ bareRow G p := by simpa [bareRow] using hxBare
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxrow,hxH⟩,hx6⟩
  have hExceptionContact (p : Fin 67) (hp : p ∈ P) :
      ∃ q ∈ bareRow G p ∩ H, (spokes G H q = 3 ∨ spokes G H q = 4) ∧
        ∀ x ∈ bareRow G p ∩ H, x ≠ q → spokes G H x = 6 := by
    have hpH := (mem_filter.mp hp).1
    have hp6 := (mem_filter.mp hp).2.2
    obtain ⟨q,hq,hqCase,_,hqThree,_⟩ :=
      rank_eleven_all_grade_nine_nine_six_hub_exception_structure
        c hH hAlpha hSp hGrade hpH hp6
    have hqNotP : q ∉ P := by
      intro hqP
      have hq6 := (mem_filter.mp hqP).2.2
      rcases hqCase with h3 | h4 <;> omega
    let R := bareRow G p ∩ H
    let U := R.filter (fun y => spokes G H y = 6)
    have hqR : q ∈ R := hq
    have hqU : q ∉ U := by
      intro hqU
      have hq6 := (mem_filter.mp hqU).2
      exact hqNotP (mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hqU).1).2,
        ⟨hGrade q (mem_inter.mp (mem_filter.mp hqU).1).2,hq6⟩⟩)
    have hUsub : U ⊆ R.erase q := by
      intro y hy
      have hyR := (mem_filter.mp hy).1
      have hyne : y ≠ q := by intro he; subst y; exact hqU hy
      exact mem_erase.mpr ⟨hyne,hyR⟩
    have hRowRestCard : (R.erase q).card = 2 := by
      rw [card_erase_of_mem hqR,hRowCard p hp]
    have hUcard : U.card = 2 := by
      simpa [U,R] using (hUeq p hp).symm ▸ hProw p hp
    have hCardDiff : (R.erase q \ U).card = 0 := by
      rw [card_sdiff_of_subset hUsub,hRowRestCard,hUcard]
    refine ⟨q,hq,hqCase,?_⟩
    intro x hx hxne
    have hxNotDiff : x ∈ R.erase q := mem_erase.mpr ⟨hxne,hx⟩
    have hxU : x ∈ U := by
      by_contra hxU
      have hxDiff : x ∈ R.erase q \ U := mem_sdiff.mpr ⟨hxNotDiff,hxU⟩
      have hEmpty := card_eq_zero.mp hCardDiff
      rw [hEmpty] at hxDiff
      simpa using hxDiff
    exact (mem_filter.mp hxU).2
  have hNoThreeContact (p : Fin 67) (hp : p ∈ P) (q : Fin 67)
      (hq : q ∈ bareRow G p ∩ H) (hq3 : spokes G H q = 3) : False := by
    obtain ⟨J,hJ,_,_,_,hOld,hqJ,_,_,hThree,_⟩ :=
      rank_eleven_exception_served_hub_ten_profile
        c hH hAlpha hSp hGrade (mem_filter.mp hp).1 (mem_filter.mp hp).2.2
        hq (Or.inl hq3)
    have hpNotJ : p ∉ J := by
      intro hpJ
      have hpq : Bare G p q := by simpa [bareRow] using (mem_inter.mp hq).1
      have hpqne : p ≠ q := by intro he; subst q; exact G.irrefl hpq.1
      exact hJ hpJ hqJ hpqne hpq.1
    let T := (J ∩ H).filter (fun x => spokes G H x = 6)
    have hTcard : T.card = 4 := by simpa [T] using hThree hq3
    have hTsub : T ⊆ P.erase p := by
      intro x hx
      have hxJH := (mem_filter.mp hx).1
      have hxH := (mem_inter.mp hxJH).2
      have hx6 := (mem_filter.mp hx).2
      have hxP : x ∈ P := mem_filter.mpr ⟨hxH, And.intro (hGrade x hxH) hx6⟩
      have hxne : x ≠ p := by intro he; subst x; exact hpNotJ (mem_inter.mp hxJH).1
      exact mem_erase.mpr ⟨hxne,hxP⟩
    have hTind : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Bare G x y := by
      intro x hx y hy hne hxy
      have hxJ := (mem_inter.mp (mem_filter.mp hx).1).1
      have hyJ := (mem_inter.mp (mem_filter.mp hy).1).1
      exact hJ hxJ hyJ hne hxy.1
    have hCard := hPAlpha T (by
      intro x hx
      exact (mem_erase.mp (hTsub hx)).2) hTind
    rw [hTcard] at hCard
    omega
  have hPexception (p : Fin 67) (hp : p ∈ P) (q : Fin 67)
      (hq : q ∈ bareRow G p ∩ H) (hqp : q ∈ E) : spokes G H q = 4 := by
    obtain ⟨q0,hq0,hCase,hRest⟩ := hExceptionContact p hp
    have hqEq : q = q0 := by
      by_contra hne
      have hq6 : spokes G H q = 6 := hRest q hq hne
      have hqH := (mem_inter.mp hq).2
      have hqP : q ∈ P := mem_filter.mpr ⟨hqH,⟨hGrade q hqH,hq6⟩⟩
      exact (mem_sdiff.mp hqp).2 hqP
    subst q
    rcases hCase with h3 | h4
    · exact False.elim (hNoThreeContact p hp q0 hq0 h3)
    · exact h4

  have hPne : ∃ p, p ∈ P := by
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
    exact ⟨p,hp⟩
  have hActive : ∃ q ∈ E, spokes G H q = 4 := by
    obtain ⟨p,hp⟩ := hPne
    obtain ⟨q,hq,hcase, _⟩ := hExceptionContact p hp
    have hqP : q ∉ P := by
      intro hqP
      have hq6 := (mem_filter.mp hqP).2.2
      rcases hcase with h3 | h4 <;> omega
    have hqE : q ∈ E := mem_sdiff.mpr ⟨(mem_inter.mp hq).2,hqP⟩
    exact ⟨q,hqE,hPexception p hp q hq hqE⟩

  have hPcontacts_le_three (q : Fin 67) (hq : q ∈ E) :
      bareContacts G P q ≤ 3 := by
    let U := P.filter (Bare G q)
    have hUind : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Bare G x y := by
      intro x hx y hy hne hxy
      have hxq := (mem_filter.mp hx).2
      have hyq := (mem_filter.mp hy).2
      exact hxy.2 ⟨q,hxq.1,hyq.1⟩
    have hUle := hPAlpha U (filter_subset _ _) hUind
    simpa [U,bareContacts] using hUle

  have hRowsplit (q : Fin 67) :
      bareContacts G P q + bareContacts G E q = bareContacts G H q := by
    have h := bareContacts_partition (G := G) (I := H) (H := P) q
    have hHP : H ∩ P = P := inter_eq_right.mpr hPsub
    have hHE : H \ P = E := rfl
    rw [hHE,hHP] at h
    omega

  have hContactRow (q : Fin 67) (hq : q ∈ H) :
      bareContacts G H q + spokes G H q = 9 := by
    have hcut := (bare_row_cut (G := G) (H := H) q).1
    rw [hGrade q hq] at hcut
    have hrowEq : bareRow G q ∩ H = H.filter (Bare G q) := by
      ext x
      simp [bareRow, and_comm]
    rw [hrowEq] at hcut
    simpa [bareContacts] using hcut

  have hSpokeRange (q : Fin 67) (hq : q ∈ E) :
      3 ≤ spokes G H q ∧ spokes G H q ≤ 5 := by
    have hqH := (mem_sdiff.mp hq).1
    have hqNotP : q ∉ P := (mem_sdiff.mp hq).2
    have hqNot6 : spokes G H q ≠ 6 := by
      intro hq6
      exact hqNotP (mem_filter.mpr ⟨hqH,⟨hGrade q hqH,hq6⟩⟩)
    have hqCap := hSp q hqH
    have hrow := hContactRow q hqH
    have hsplit := hRowsplit q
    have hdE : bareContacts G E q ≤ 6 := by
      have hsub : E.filter (Bare G q) ⊆ E.erase q := by
        intro x hx
        have hxE := (mem_filter.mp hx).1
        have hxne : x ≠ q := by
          intro he
          subst x
          exact G.irrefl ((mem_filter.mp hx).2).1
        exact mem_erase.mpr ⟨hxne,hxE⟩
      have hc := card_le_card hsub
      have herase : (E.erase q).card = 6 := by
        rw [card_erase_of_mem hq,hEcard]
      change bareContacts G E q ≤ 6
      rw [← herase]
      simpa [bareContacts] using hc
    by_cases hd : bareContacts G P q = 0
    · constructor <;> omega
    · have hpos : 0 < bareContacts G P q := Nat.pos_of_ne_zero hd
      obtain ⟨p,hp⟩ := card_pos.mp (by simpa [bareContacts] using hpos)
      have hpP := (mem_filter.mp hp).1
      have hpq := (mem_filter.mp hp).2
      have hpqBare : Bare G p q := by
        exact ⟨hpq.1.symm, fun ⟨z,hzq,hzp⟩ => hpq.2 ⟨z,hzp,hzq⟩⟩
      have hqrow : q ∈ bareRow G p ∩ H :=
        mem_inter.mpr ⟨by simpa [bareRow] using hpqBare,(mem_sdiff.mp hq).1⟩
      have hq4 := hPexception p hpP q hqrow hq
      constructor <;> omega

  have hAllExceptionalSpokes (q : Fin 67) (hq : q ∈ E) :
      spokes G H q = 4 ∨ spokes G H q = 5 := by
    have hrange := hSpokeRange q hq
    by_cases hd : bareContacts G P q = 0
    · have hqNot3 : spokes G H q ≠ 3 := by
        intro hq3
        have hrow := hContactRow q (mem_sdiff.mp hq).1
        have hsplit := hRowsplit q
        have hdE : bareContacts G E q = 6 := by omega
        have hNhood : E.filter (Bare G q) = E.erase q := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            have hxE := (mem_filter.mp hx).1
            have hxne : x ≠ q := by
              intro he
              subst x
              exact G.irrefl ((mem_filter.mp hx).2).1
            exact mem_erase.mpr ⟨hxne,hxE⟩
          · have hc : (E.filter (Bare G q)).card = 6 := by
              simpa [bareContacts] using hdE
            rw [hc,card_erase_of_mem hq,hEcard]
        obtain ⟨r,hr,hr4⟩ := hActive
        have hrne : r ≠ q := by
          intro he
          subst r
          omega
        have hqr0 : Bare G q r :=
          (mem_filter.mp (hNhood.symm ▸
            (mem_erase.mpr ⟨hrne,hr⟩))).2
        have hrN : Bare G r q := bareSymm hqr0
        have hNeighborBound : bareContacts G E r ≤ 1 := by
          have hsub : E.filter (Bare G r) ⊆ ({q} : Finset (Fin 67)) := by
            intro x hx
            have hxE := (mem_filter.mp hx).1
            have hrx := (mem_filter.mp hx).2
            by_contra hneq
            have hxne : x ≠ q := by simpa using hneq
            have hxN : Bare G q x :=
              (mem_filter.mp (hNhood.symm ▸
                (mem_erase.mpr ⟨hxne,hxE⟩))).2
            exact hxN.2 ⟨r,hrN.1,hrx.1⟩
          have hc := card_le_card hsub
          change bareContacts G E r ≤ 1
          simpa [bareContacts] using hc
        have hrowr := hContactRow r (mem_sdiff.mp hr).1
        have hsplitr := hRowsplit r
        have hdPr := hPcontacts_le_three r hr
        omega
      have hlow := hrange.1
      have hhigh := hrange.2
      omega
    · have hpContact : ∃ p ∈ P, Bare G p q := by
        have hpos : 0 < bareContacts G P q := Nat.pos_of_ne_zero hd
        obtain ⟨p,hp⟩ := card_pos.mp (by simpa [bareContacts] using hpos)
        exact ⟨p,(mem_filter.mp hp).1,bareSymm (mem_filter.mp hp).2⟩
      obtain ⟨p,hp,hpq⟩ := hpContact
      have hqrow : q ∈ bareRow G p ∩ H := by
        exact mem_inter.mpr ⟨by simpa [bareRow] using hpq,(mem_sdiff.mp hq).1⟩
      exact Or.inl (hPexception p hp q hqrow hq)

  have hFiveInactive (q : Fin 67) (hq : q ∈ E) (hq5 : spokes G H q = 5) :
      bareContacts G P q = 0 := by
    by_contra hd
    have hpos : 0 < bareContacts G P q := Nat.pos_of_ne_zero hd
    obtain ⟨p,hp⟩ := card_pos.mp (by simpa [bareContacts] using hpos)
    have hpP := (mem_filter.mp hp).1
    have hpq := (mem_filter.mp hp).2
    have hpqBare : Bare G p q := bareSymm hpq
    have hqrow : q ∈ bareRow G p ∩ H :=
      mem_inter.mpr ⟨by simpa [bareRow] using hpqBare,(mem_sdiff.mp hq).1⟩
    have hq4 := hPexception p hpP q hqrow hq
    omega

  have hEdegree4 (q : Fin 67) (hq : q ∈ E) (hq4 : spokes G H q = 4) :
      bareContacts G E q = 5 - bareContacts G P q := by
    have hrow := hContactRow q (mem_sdiff.mp hq).1
    have hsplit := hRowsplit q
    omega
  have hEdegree5 (q : Fin 67) (hq : q ∈ E) (hq5 : spokes G H q = 5) :
      bareContacts G E q = 4 := by
    have hrow := hContactRow q (mem_sdiff.mp hq).1
    have hsplit := hRowsplit q
    have hdP := hFiveInactive q hq hq5
    omega

  have hCrossTotal : (∑ q ∈ E, bareContacts G P q) = 6 := by
    rw [sum_bareContacts_comm]
    have hEach (p : Fin 67) (hp : p ∈ P) : bareContacts G E p = 1 := by
      have hrow := hContactRow p (mem_filter.mp hp).1
      have hp6 := (mem_filter.mp hp).2.2
      have hsplit := hRowsplit p
      have hpProw := hProw p hp
      have hpProw' : bareContacts G P p = 2 := by
        simpa [bareContacts] using hpProw
      omega
    calc
      (∑ p ∈ P, bareContacts G E p) = ∑ p ∈ P, (1 : ℕ) := by
        apply sum_congr rfl
        intro p hp
        exact hEach p hp
      _ = P.card := by simp
      _ = 6 := hPcard

  let Bad := E.filter (fun q => 2 ≤ bareContacts G P q)
  have hBadBound : Bad.card ≤ 3 := by
    have hterm (q : Fin 67) (hq : q ∈ Bad) :
      2 ≤ bareContacts G P q := by
      have hqE := (mem_filter.mp hq).1
      have hq4or5 := hAllExceptionalSpokes q hqE
      exact (mem_filter.mp hq).2
    have hLower : 2 * Bad.card ≤ ∑ q ∈ Bad, bareContacts G P q := by
      calc
        2 * Bad.card = ∑ q ∈ Bad, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ q ∈ Bad, bareContacts G P q := sum_le_sum fun q hq => hterm q hq
    have hUpper : (∑ q ∈ Bad, bareContacts G P q) ≤ 6 := by
      have hbadE : Bad ⊆ E := filter_subset _ _
      have h := sum_le_sum_of_subset_of_nonneg hbadE
        (f := fun q => bareContacts G P q) (fun _ _ _ => Nat.zero_le _)
      rw [hCrossTotal] at h
      exact h
    omega

  have hGood : (E.filter (fun q => 4 ≤ bareContacts G E q)).card ≥ 4 := by
    let S := E.filter (fun q => 4 ≤ bareContacts G E q)
    have hBadSub : E \ S ⊆ Bad := by
      intro q hq
      have hqE := (mem_sdiff.mp hq).1
      have hqnotS := (mem_sdiff.mp hq).2
      have hsp := hAllExceptionalSpokes q hqE
      have hlargeP : 2 ≤ bareContacts G P q := by
        by_contra! hsmall
        have hcontactsmall : bareContacts G P q ≤ 1 := by omega
        have hElarge : 4 ≤ bareContacts G E q := by
          rcases hsp with h4 | h5
          · rw [hEdegree4 q hqE h4]; omega
          · rw [hEdegree5 q hqE h5]
        exact hqnotS (mem_filter.mpr ⟨hqE,hElarge⟩)
      exact mem_filter.mpr ⟨hqE,hlargeP⟩
    have hcardD := card_le_card hBadSub
    have hsplitcard := card_sdiff_of_subset (show S ⊆ E from filter_subset _ _)
    rw [hEcard] at hsplitcard
    have hSbad : (E \ S).card ≤ 3 := le_trans hcardD hBadBound
    rw [hsplitcard] at hSbad
    simpa [S] using (show 4 ≤ S.card by omega)
  have hdegreecontr := bare_seven_support_high_degree_card_le_three (G := G) (E := E) hEcard
  omega

#print axioms rank_eleven_exact_six_hub_cycle_impossible
