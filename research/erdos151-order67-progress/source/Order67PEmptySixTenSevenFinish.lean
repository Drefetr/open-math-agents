import Order67PEmptySixTenSevenPair

/-! The two inactive six-spoke centers have incompatible bare degrees. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_single_ten_seven_old_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10)
    (hSingle : bareContacts G (H.filter (fun y => spokes G H y = 8)) u = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ (J : Finset (Fin 67)) (a d : Fin 67), G.IsIndepSet J ∧
      J ∩ X = {a,d} ∧ bareRow G u ∩ X = {a,d} ∧ a ≠ d ∧
      bareDegree G a = 10 ∧ spokes G H a = 7 ∧ bareContacts G U a = 1 ∧
      bareDegree G d = 10 ∧ spokes G H d = 6 ∧ bareContacts G U d = 0 ∧
      (∀ z ∈ X, z ∉ J → z ≠ u → 2 ≤ bareContacts G (J ∩ H) z) := by
  intro U X
  obtain ⟨J,hJ,_,_,hKeep,a,d,hPair,had,ha10,ha7,haL,hd10,hd6,hdL,hQuota⟩ :=
    noP_six_ten_seven_pair hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  let A := bareRow G u
  have hAX : (A ∩ X).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    have hPart := card_sdiff_add_card_inter (A ∩ H) U
    have hEq : A ∩ H ∩ U = U.filter (Bare G u) := by
      ext x
      simp only [A,bareRow,U,mem_inter,mem_filter,mem_univ,true_and]
      tauto
    have hDiff : (A ∩ H) \ U = A ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff] at hPart
    change (A ∩ X).card + bareContacts G (H.filter (fun y => spokes G H y = 8)) u =
      (A ∩ H).card at hPart
    omega
  have hSub : A ∩ X ⊆ J ∩ X := by
    intro x hx
    obtain ⟨hxA,hxX⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨hxA,(mem_sdiff.mp hxX).1⟩),hxX⟩
  change J ∩ X = {a,d} at hPair
  have hEq : A ∩ X = J ∩ X := eq_of_subset_of_card_le hSub (by rw [hAX,hPair,card_pair had])
  exact ⟨J,a,d,hJ,hPair,hEq.trans hPair,had,ha10,ha7,haL,hd10,hd6,hdL,hQuota⟩

open Classical in
theorem noP_six_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  obtain ⟨I,_,_,_,_,p,f,hIP,_,hp10,hp7,hpL,_,_,_,_⟩ :=
    noP_six_ten_seven_pair hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  change I ∩ X = {p,f} at hIP
  have hpX : p ∈ X := (mem_inter.mp (hIP.symm ▸ (by simp : p ∈ ({p,f} : Finset (Fin 67))))).2
  have hpH := (mem_sdiff.mp hpX).1
  obtain ⟨J,q,d,hJ,hJP,hpRow,hqd,hq10,hq7,hqL,hd10,hd6,hdL,hQuota⟩ :=
    noP_six_single_ten_seven_old_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount hpH hp7 hp10 hpL
  change J ∩ X = {q,d} at hJP
  change bareRow G p ∩ X = {q,d} at hpRow
  have hqOld : q ∈ bareRow G p ∩ X := hpRow.symm ▸ (by simp)
  have hdOld : d ∈ bareRow G p ∩ X := hpRow.symm ▸ (by simp)
  have hpq := (mem_filter.mp (mem_inter.mp hqOld).1).2
  have hpd := (mem_filter.mp (mem_inter.mp hdOld).1).2
  have hqH := (mem_sdiff.mp (mem_inter.mp hqOld).2).1
  obtain ⟨K,r,e,_,_,hqRow,_,_,_,_,he10,he6,heL,_⟩ :=
    noP_six_single_ten_seven_old_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount hqH hq7 hq10 hqL
  change bareRow G q ∩ X = {r,e} at hqRow
  have hpOld : p ∈ bareRow G q ∩ X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm hpq⟩,hpX⟩
  have heOld : e ∈ bareRow G q ∩ X := hqRow.symm ▸ (by simp)
  have hqe := (mem_filter.mp (mem_inter.mp heOld).1).2
  have heX := (mem_inter.mp heOld).2
  have hep : e ≠ p := by intro h; rw [h,hp7] at he6; contradiction
  have hed : e ≠ d := by
    intro he
    exact hpq.2 ⟨d,hpd.1.symm,he ▸ hqe.1.symm⟩
  have heJ : e ∉ J := by
    intro heJ
    have heP : e ∈ ({q,d} : Finset (Fin 67)) := hJP ▸ mem_inter.mpr ⟨heJ,heX⟩
    simp [hqe.1.ne.symm,hed] at heP
  have heCross := hQuota e heX heJ hep
  have heNoU : U.filter (Bare G e) = ∅ := card_eq_zero.mp heL
  have hedBare : Bare G e d := by
    by_contra hn
    have hs : ((J ∩ H).filter (Bare G e)) ⊆ {q} := by
      intro x hx
      obtain ⟨hxS,hex⟩ := mem_filter.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
      have hxU : x ∉ U := by
        intro hxU
        have hh : x ∈ U.filter (Bare G e) := mem_filter.mpr ⟨hxU,hex⟩
        simp [heNoU] at hh
      have hxP : x ∈ ({q,d} : Finset (Fin 67)) :=
        hJP ▸ mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rcases mem_insert.mp hxP with rfl | hd
      · simp
      · exact (hn (mem_singleton.mp hd ▸ hex)).elim
    have hc := card_le_card hs
    change 2 ≤ ((J ∩ H).filter (Bare G e)).card at heCross
    simp only [card_singleton] at hc
    omega
  have hNbr (x : Fin 67) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
      (hxL : bareContacts G U x = 0) :
      (H.filter (Bare G x)).card = 4 ∧ H.filter (Bare G x) ⊆ X := by
    obtain ⟨hGradeCut,hCut⟩ := bare_row_cut (G := G) (H := H) x
    refine ⟨?_,?_⟩
    · change bareContacts G H x = 4
      omega
    · intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨hyH,?_⟩
      intro hyU
      have hz : U.filter (Bare G x) = ∅ := card_eq_zero.mp hxL
      have hh : y ∈ U.filter (Bare G x) := mem_filter.mpr ⟨hyU,hxy⟩
      simp [hz] at hh
  obtain ⟨he4,heSub⟩ := hNbr e he10 he6 heL
  obtain ⟨hd4,hdSub⟩ := hNbr d hd10 hd6 hdL
  have hDis : Disjoint (H.filter (Bare G e)) (H.filter (Bare G d)) :=
    disjoint_left.mpr fun _ he hd => hedBare.2 ⟨_,(mem_filter.mp he).2.1.symm,(mem_filter.mp hd).2.1.symm⟩
  have hX7 : X.card = 7 := by
    dsimp [X]
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 6 from hCount]
  have hBound := card_le_card (union_subset heSub hdSub)
  rw [card_union_of_disjoint hDis,he4,hd4,hX7] at hBound
  omega

#print axioms noP_six_single_ten_seven_old_highs
#print axioms noP_six_no_ten_seven
end Erdos151.Order67.ThirteenHighThirteen