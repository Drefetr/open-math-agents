import Order67PEmptySevenMixedTenSeven

/-! The high bare graph forced by a grade-ten seven-spoke high. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)

private theorem bare_symm_cycle {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

open Classical in
theorem bare_two_regular_card_five
    {G : SimpleGraph (Fin 67)} {A : Finset (Fin 67)} (hA : A.Nonempty)
    (hDeg : ∀ x ∈ A, bareContacts G A x = 2)
    (hCross : ∀ x ∈ A, ∀ b ∈ A, b ≠ x → ¬ Bare G x b →
      bareContacts G (A.filter (Bare G x)) b = 1) :
    A.card = 5 := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,z,hyz,hN⟩ := card_eq_two.mp (hDeg x hx)
  have hy : y ∈ A.filter (Bare G x) := by rw [hN]; simp
  have hz : z ∈ A.filter (Bare G x) := by rw [hN]; simp
  obtain ⟨hyA,hxy⟩ := mem_filter.mp hy
  obtain ⟨hzA,hxz⟩ := mem_filter.mp hz
  have hxyp : x ∈ A.filter (Bare G y) := mem_filter.mpr ⟨hx,bare_symm_cycle hxy⟩
  have hxzp : x ∈ A.filter (Bare G z) := mem_filter.mpr ⟨hx,bare_symm_cycle hxz⟩
  have hExtra (a : Fin 67) (ha : a ∈ A) (hxa : x ∈ A.filter (Bare G a)) :
      ∃ b, b ≠ x ∧ b ∈ A ∧ Bare G a b ∧ A.filter (Bare G a) = {x,b} := by
    obtain ⟨b,hb⟩ := card_pos.mp (by
      rw [card_erase_of_mem hxa,show (A.filter (Bare G a)).card = 2 from hDeg a ha]
      decide : 0 < ((A.filter (Bare G a)).erase x).card)
    obtain ⟨hbx,hb⟩ := mem_erase.mp hb
    obtain ⟨hbA,hab⟩ := mem_filter.mp hb
    have hSub : ({x,b} : Finset (Fin 67)) ⊆ A.filter (Bare G a) :=
      insert_subset hxa (singleton_subset_iff.mpr hb)
    exact ⟨b,hbx,hbA,hab,(eq_of_subset_of_card_le hSub
      (by rw [card_pair hbx.symm]; exact (hDeg a ha).le)).symm⟩
  obtain ⟨p,hpx,hp,hyp,hNy⟩ := hExtra y hyA hxyp
  obtain ⟨q,hqx,hq,hzq,hNz⟩ := hExtra z hzA hxzp
  have hynz : ¬ G.Adj y z := fun h => hxy.2 ⟨z,hxz.1.symm,h.symm⟩
  have hpz : p ≠ z := fun e => hynz (e ▸ hyp.1)
  have hqy : q ≠ y := fun e => hynz (e ▸ hzq.1).symm
  have hnxp : ¬ Bare G x p := fun h => hxy.2 ⟨p,h.1.symm,hyp.1.symm⟩
  have hpq : p ≠ q := by
    intro he
    subst q
    have h := hCross x hx p hp hpx hnxp
    have hs : ({y,z} : Finset (Fin 67)) ⊆ (A.filter (Bare G x)).filter (Bare G p) :=
      insert_subset (mem_filter.mpr ⟨hy,bare_symm_cycle hyp⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,bare_symm_cycle hzq⟩))
    have hc := card_le_card hs
    rw [card_pair hyz] at hc
    change 2 ≤ bareContacts G (A.filter (Bare G x)) p at hc
    omega
  let T : Finset (Fin 67) := {x,y,z,p,q}
  have heq : A = T := by
    ext a
    constructor
    · intro ha
      by_cases hax : a = x
      · simp [T,hax]
      by_cases hxa : Bare G x a
      · have hm : a ∈ A.filter (Bare G x) := mem_filter.mpr ⟨ha,hxa⟩
        rw [hN] at hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl | rfl <;> simp [T]
      · have hc := hCross x hx a ha hax hxa
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < bareContacts G (A.filter (Bare G x)) a by omega)
        obtain ⟨hbN,hab⟩ := mem_filter.mp hb
        rw [hN] at hbN
        simp only [mem_insert,mem_singleton] at hbN
        rcases hbN with hby | hbz
        · have hm : a ∈ A.filter (Bare G y) := mem_filter.mpr ⟨ha,bare_symm_cycle (hby ▸ hab)⟩
          rw [hNy] at hm
          simp only [mem_insert,mem_singleton] at hm
          exact hm.elim (fun he => False.elim (hax he)) (fun he => by simp [T,he])
        · have hm : a ∈ A.filter (Bare G z) := mem_filter.mpr ⟨ha,bare_symm_cycle (hbz ▸ hab)⟩
          rw [hNz] at hm
          simp only [mem_insert,mem_singleton] at hm
          exact hm.elim (fun he => False.elim (hax he)) (fun he => by simp [T,he])
    · intro ha
      simp only [T,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      exacts [hx,hyA,hzA,hp,hq]
  rw [heq]
  simp [T,hxy.1.ne,hxz.1.ne,hpx.symm,hqx.symm,hyz,hyp.1.ne,hqy.symm,
    hpz.symm,hzq.1.ne,hpq]

open Classical in
theorem noP_seven_mixed_ten_seven_graph
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    let U := H.filter fun x => spokes G H x = 8
    let A := H.filter fun x => bareDegree G x = 10 ∧ spokes G H x = 7
    (∀ x ∈ A, bareContacts G U x = 1 ∧ bareContacts G A x = 2) ∧
    (∀ x ∈ U, bareContacts G H x = 1 ∧ ∀ y ∈ U, ¬ Bare G x y) ∧
    A.card = 5 := by
  let U := H.filter fun x => spokes G H x = 8
  let A := H.filter fun x => bareDegree G x = 10 ∧ spokes G H x = 7
  let L (x : Fin 67) := U.filter (Bare G x)
  let D (x : Fin 67) := (H \ U).filter (Bare G x)
  have hU7 : U.card = 7 := hCount
  have hU : U ⊆ H := filter_subset _ _
  have hAtMost (x : Fin 67) (hx : x ∈ U) : bareContacts G H x ≤ 1 :=
    noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
      (hU hx) (mem_filter.mp hx).2
  have hTerminal (x : Fin 67) (hx : x ∈ A) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 5 ∧
        (bareRow G x ∩ H ⊆ J) ∧
        (∀ y ∈ (H \ J).erase x,
          (if spokes G H y = 8 then 1 else 2) ≤ bareContacts G (J ∩ H) y) ∧
        (∀ y ∈ J ∩ H, if spokes G H y = 8 then bareDegree G y = 9
          else bareDegree G y = 10 ∧ spokes G H y = 7) ∧
        (∀ y ∉ J, y ≠ x → bareContacts G J y ≤ 2) := by
    obtain ⟨hxH,hx10,hx7⟩ := mem_filter.mp hx
    obtain ⟨J,m,hJ,_,_,hW,hK,_,_,_,hRet,_,hSat,hGrade,hExcess⟩ :=
      noP_seven_mixed_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hv hv8 hw hw8 hvw hxH hx7 hx10
    exact ⟨J,hJ,hW,hK,hRet,hSat,hGrade,hExcess⟩
  have hD (x : Fin 67) (hx : x ∈ A) : D x ⊆ A ∧ (L x).Nonempty ∧
      (L x).card + (D x).card = 3 := by
    obtain ⟨hxH,hx10,hx7⟩ := mem_filter.mp hx
    obtain ⟨J,_,hW,hK,hRet,_,hGrade,_⟩ := hTerminal x hx
    have hCover : D x ⊆ (J ∩ H) \ U := by
      intro y hy
      obtain ⟨hyH,hyU⟩ := mem_sdiff.mp (mem_filter.mp hy).1
      have hyJ := hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,hyH⟩)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ,hyH⟩,hyU⟩
    have hCap := card_le_card hCover
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext y
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
    rw [hEq,hW,hK] at hPart
    have hSplit : L x ∪ D x = H.filter (Bare G x) := by
      ext y
      simp only [L,D,mem_union,mem_filter,mem_sdiff]
      by_cases hy : y ∈ U
      · simp [hy,hU hy]
      · simp [hy]
    have hDis : Disjoint (L x) (D x) := disjoint_left.mpr fun y hy hz =>
      (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1
    have hCut := bare_row_cut (G := G) (H := H) x
    have hTotal : (L x).card + (D x).card = 3 := by
      rw [← card_union_of_disjoint hDis,hSplit]
      change bareContacts G H x = 3
      omega
    refine ⟨?_,card_pos.mp (by omega),hTotal⟩
    intro y hy
    obtain ⟨hyS,hyU⟩ := mem_sdiff.mp (hCover hy)
    have hn : spokes G H y ≠ 8 := fun he => hyU (mem_filter.mpr ⟨(mem_inter.mp hyS).2,he⟩)
    exact mem_filter.mpr ⟨(mem_inter.mp hyS).2,by simpa [hn] using hGrade y hyS⟩
  have hDisLeaf {x y : Fin 67} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
      Disjoint (L x) (L y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hzU := (mem_filter.mp hz).1
    have hs : ({x,y} : Finset (Fin 67)) ⊆ H.filter (Bare G z) :=
      insert_subset (mem_filter.mpr ⟨hx,bare_symm_cycle (mem_filter.mp hz).2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,bare_symm_cycle (mem_filter.mp hz').2⟩))
    have hc := card_le_card hs
    rw [card_pair hxy] at hc
    exact (by have := hAtMost z hzU; change 2 ≤ bareContacts G H z at hc; omega)
  have hSelected (x : Fin 67) (hx : x ∈ A) (J : Finset (Fin 67))
      (hJ : G.IsIndepSet J) (hK : (J ∩ U).card = 5)
      (y : Fin 67) (hy : y ∈ A) (hyJ : y ∈ J)
      (z : Fin 67) (hz : z ∈ A) (hzJ : z ∈ J) (hyz : y ≠ z) :
      (L y).card = 1 ∧ (L z).card = 1 ∧ L y ∪ L z = U \ J := by
    have hsub (a : Fin 67) (ha : a ∈ J) : L a ⊆ U \ J :=
      fun b hb => mem_sdiff.mpr ⟨(mem_filter.mp hb).1,fun hbJ =>
        hJ ha hbJ (mem_filter.mp hb).2.1.ne (mem_filter.mp hb).2.1⟩
    have hs := union_subset (hsub y hyJ) (hsub z hzJ)
    have hc := card_le_card hs
    have hp := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hK,hU7] at hp
    have hDis := hDisLeaf (mem_filter.mp hy).1 (mem_filter.mp hz).1 hyz
    rw [card_union_of_disjoint hDis] at hc
    have hPosY := card_pos.mpr (hD y hy).2.1
    have hPosZ := card_pos.mpr (hD z hz).2.1
    refine ⟨by omega,by omega,eq_of_subset_of_card_le hs ?_⟩
    rw [card_union_of_disjoint hDis]
    omega
  have hOne (x : Fin 67) (hx : x ∈ A) : (L x).card = 1 := by
    have hTotal := (hD x hx).2.2
    have hCap := noP_seven_center_has_at_most_two_leaves hG hNo14 hH hLow hSpokes
      hAlpha hP hCount (mem_filter.mp hx).1
    change (L x).card ≤ 2 at hCap
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (D x).card)
    have hyA := (hD x hx).1 hy
    obtain ⟨J,hJ,hW,hK,hRet,_,hGrade,_⟩ := hTerminal y hyA
    have hxJ := hRet (mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,bare_symm_cycle (mem_filter.mp hy).2⟩,(mem_filter.mp hx).1⟩)
    have hX : x ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_filter.mp hx).1⟩,
      fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hx).2.2; omega⟩
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have he : J ∩ H ∩ U = J ∩ U := by
      ext b
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
    rw [he,hW,hK] at hPart
    obtain ⟨z,hz⟩ := card_pos.mp (by rw [card_erase_of_mem hX]; omega :
      0 < (((J ∩ H) \ U).erase x).card)
    obtain ⟨hzx,hzS⟩ := mem_erase.mp hz
    obtain ⟨hzH,hzU⟩ := mem_sdiff.mp hzS
    have hn : spokes G H z ≠ 8 := fun he => hzU (mem_filter.mpr ⟨(mem_inter.mp hzH).2,he⟩)
    have hzA : z ∈ A := mem_filter.mpr ⟨(mem_inter.mp hzH).2,by simpa [hn] using hGrade z hzH⟩
    exact (hSelected y hyA J hJ hK x hx hxJ z hzA (mem_inter.mp hzH).1 hzx.symm).1
  have hADeg (x : Fin 67) (hx : x ∈ A) : bareContacts G U x = 1 ∧ bareContacts G A x = 2 := by
    have hEq : A.filter (Bare G x) = D x := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzA,hxz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hzA).1,
          fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hzA).2.2; omega⟩,hxz⟩
      · intro hz
        exact mem_filter.mpr ⟨(hD x hx).1 hz,(mem_filter.mp hz).2⟩
    change (L x).card = 1 ∧ (A.filter (Bare G x)).card = 2
    rw [hEq,hOne x hx]
    have := (hD x hx).2.2
    have := hOne x hx
    omega
  refine ⟨hADeg,?_,?_⟩
  · let huA : u ∈ A := mem_filter.mpr ⟨hu,hb,hu7⟩
    obtain ⟨J,hJ,hW,hK,_,hSat,hGrade,_⟩ := hTerminal u huA
    intro x hx
    have hxH := hU hx
    have hx8 := (mem_filter.mp hx).2
    have hDeg : bareContacts G H x = 1 := by
      by_cases hxJ : x ∈ J
      · have hg := hGrade x (mem_inter.mpr ⟨hxJ,hxH⟩)
        simp only [hx8,if_true] at hg
        have hc := bare_row_cut (G := G) (H := H) x
        omega
      · have hxu : x ≠ u := by intro e; subst x; omega
        have hc := hSat x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
        simp only [hx8,if_true] at hc
        have hm : bareContacts G (J ∩ H) x ≤ bareContacts G H x :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        have := hAtMost x hx
        omega
    refine ⟨hDeg,?_⟩
    intro y hy hxy
    -- A fixed terminal places a selected center's leaf at each omitted mark.
    have hOmit (z : Fin 67) (hz : z ∈ U) (hzJ : z ∉ J) :
        ∃ a ∈ A, Bare G z a := by
      have hPart := card_sdiff_add_card_inter (J ∩ H) U
      have he : J ∩ H ∩ U = J ∩ U := by
        ext b
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
      rw [he,hW,hK] at hPart
      obtain ⟨p,q,hpq,hPQ⟩ := card_eq_two.mp (show ((J ∩ H) \ U).card = 2 by omega)
      have hp : p ∈ (J ∩ H) \ U := by rw [hPQ]; simp
      have hq : q ∈ (J ∩ H) \ U := by rw [hPQ]; simp
      have hIn (a : Fin 67) (ha : a ∈ (J ∩ H) \ U) : a ∈ A := by
        obtain ⟨haS,haU⟩ := mem_sdiff.mp ha
        have hn : spokes G H a ≠ 8 := fun he => haU (mem_filter.mpr ⟨(mem_inter.mp haS).2,he⟩)
        exact mem_filter.mpr ⟨(mem_inter.mp haS).2,by simpa [hn] using hGrade a haS⟩
      have hL := (hSelected u huA J hJ hK p (hIn p hp) (mem_inter.mp (mem_sdiff.mp hp).1).1
        q (hIn q hq) (mem_inter.mp (mem_sdiff.mp hq).1).1 hpq).2.2
      have hzL : z ∈ L p ∪ L q := by rw [hL]; exact mem_sdiff.mpr ⟨hz,hzJ⟩
      exact (mem_union.mp hzL).elim (fun h => ⟨p,hIn p hp,bare_symm_cycle (mem_filter.mp h).2⟩)
        (fun h => ⟨q,hIn q hq,bare_symm_cycle (mem_filter.mp h).2⟩)
    have hBad (z b : Fin 67) (hz : z ∈ U) (hb : b ∈ U) (hzb : Bare G z b) (hzJ : z ∉ J) : False := by
      obtain ⟨a,ha,hza⟩ := hOmit z hz hzJ
      have hab : a ≠ b := by
        intro he
        subst b
        have := (mem_filter.mp ha).2.2
        have := (mem_filter.mp hb).2
        omega
      have hs : ({a,b} : Finset (Fin 67)) ⊆ H.filter (Bare G z) :=
        insert_subset (mem_filter.mpr ⟨(mem_filter.mp ha).1,hza⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hU hb,hzb⟩))
      have hc := card_le_card hs
      rw [card_pair hab] at hc
      change 2 ≤ bareContacts G H z at hc
      have := hAtMost z hz
      omega
    by_cases hxJ : x ∈ J
    · exact hBad y x hy hx (bare_symm_cycle hxy) (fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1)
    · exact hBad x y hx hy hxy hxJ
  · apply bare_two_regular_card_five (⟨u,mem_filter.mpr ⟨hu,hb,hu7⟩⟩ : A.Nonempty)
      (fun x hx => (hADeg x hx).2)
    intro x hx b hb hbx hxb
    obtain ⟨J,hJ,hW,hK,hRet,hSat,_,hExcess⟩ := hTerminal x hx
    let N := A.filter (Bare G x)
    let S := J ∩ H
    have hN2 : N.card = 2 := (hADeg x hx).2
    have hSU : S ∩ U = J ∩ U := by
      ext a
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
    have hAS (a : Fin 67) (ha : a ∈ A) : a ∉ U := by
      intro hh
      have := (mem_filter.mp ha).2.2
      have := (mem_filter.mp hh).2
      omega
    have hNsub : N ⊆ S \ U := by
      intro a ha
      obtain ⟨haA,hxa⟩ := mem_filter.mp ha
      have haH := (mem_filter.mp haA).1
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hRet
        (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxa⟩,haH⟩),haH⟩,hAS a haA⟩
    have hPart := card_sdiff_add_card_inter S U
    change S.card = 7 at hW
    rw [hSU,hW,hK] at hPart
    have hNS : N = S \ U := eq_of_subset_of_card_le hNsub (by omega)
    have hbJ : b ∉ J := by
      intro hh
      have h : b ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,(mem_filter.mp hb).1⟩,hAS b hb⟩
      rw [← hNS] at h
      exact hxb (mem_filter.mp h).2
    obtain ⟨p,q,hpq,hPQ⟩ := card_eq_two.mp hN2
    have hp : p ∈ N := by rw [hPQ]; simp
    have hq : q ∈ N := by rw [hPQ]; simp
    have hpJ := (mem_inter.mp (mem_sdiff.mp (hNsub hp)).1).1
    have hqJ := (mem_inter.mp (mem_sdiff.mp (hNsub hq)).1).1
    have hpA := (mem_filter.mp hp).1
    have hqA := (mem_filter.mp hq).1
    have hbN : b ∉ N := fun h => hxb (mem_filter.mp h).2
    have hbp : b ≠ p := fun h => hbN (h ▸ hp)
    have hbq : b ≠ q := fun h => hbN (h ▸ hq)
    have hLP := (hSelected x hx J hJ hK p hpA hpJ q hqA hqJ hpq).2.2
    have hLb : L b ⊆ J ∩ U := by
      intro a ha
      have haU := (mem_filter.mp ha).1
      refine mem_inter.mpr ⟨?_,haU⟩
      by_contra han
      have haPQ : a ∈ L p ∪ L q := by rw [hLP]; exact mem_sdiff.mpr ⟨haU,han⟩
      rcases mem_union.mp haPQ with h | h
      · exact (Finset.disjoint_left.mp
          (hDisLeaf (mem_filter.mp hb).1 (mem_filter.mp hpA).1 hbp)) ha h
      · exact (Finset.disjoint_left.mp
          (hDisLeaf (mem_filter.mp hb).1 (mem_filter.mp hqA).1 hbq)) ha h
    have hBLeaf : bareContacts G (J ∩ U) b = 1 := by
      have he : (J ∩ U).filter (Bare G b) = L b := by
        apply Subset.antisymm
        · intro a ha
          exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
        · intro a ha
          exact mem_filter.mpr ⟨hLb ha,(mem_filter.mp ha).2⟩
      change ((J ∩ U).filter (Bare G b)).card = 1
      rw [he,hOne b hb]
    have hSatB := hSat b (mem_erase.mpr ⟨hbx,mem_sdiff.mpr ⟨(mem_filter.mp hb).1,hbJ⟩⟩)
    simp only [if_neg (show spokes G H b ≠ 8 from fun he =>
      hAS b hb (mem_filter.mpr ⟨(mem_filter.mp hb).1,he⟩))] at hSatB
    have hUpper : bareContacts G S b ≤ 2 :=
      (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hExcess b hbJ hbx)
    have hSplit := card_sdiff_add_card_inter (S.filter (Bare G b)) U
    have hP1 : (S.filter (Bare G b)) \ U = N.filter (Bare G b) := by
      rw [hNS]
      ext a
      simp only [mem_sdiff,mem_filter]
      tauto
    have hP2 : (S.filter (Bare G b)) ∩ U = (J ∩ U).filter (Bare G b) := by
      ext a
      simp only [S,mem_inter,mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1,hU h.1.2⟩,h.2⟩,h.1.2⟩⟩
    rw [hP1,hP2] at hSplit
    change bareContacts G N b + bareContacts G (J ∩ U) b = bareContacts G S b at hSplit
    change 2 ≤ bareContacts G S b at hSatB
    change bareContacts G N b = 1
    omega

#print axioms noP_seven_mixed_ten_seven_graph
#print axioms bare_two_regular_card_five

end Erdos151.Order67.ThirteenHighThirteen
