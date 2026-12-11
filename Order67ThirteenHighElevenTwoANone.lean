import Order67ThirteenHighElevenTwoACrossings
import Order67ThirteenHighElevenTwoPFiveNoSuccessor
import Order67BareFourSupportRows

/-! Both support-count branches exclude a (9,7) high at two isolates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_no_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hu : u ∈ H)
    (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) : False := by
  let U := isolates G H
  let V := H \ U
  obtain ⟨J,hJ,hJ11,hJ6,hJ2,hδ,hr,hP2,hRet,hRaw⟩ := rank_eleven_two_eights_a_successor
    c hH hAlpha hTwo hu hu9 hu7
  let S := (J ∩ H) \ U
  let P := (J ∩ H).filter (fun x => bareDegree G x = 10)
  let T := V \ J
  let M := T.filter (fun x => bareContacts G P x = 2)
  let N := T.filter (fun x => bareContacts G P x = 0)
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  obtain ⟨hGrade,hTen⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  obtain ⟨hPType,hAType⟩ := rank_eleven_two_eights_a_selected_types c hH hAlpha hTwo hJ11 hJ6 hJ2 hδ hP2 hRaw
  obtain ⟨hT7,hSupport⟩ := rank_eleven_two_eights_a_terminal_crossings
    c hH hAlpha hTwo hu hu7 hu9 hJ hJ11 hJ6 hJ2 hδ hr hP2 hRet hRaw
  change T.card = 7 at hT7
  change ∀ x ∈ T, bareContacts G S x = 2 at hSupport
  have hPS : P ⊆ S := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,(hPType x hx).1⟩
  have hS4 : S.card = 4 := by
    have he : (J ∩ H) ∩ U = J ∩ U := by ext x; simp only [mem_inter]; exact
      ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
    have hh := card_sdiff_add_card_inter (J ∩ H) U
    rw [he,hJ6,show (J ∩ U).card = 2 from hJ2] at hh
    change S.card + 2 = 6 at hh
    omega
  have hRow (x : Fin 67) (hx : x ∈ S) : H.filter (Bare G x) ⊆ T := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    obtain ⟨⟨hxJ,hxH⟩,_⟩ := (mem_sdiff.mp hx).imp_left mem_inter.mp
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,fun h => hIso y h x hxH hxy.1.symm⟩,
      fun h => hJ hxJ h hxy.1.ne hxy.1⟩
  have hContacts (x : Fin 67) (hx : x ∈ S) : bareContacts G T x = bareContacts G H x := by
    have he : T.filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      exact ⟨fun h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1,
        (mem_filter.mp h).2⟩,fun h => mem_filter.mpr ⟨hRow x hx h,(mem_filter.mp h).2⟩⟩
    unfold bareContacts
    rw [he]
  have hPRows (x : Fin 67) (hx : x ∈ P) : bareContacts G T x = 5 := by
    rw [hContacts x (hPS hx)]
    have h := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at h
    change spokes G H x + bareContacts G H x = bareDegree G x at h
    have h10 := (mem_filter.mp hx).2
    have h5 := (hPType x hx).2
    omega
  have hARows (x : Fin 67) (hx : x ∈ S \ P) : bareContacts G T x ≤ 2 := by
    rw [hContacts x (mem_sdiff.mp hx).1]
    have h := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at h
    change spokes G H x + bareContacts G H x = bareDegree G x at h
    obtain ⟨h9,h7⟩ := hAType x hx
    omega
  obtain ⟨hm,_,hn⟩ := bare_four_support_full_empty_counts hP2 hT7 hPRows
  change M.card = N.card + 3 at hm
  change N.card ≤ 2 at hn
  obtain ⟨hLow,hEmpty⟩ := bare_four_support_low_residual_rows hS4 hP2 hPS hT7 hPRows hARows hSupport
  have hTX : V \ S = T := by ext x; simp [V,S,T]; tauto
  have hVX : S ⊆ V := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,(mem_sdiff.mp hx).2⟩
  have hTotal (x : Fin 67) (hxH : x ∈ H) :
      bareContacts G H x = bareContacts G T x + bareContacts G S x := by
    have hUzero : U.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hIso y (mem_filter.mp hy).1 x hxH (mem_filter.mp hy).2.1.symm
    have hHU := bareContacts_partition (G := G) (I := H) (H := U) x
    rw [inter_eq_right.mpr isolates_subset] at hHU
    change bareContacts G V x + (U.filter (Bare G x)).card = bareContacts G H x at hHU
    rw [hUzero,card_empty,add_zero] at hHU
    have hVS := bareContacts_partition (G := G) (I := V) (H := S) x
    rw [inter_eq_right.mpr hVX,hTX,hHU] at hVS
    exact hVS.symm
  have hT10 (x : Fin 67) (hx : x ∈ T) (hb : bareDegree G x = 10) :
      x ∈ N ∧ 3 ≤ bareContacts G T x := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have h5 := hTen x hxH hb
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at hCut
    change spokes G H x + bareContacts G H x = bareDegree G x at hCut
    rw [hTotal x hxH,hSupport x hx] at hCut
    have hT3 : 3 ≤ bareContacts G T x := by omega
    refine ⟨mem_filter.mpr ⟨hx,?_⟩,hT3⟩
    by_contra h
    have hh := hLow x hx (Nat.pos_of_ne_zero h)
    omega
  have hWhere (x : Fin 67) (hx : x ∈ H) (hb : bareDegree G x = 10) : x ∈ P ∨ x ∈ N := by
    by_cases hxJ : x ∈ J
    · exact Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hx⟩,hb⟩)
    have hxU : x ∉ U := fun h => by
      have h8 := rank_eleven_isolated_high_grade_eight hIso h
      omega
    exact Or.inr (hT10 x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hxU⟩,hxJ⟩) hb).1
  by_cases hN0 : N.card = 0
  · have hS2 : (S \ P).card = 2 := by rw [card_sdiff_of_subset hPS,hS4,show P.card = 2 from hP2]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S \ P).card by omega)
    obtain ⟨hx9,hx7⟩ := hAType x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxH := (mem_inter.mp (mem_sdiff.mp hxS).1).2
    obtain ⟨K,hK,_,_,_,_,_,hkP,hkRet,_⟩ :=
      rank_eleven_two_eights_a_successor c hH hAlpha hTwo hxH hx9 hx7
    let Q := (K ∩ H).filter (fun v => bareDegree G v = 10)
    have hQP : Q ⊆ P := by
      intro v hv
      obtain ⟨⟨_,hvH⟩,hv10⟩ := (mem_filter.mp hv).imp_left mem_inter.mp
      rcases hWhere v hvH hv10 with h | h
      · exact h
      · rw [card_eq_zero.mp hN0] at h
        exact (notMem_empty _ h).elim
    have he : Q = P := eq_of_subset_of_card_le hQP (by rw [show Q.card = 2 from hkP,show P.card = 2 from hP2])
    have hX := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at hX
    change spokes G H x + bareContacts G H x = bareDegree G x at hX
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G H x by omega)
    have hyT := hRow x hxS hy
    have hyPos : 0 < bareContacts G P y := by
      by_contra! h
      have hh : y ∈ N := mem_filter.mpr ⟨hyT,Nat.eq_zero_of_le_zero h⟩
      rw [card_eq_zero.mp hN0] at hh
      exact notMem_empty _ hh
    obtain ⟨v,hv⟩ := card_pos.mp hyPos
    obtain ⟨hvP,hyv⟩ := mem_filter.mp hv
    have hvK := (mem_inter.mp (mem_filter.mp (show v ∈ Q from he.symm ▸ hvP)).1).1
    exact hK (hkRet hy) hvK hyv.1.ne hyv.1
  · obtain ⟨p,q,hpq,hPair⟩ := card_eq_two.mp hP2
    change P = {p,q} at hPair
    have hp : p ∈ P := hPair.symm ▸ by simp
    have hq : q ∈ P := hPair.symm ▸ by simp
    obtain ⟨hpS,hp10⟩ := mem_filter.mp hp
    obtain ⟨hqS,_⟩ := mem_filter.mp hq
    have hpH := (mem_inter.mp hpS).2
    have hqH := (mem_inter.mp hqS).2
    have hp5 := (hPType p hp).2
    have hM4 : 4 ≤ M.card := by omega
    have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
      ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
    have hMFull (x : Fin 67) (hx : x ∈ M) : P.filter (Bare G x) = P := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [show P.card = 2 from hP2]
      exact (mem_filter.mp hx).2.ge
    have hMAdj (a : Fin 67) (ha : a ∈ P) (x : Fin 67) (hx : x ∈ M) : Bare G a x :=
      hSym (mem_filter.mp (show a ∈ P.filter (Bare G x) from (hMFull x hx).symm ▸ ha)).2
    apply rank_eleven_two_eights_p_five_blocked_successor_impossible c hH hAlpha hTwo
      hpH hp10 hp5 hqH hpq ?_ hM4 ?_ (hMAdj q hq) ?_
    · intro x hx
      have hxH := (mem_filter.mp hx).1
      have hxT := hRow p (hPS hp) hx
      have hGx := hGrade x hxH
      by_contra! h
      have hx10 : bareDegree G x = 10 := by omega
      have hxN := (hT10 x hxT hx10).1
      have hh : p ∈ P.filter (Bare G x) := mem_filter.mpr ⟨hp,hSym (mem_filter.mp hx).2⟩
      have hPos : 0 < bareContacts G P x := card_pos.mpr ⟨p,hh⟩
      have hZero := (mem_filter.mp hxN).2
      omega
    · intro x hx
      have hxT := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hxT).1).1,hMAdj p hp x hx⟩
    · intro x hxH hx10 hxp hxq
      have hxN : x ∈ N := by
        rcases hWhere x hxH hx10 with hx | hx
        · rw [hPair,mem_insert,mem_singleton] at hx
          exact (hx.elim hxp hxq).elim
        · exact hx
      obtain ⟨hxT,hx0⟩ := mem_filter.mp hxN
      have h3 := (hT10 x hxT hx10).2
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G T x by omega)
      obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
      exact ⟨y,mem_filter.mpr ⟨hyT,hEmpty x hxT hx0 y hyT hxy⟩,hxy⟩

#print axioms rank_eleven_two_eights_no_a
end Erdos151.Order67
