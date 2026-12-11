import Order67ThirteenHighElevenOneStarCap

/-! Two grade-nine residual highs selected together create excess in the deficient star spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_two_residual_grade_nines_excess
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp2 : spokes G H p = 2)
    (hNoA : ∀ x ∈ H.filter (Bare G p), ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hq : q ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hw : w ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hqw : q ≠ w) (hq9 : bareDegree G q = 9) (hw9 : bareDegree G w = 9)
    (hJ : G.IsIndepSet J) (hpJ : p ∈ J) (hqJ : q ∈ J) (hwJ : w ∈ J) :
    ∃ z ∈ H.filter (Bare G p), z ∉ J ∧ spokes G H z < 7 ∧ 3 ≤ bareContacts G J z := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let D := S.filter (fun x => spokes G H x < 7)
  obtain ⟨_,_,_,hW,hInd,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  rw [hp2] at hW
  have hPair : W = {q,w} := (eq_of_subset_of_card_le
    (insert_subset hq (singleton_subset_iff.mpr hw)) (by rw [card_pair hqw,hW])).symm
  have hWJ : W ⊆ J := fun x hx => by
    rw [hPair,mem_insert,mem_singleton] at hx
    exact hx.elim (fun h => h.symm ▸ hqJ) (fun h => h.symm ▸ hwJ)
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hDef := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  have hEq : bareRow G p ∩ H = S := by ext x; simp [bareRow,S,and_comm]
  unfold sevenDeficit at hDef
  rw [hEq,hp2] at hDef
  have hD3 : D.card ≤ 3 := by
    have hh := sum_le_sum (s := D) (f := fun _ => 1) (g := fun x => 7 - spokes G H x)
      (fun x hx => by have := (mem_filter.mp hx).2; omega)
    rw [sum_const,smul_eq_mul,mul_one] at hh
    have h := hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    change D.card ≤ ∑ x ∈ S, (7 - spokes G H x) at h
    omega
  have hRows (x : Fin 67) (hx : x ∈ W) (hx9 : bareDegree G x = 9) :
      (H.filter (Bare G x) ⊆ D) ∧ 2 ≤ bareContacts G H x := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hxU : x ∉ U := fun h => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_insert_of_mem h)
    have hC := c.spokesCap x hxH
    have h7 : spokes G H x ≤ 7 := by
      by_contra! h
      exact hxU (mem_filter.mpr ⟨hxH,by omega⟩)
    have hDeg : 2 ≤ bareContacts G H x := by
      obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) x
      rw [hRow,hx9] at hCut
      omega
    refine ⟨?_,hDeg⟩
    intro z hz
    obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
    have hzp : z ≠ p := fun he => (mem_sdiff.mp hx).2 ((hAdj x hxH).mp (he ▸ hxz.1).symm)
    have hzU : z ∉ U := fun h => hIso z h x hxH hxz.1.symm
    have hzS : z ∈ S := by
      by_contra hn
      have hzW : z ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,fun h => (mem_insert.mp h).elim hzp hzU⟩,hn⟩
      exact hJ (hWJ hx) (hWJ hzW) hxz.1.ne hxz.1
    have hzx : Bare G z x := ⟨hxz.1.symm,fun ⟨v,hvz,hxv⟩ => hxz.2 ⟨v,hxv,hvz⟩⟩
    have hZrow := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hzS
    change bareContacts G H z = 1 + bareContacts G W z at hZrow
    have hXpos : 0 < bareContacts G W z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hzx⟩⟩
    have hCap := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hzS
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) z
    rw [hRow] at hCut
    refine mem_filter.mpr ⟨hzS,?_⟩
    by_contra! hn
    exact hNoA z hzS ⟨by omega,by omega⟩
  obtain ⟨hqD,hq2⟩ := hRows q hq hq9
  obtain ⟨hwD,hw2⟩ := hRows w hw hw9
  have hMeet : ((H.filter (Bare G q)) ∩ (H.filter (Bare G w))).Nonempty := by
    by_contra h
    have hDis : Disjoint (H.filter (Bare G q)) (H.filter (Bare G w)) :=
      disjoint_left.mpr fun x hx hy => h ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    have hCap := card_le_card (union_subset hqD hwD)
    rw [card_union_of_disjoint hDis] at hCap
    change bareContacts G H q + bareContacts G H w ≤ D.card at hCap
    omega
  obtain ⟨z,hz⟩ := hMeet
  obtain ⟨hzq,hzw⟩ := mem_inter.mp hz
  obtain ⟨hzS,hz7⟩ := mem_filter.mp (hqD hzq)
  have hzp := (mem_filter.mp hzS).2
  have hzJ : z ∉ J := fun h => hJ hpJ h hzp.1.ne hzp.1
  have hsym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨x,hxb,hxa⟩ => h.2 ⟨x,hxa,hxb⟩⟩
  have hAll : ({p,q,w} : Finset (Fin 67)) ⊆ J.filter (Bare G z) :=
    insert_subset (mem_filter.mpr ⟨hpJ,hsym hzp⟩) (insert_subset
      (mem_filter.mpr ⟨hqJ,hsym (mem_filter.mp hzq).2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hwJ,hsym (mem_filter.mp hzw).2⟩)))
  have hpW : p ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hpq : p ≠ q := fun h => hpW (h.symm ▸ hq)
  have hpw : p ≠ w := fun h => hpW (h.symm ▸ hw)
  have hh := card_le_card hAll
  rw [card_insert_of_notMem (by simp [hpq,hpw]),card_pair hqw] at hh
  exact ⟨z,hzS,hzJ,hz7,hh⟩

#print axioms rank_eleven_one_eight_two_residual_grade_nines_excess
end Erdos151.Order67
