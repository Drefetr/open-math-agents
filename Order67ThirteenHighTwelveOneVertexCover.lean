import Order67ThirteenHighTwelveBareSupport
import Order67ThirteenHighTwelveMaximumCore

/-! A single high cannot cover all bare high edges of a zero-mark graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (gradeBonus)
open scoped Classical

theorem rank_twelve_no_mark_no_one_vertex_cover {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hSp : ∀ y ∈ H, spokes G H y ≤ 7)
    {p x : Fin 67} (hx : x ∈ H) (hxp : x ≠ p) (hb : bareDegree G x = 8)
    (hCover : ∀ y ∈ H, ∀ z ∈ H, Bare G y z → y = p ∨ z = p) : False := by
  have hRow (y : Fin 67) (hy : y ∈ H) (hne : y ≠ p) : H.filter (Bare G y) ⊆ {p} := by
    intro v hv
    obtain ⟨hvH,hyv⟩ := mem_filter.mp hv
    exact mem_singleton.mpr ((hCover y hy v hvH hyv).resolve_left hne)
  have h8 (y : Fin 67) (hy : y ∈ H) (hne : y ≠ p) : bareDegree G y ≤ 8 := by
    have hd := card_le_card (hRow y hy hne)
    rw [card_singleton] at hd
    change bareContacts G H y ≤ 1 at hd
    have hs := hSp y hy
    have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    omega
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  obtain ⟨hn9,_,hs,_,_,hw,_,hRaw,_⟩ := e.bare_row_support_bounds ctx hH hAlpha hHigh hx (by omega)
  rw [hb] at hs hRaw
  let T := e.J ∩ H
  let t := bareContacts G T x
  have hWidth : T.card ≤ t+2*e.steps := hw
  have htOne : t ≤ 1 := by
    have h := card_le_card ((filter_subset_filter (Bare G x) (show T ⊆ H from inter_subset_right)).trans (hRow x hx hxp))
    simpa only [t,bareContacts,card_singleton] using h
  have hFloor := e.floor_cases hn9 hAlpha
  by_cases hp : p ∈ T
  · have h7 (v : Fin 67) (hv : v ∈ T.erase p) : bareDegree G v ≤ 7 := by
      obtain ⟨hne,hvT⟩ := mem_erase.mp hv
      have hvH := (mem_inter.mp hvT).2
      have hEmpty : H.filter (Bare G v) = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have ey := mem_singleton.mp (hRow v hvH hne hy)
        subst y
        have hAdj := (mem_filter.mp hy).2.1
        exact e.independent (mem_inter.mp hvT).1 (mem_inter.mp hp).1 hAdj.ne hAdj)
      have hd : bareContacts G H v = 0 := by simp [bareContacts,hEmpty]
      have hD := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
      have hc := hSp v hvH
      omega
    have hSum := sum_le_sum (s := T.erase p) (fun v hv => (by
      have := h7 v hv
      omega : bareDegree G v - 5 ≤ 2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hp] at hSum
    have hBonus : gradeBonus G H e.J = (∑ y ∈ T.erase p, (bareDegree G y-5)) + (bareDegree G p-5) :=
      (sum_erase_add T _ hp).symm
    have hTen := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_inter.mp hp).2
    have hPos := card_pos.mpr ⟨p,hp⟩
    change _ + _ + ((8-e.steps) - max 2 t) ≤ gradeBonus G H e.J at hRaw
    rcases hFloor with hf | hf | hf | hf <;> omega
  · have ht : t = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyT := (mem_filter.mp hy).1
      have hHrow : y ∈ H.filter (Bare G x) := mem_filter.mpr ⟨(mem_inter.mp hyT).2,(mem_filter.mp hy).2⟩
      exact hp ((mem_singleton.mp (hRow x hx hxp hHrow)) ▸ hyT)
    have hSum := sum_le_sum (s := T) (fun y hy => (by
      have he : y ≠ p := fun h => hp (h ▸ hy)
      have := h8 y (mem_inter.mp hy).2 he
      omega : bareDegree G y - 5 ≤ 3))
    rw [sum_const,smul_eq_mul] at hSum
    change gradeBonus G H e.J ≤ T.card*3 at hSum
    change _ + _ + ((8-e.steps) - max 2 t) ≤ gradeBonus G H e.J at hRaw
    rcases hFloor with hf | hf | hf | hf <;> omega

#print axioms rank_twelve_no_mark_no_one_vertex_cover

theorem rank_twelve_no_mark_maximum_omits_two_highs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13) (hNo : ∀ A, Safe G A → A.card ≤ 13)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ v ∈ H, spokes G H v ≤ 7) → 2 ≤ (H \ I).card := by
  intro H hSp
  have hH : H.card = 13 := hCount
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  have hSize := card_sdiff_add_card_inter H I
  have hLe : (H ∩ I).card ≤ I.card := card_le_card inter_subset_right
  by_contra! hSmall
  have hOne : (H \ I).card = 1 := by omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hOne
  have hO : p ∉ I := (mem_sdiff.mp (hp.symm ▸ mem_singleton_self p)).2
  have hFour := rank_twelve_no_eight_original_maximum_four_eight_seven hG hCount hNo hAlpha hSp I hI hn
  change 4 ≤ ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card at hFour
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card)
  obtain ⟨hxIH,hb,_⟩ := mem_filter.mp hx
  apply rank_twelve_no_mark_no_one_vertex_cover (p := p) ctx hH hAlpha (fun y hy =>
    (by decide : 5 ≤ 6).trans (mem_filter.mp hy).2) hSp (mem_inter.mp hxIH).2
    (fun e => hO (e ▸ (mem_inter.mp hxIH).1)) hb
  intro y hy z hz hyz
  by_contra! hNeither
  have hInside (v : Fin 67) (hv : v ∈ H) (hvp : v ≠ p) : v ∈ I := by
    by_contra hh
    have hV : v ∈ H \ I := mem_sdiff.mpr ⟨hv,hh⟩
    rw [hp] at hV
    exact hvp (mem_singleton.mp hV)
  exact hI (hInside y hy hNeither.1) (hInside z hz hNeither.2) hyz.1.ne hyz.1

#print axioms rank_twelve_no_mark_maximum_omits_two_highs
end Erdos151.Order67
