import Order67ThirteenHighTenJointWeights
import Order67TwelveHighElevenSevenConeGradeNine
import Order67NineAnchorLargeDensity

/-! Sound degree updates from bounds on the independent sets in a nonbare link. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card)
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card nonbare_ord_no_triangle
  bare_row_union_nonbare_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x : Fin 67} {H W : Finset (Fin 67)}

def nonbareRamseyCap : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | _ => 13

theorem nonbare_ramsey_bound (hG : G.CliqueFree 4) (hW : W ⊆ nonbareOrdinary G x)
    {k : ℕ} (hk : k ≤ 4) (hSmall : ∀ T ⊆ W, G.IsIndepSet T → T.card ≤ k) :
    W.card ≤ nonbareRamseyCap k := by
  have hTri : G.CliqueFreeOn (W : Set (Fin 67)) 3 := fun T hT =>
    nonbare_ord_no_triangle hG x (fun y hy => hW (hT hy))
  interval_cases k
  · change W.card ≤ 0
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp h
    have ht := hSmall {y} (singleton_subset_iff.mpr hy) (by simp)
    simp at ht
  · change W.card ≤ 2
    have hCl : G.IsClique (W : Set (Fin 67)) := by
      intro y hy z hz hne
      by_contra hNo
      have hI : G.IsIndepSet ({y,z} : Finset (Fin 67)) := by
        intro a ha b hb hab hEdge
        simp only [mem_coe,mem_insert,mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hNo hEdge
        · exact hNo hEdge.symm
        · exact hab rfl
      have hc := hSmall _ (insert_subset hy (singleton_subset_iff.mpr hz)) hI
      simp [hne] at hc
    by_contra! h
    obtain ⟨T,hTW,hT⟩ := exists_subset_card_eq (show 3 ≤ W.card by omega)
    exact hTri (coe_subset.mpr hTW) ⟨hCl.subset (coe_subset.mpr hTW),hT⟩
  · exact triangleFree_independentTwo_card_le_five hTri hSmall
  · exact triangleFree_independentThree_card_le_eight hTri hSmall
  · exact triangleFree_independentFour_card_le_thirteen ramseyThreeFiveOnFourteen hTri hSmall

theorem independent_extras_grade_budget {T : Finset (Fin 67)}
    (hAlpha : G.indepNum = 10) (hT : G.IsIndepSet T) (hSub : T ⊆ nonbareOrdinary G x) :
    bareDegree G x + T.card ≤ 10 := by
  obtain ⟨hI,hDis⟩ := bare_row_union_nonbare_independent hT hSub
  have hSize := hI.card_le_indepNum.trans_eq hAlpha
  rwa [card_union_of_disjoint hDis,bare_row_card] at hSize

theorem pure_of_no_independent_nonbare_neighbour
    (hSmall : ∀ T ⊆ nonbareOrdinary G x, G.IsIndepSet T → T.card ≤ 0) : PureAt G x := by
  intro y hy
  by_contra hn
  have hyN : y ∈ nonbareOrdinary G x := mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hy,hn⟩
  have hh := hSmall {y} (singleton_subset_iff.mpr hyN) (by simp)
  simp at hh

theorem degree_refinement (hG : G.CliqueFree 4) (hD : G.degree x ≤ 13) {ka kl : ℕ}
    (hka : ka ≤ 4) (hkl : kl ≤ 4)
    (hAll : ∀ T ⊆ nonbareOrdinary G x, G.IsIndepSet T → T.card ≤ ka)
    (hLow : ∀ T ⊆ nonbareOrdinary G x ∩ lows H, G.IsIndepSet T → T.card ≤ kl) :
    let b := bareDegree G x
    let h := bareContacts G H x
    let cap := min 13 (b + nonbareRamseyCap ka) - (if ka = 0 then 1 else 0)
    G.degree x - purity G x ≤ cap ∧
      ordinaryContacts G (lows H) x - purity G x ≤ min cap (b + nonbareRamseyCap kl) - h := by
  intro b h cap
  have hn := nonbare_ramsey_bound hG (Subset.rfl : nonbareOrdinary G x ⊆ nonbareOrdinary G x) hka hAll
  have hnn := nonbare_ord_card (G := G) x
  change (nonbareOrdinary G x).card + b = G.degree x at hnn
  have hd : G.degree x ≤ min 13 (b + nonbareRamseyCap ka) := le_min hD (by omega)
  have hp : (if ka = 0 then 1 else 0) ≤ purity G x := by
    by_cases hk : ka = 0
    · have hpure : PureAt G x := pure_of_no_independent_nonbare_neighbour (by simpa [hk] using hAll)
      simp [hk,purity,hpure]
    · simp [hk]
  have hd' : G.degree x - purity G x ≤ cap := by unfold cap; omega
  have hBareHigh : h ≤ ordinaryContacts G H x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hs := degree_partition G H x
  have hN := nonbare_ramsey_bound hG (inter_subset_left : nonbareOrdinary G x ∩ lows H ⊆ nonbareOrdinary G x) hkl hLow
  have hLsplit := card_filter_add_card_filter_not (s := (lows H).filter (G.Adj x)) (Bare G x)
  have hLbare : ((lows H).filter (G.Adj x)).filter (Bare G x) = (lows H).filter (Bare G x) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hLnonbare : ((lows H).filter (G.Adj x)).filter (fun y => ¬ Bare G x y) =
      nonbareOrdinary G x ∩ lows H := by
    ext y
    simp only [nonbareOrdinary,mem_filter,mem_inter,mem_neighborFinset]
    tauto
  rw [hLbare,hLnonbare] at hLsplit
  change bareContacts G (lows H) x + (nonbareOrdinary G x ∩ lows H).card = ordinaryContacts G (lows H) x at hLsplit
  have hb := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hb
  change h + bareContacts G (lows H) x = b at hb
  constructor
  · exact hd'
  · omega

theorem grade_ten_needs_five_high_bare_contacts (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hx10 : bareDegree G x = 10) : 5 ≤ bareContacts G H x := by
  let J := bareRow G x
  have hJ : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hN : J.card = 10 := (bare_row_card x).trans hx10
  have hLoc := ordinary_local_of_maximum_independent hJ (hN.trans hAlpha.symm)
  have hf := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLoc hN
  change 63 ≤ ElevenHighThirteen.effective G J at hf
  have hxJ : x ∉ J := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hxC : bareContacts G J x = 10 := by
    change (J.filter (Bare G x)).card = 10
    rw [(filter_eq_self (s := J)).mpr (fun y hy => (mem_filter.mp hy).2),hN]
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ y ∈ J, bareDegree G y) = ElevenHighThirteen.effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  have hUpper := ctx.raw_partition_bound J
  have hHigh := sum_le_sum (s := J ∩ H) (g := fun _ => 10) (fun y _ =>
    (bare_degree_le_independence_number G y).trans_eq hAlpha)
  rw [sum_const,smul_eq_mul] at hHigh
  have hPart := card_sdiff_add_card_inter J H
  have hCount : (J ∩ H).card = bareContacts G H x := (ManyHigh.bare_row_cut (G := G) (H := H) x).2
  omega

theorem initial_high_caps (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hxH : x ∈ H) :
    let b := bareDegree G x
    let h := bareContacts G H x
    let cap := if b = 10 then 9 else if b = 9 then 11 else 13
    h ≤ b ∧ b ≤ min 10 (h + 7) ∧ (h < 5 → b ≤ 9) ∧
      G.degree x - purity G x ≤ cap ∧ ordinaryContacts G (lows H) x - purity G x ≤ cap - h := by
  intro b h cap
  have hTop := (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hSp := seven_spokes ctx hH hAlpha x hxH
  have hb := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hb
  change h + spokes G H x = b at hb
  have hD : G.degree x ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) x
  have hD' : G.degree x - purity G x ≤ cap := by
    by_cases h10 : b = 10
    · have hs (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hTi : G.IsIndepSet T) : T.card ≤ 0 := by
        have hg := independent_extras_grade_budget hAlpha hTi hT
        change b + T.card ≤ 10 at hg
        omega
      have hh := degree_refinement (H := H) ctx.fourFree hD (by decide : 0 ≤ 4) (by decide : 0 ≤ 4) hs
        (fun T hT hTi => hs T (hT.trans inter_subset_left) hTi)
      have hg : bareDegree G x = 10 := h10
      simpa [cap,h10,hg,nonbareRamseyCap] using hh.1
    · by_cases h9 : b = 9
      · have hs (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hTi : G.IsIndepSet T) : T.card ≤ 1 := by
          have hg := independent_extras_grade_budget hAlpha hTi hT
          change b + T.card ≤ 10 at hg
          omega
        have hh := degree_refinement (H := H) ctx.fourFree hD (by decide : 1 ≤ 4) (by decide : 1 ≤ 4) hs
          (fun T hT hTi => hs T (hT.trans inter_subset_left) hTi)
        have hg : bareDegree G x = 9 := h9
        simpa [cap,h10,h9,hg,nonbareRamseyCap] using hh.1
      · simpa [cap,h10,h9] using (Nat.sub_le (G.degree x) (purity G x)).trans hD
  have hBareHigh : h ≤ ordinaryContacts G H x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hs := degree_partition G H x
  change b ≤ 10 at hTop
  refine ⟨by omega,le_min hTop (by omega),?_,hD',by omega⟩
  intro hh
  by_contra! hMore
  have hb10 : bareDegree G x = 10 := by change b = 10; omega
  have ht := grade_ten_needs_five_high_bare_contacts ctx hAlpha hb10
  change 5 ≤ h at ht
  omega

#print axioms nonbare_ramsey_bound
#print axioms independent_extras_grade_budget
#print axioms pure_of_no_independent_nonbare_neighbour
#print axioms degree_refinement
#print axioms grade_ten_needs_five_high_bare_contacts
#print axioms initial_high_caps
end Erdos151.Order67.RankTenJoint
