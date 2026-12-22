import Order67ThirteenHighTenRootedInitialCapLuna
import Order67ThirteenHighTenGradeEightPureFromThirdRowLuna

/-! Weight five balances the pure grade-nine and lower-grade rows in a full high neighbourhood. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open scoped Classical

theorem ten_high_neighbourhood_weighted_sums {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y) (hx : bareContacts G H x = 10) (w K : ℕ) (hK : 3 ≤ K)
    (hScore : ∀ y ∈ H.filter (Bare G x), w*(bareDegree G y-5) + ordinaryContacts G (lows H) y ≤
      (K-bareContacts G H y) + purity G y) :
    let P := H.filter (Bare G x)
    let E := bareHighExcess G H P
    let N := ∑ y ∈ P, bareContacts G H y
    w*(13+E) + N + 88 ≤ 10*K ∧ N ≤ E+6 ∧
      (∑ y ∈ P, bareContacts G (H \ insert x P) y) + 10 ≤ N := by
  intro P E N
  let Q := H \ insert x P
  obtain ⟨_,hxH,hPcard,hInd,_,_,_,_,_,_,_,hRows⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  change P.card = 10 at hPcard
  have hPH : P ⊆ H := filter_subset _ _
  have hRow := (top_high_contact_rooted_joint_score ctx hH ha hHigh hx w
    (fun y => w*(bareDegree G y-5)+G.degree y) (fun y => K-bareContacts G H y)
    (fun y _ => Nat.le_add_right _ _) hScore).2
  change w*(13+E)+258 ≤ (∑ y ∈ P, (K-bareContacts G H y))+170 at hRow
  have hSum : (∑ y ∈ P, (K-bareContacts G H y)) + (∑ y ∈ P, bareContacts G H y) = 10*K := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ P, K := sum_congr rfl (fun y hy => by have := (hRows y hy).2.1; omega)
      _ = _ := by simp [hPcard]
  have hEm : (∑ y ∈ P, bareContacts G P y) = 0 := by
    apply sum_eq_zero
    intro y hy
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      hInd hy (mem_filter.mp hj).1 (mem_filter.mp hj).2.1.ne (mem_filter.mp hj).2.1))
  have hEq := sum_sdiff (f := bareContacts G P) hPH
  rw [hEm,add_zero,sum_bareContacts_comm (G := G) H P] at hEq
  have hOutCount : (H \ P).card = 3 := by rw [card_sdiff_of_subset hPH,hH,hPcard]
  have hLe := sum_le_sum (s := H \ P) (fun (y : Fin 67) (_ : y ∈ H \ P) =>
    show bareContacts G P y ≤ (bareContacts G P y-2)+2 by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hOutCount,hEq] at hLe
  have hE : bareHighExcess G H P = ∑ y ∈ H \ P, (bareContacts G P y-2) := by
    simp [bareHighExcess,inter_eq_left.mpr hPH]
  have hQ (y : Fin 67) (hy : y ∈ P) : bareContacts G Q y+1 ≤ bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    have hs := card_le_card (filter_subset_filter (Bare G y) (show insert x Q ⊆ H from insert_subset hxH sdiff_subset))
    rw [filter_insert,if_pos (show Bare G y x from ⟨hb.1.symm,fun ⟨w,h₁,h₂⟩ => hb.2 ⟨w,h₂,h₁⟩⟩),
      card_insert_of_notMem (fun hx' => (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_insert_self _ _))] at hs
    exact hs
  have hQSum := sum_le_sum hQ
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hPcard] at hQSum
  change w*(13+E) + (∑ y ∈ P, bareContacts G H y) + 88 ≤ 10*K ∧
    (∑ y ∈ P, bareContacts G H y) ≤ bareHighExcess G H P + 6 ∧ _
  exact ⟨by omega,by omega,hQSum⟩

theorem rank_ten_original_ten_neighbours_omitted_contacts_le_sixteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x : Fin 67, bareContacts G H x = 10 →
      let P := H.filter (Bare G x)
      (∑ y ∈ P, bareContacts G H y) ≤ 26 ∧
      (∑ y ∈ P, bareContacts G (H \ insert x P) y) ≤ 16 := by
  intro H x hx
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hH : H.card = 13 := hc
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  obtain ⟨_,hxH,hPcard,hInd,_,_,_,_,_,_,_,hRows⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  change P.card = 10 at hPcard
  have hPH : P ⊆ H := filter_subset _ _
  have hLowScore (y : Fin 67) (hy : y ∈ P) :
      5*(bareDegree G y-5) + ordinaryContacts G (lows H) y ≤ (28-bareContacts G H y) + purity G y := by
    have hRow := hRows y hy
    have h3 := hRow.2.1
    have h9 := hRow.2.2.2.2.1
    by_cases hb : bareDegree G y = 9
    · have hp := hRow.2.2.2.2.2 hb
      have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
      rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hp,show purity G y = 1 by simp [purity,hp]]
      omega
    · have hTop := (initial_high_caps ctx hH ha (hPH hy)).2.2.2.2
      have hTen : bareDegree G y ≠ 10 := by omega
      have hl : ordinaryContacts G (lows H) y - purity G y ≤ 13-bareContacts G H y := by
        simpa [hb,hTen] using hTop
      omega
  obtain ⟨hW,hE,hQ⟩ := ten_high_neighbourhood_weighted_sums ctx hH ha hHigh hx 5 28 (by decide) hLowScore
  change 5*(13+bareHighExcess G H P) + (∑ y ∈ P, bareContacts G H y) + 88 ≤ 10*28 at hW
  change (∑ y ∈ P, bareContacts G H y) ≤ bareHighExcess G H P + 6 at hE
  change (∑ y ∈ P, bareContacts G Q y) + 10 ≤ ∑ y ∈ P, bareContacts G H y at hQ
  change (∑ y ∈ P, bareContacts G H y) ≤ 26 ∧ (∑ y ∈ P, bareContacts G Q y) ≤ 16
  constructor <;> omega

#print axioms ten_high_neighbourhood_weighted_sums
#print axioms rank_ten_original_ten_neighbours_omitted_contacts_le_sixteen
end Erdos151.Order67.RankTenJoint
