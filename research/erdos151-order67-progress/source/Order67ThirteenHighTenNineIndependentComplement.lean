import Order67ThirteenHighTenNineNeighbourWeight
import Order67ThirteenHighTenImpureNeighbourTriangle

/-! An independent complement forces at least three two-contact rows and at most one higher-contact row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem rank_ten_original_nine_neighbours_independent_complement {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      let P := H.filter (Bare G x)
      G.IsIndepSet ((H \ P : Finset (Fin 67)) : Set (Fin 67)) →
        3 ≤ (P.filter (fun y => bareContacts G H y = 2)).card ∧
        (P.filter (fun y => 3 ≤ bareContacts G H y)).card ≤ 1 := by
  intro H x hx10 hx9 P hRest
  let J := bareRow G x
  let a := bareContacts G H
  let N := ∑ y ∈ P,a y
  let E := bareHighExcess G H J
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have h5 (v : Fin 67) (hv : v ∈ H) := (by decide : 5 ≤ 6).trans (hHigh v hv)
  obtain ⟨hxH,hPc,hJc,hPJ,hLc,hI,hLocal,hFloor,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = J ∩ H at hPJ
  change P.card = 9 at hPc
  change J.card = 10 at hJc
  change (J \ H).card = 1 at hLc
  have hPH : P ⊆ H := filter_subset _ _
  have hInd : G.IsIndepSet P := hI.mono (by intro j hj; exact (mem_inter.mp (hPJ ▸ hj)).1)
  have hRange (y : Fin 67) (hy : y ∈ P) : 1 ≤ a y ∧ a y ≤ 4 := by
    have hb := (mem_filter.mp hy).2
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,⟨hb.1.symm,fun ⟨w,h₁,h₂⟩ => hb.2 ⟨w,h₂,h₁⟩⟩⟩⟩,(hRows y hy).2.1⟩
  let s (y : Fin 67) := 12+(if a y=2 then 2 else 0)+(if a y=3 then 1 else 0)+(if a y=4 then 3 else 0)
  have hScore (y : Fin 67) (hy : y ∈ P) :
      2*(bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ s y + purity G y := by
    have hyH := (mem_filter.mp hy).1
    obtain ⟨hb6,_,_,hc7,hb9⟩ := hRows y hy
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    have hh := hRange y hy
    have hCase : a y = 1 ∨ a y = 2 ∨ a y = 3 ∨ a y = 4 := by omega
    rcases hCase with h1|h2|h3|h4
    · change bareContacts G H y = 1 at h1
      have h8 : bareDegree G y ≤ 8 := by omega
      have sc := one_high_low_score ctx ha hyH hb6 h8 h1
      by_cases he : bareDegree G y = 8
      · have hLP (v : Fin 67) (hv : v ∉ H) (hyv : G.Adj y v) : Bare G y v := by
          by_contra hnB
          have hvN : v ∈ nonbareOrdinary G y ∩ lows H := mem_inter.mpr
            ⟨mem_filter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv,hnB⟩,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
          have hh := one_high_nonbare_low_extra_budget ctx ha hyH hb6 h1.le
            (T := {v}) (by simp) (singleton_subset_iff.mpr hvN)
          simp [he] at hh
        have hp : PureAt G y := by
          by_contra hImp
          obtain ⟨u,hu,v,hv,huv,_,_⟩ := impure_low_pure_neighbour_triangle hy (mem_filter.mp hy).2 hInd hLP hImp
          have hSub : H \ insert x P ⊆ H \ P := fun j hj =>
            mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun hjP => (mem_sdiff.mp hj).2 (mem_insert_of_mem hjP)⟩
          exact hRest (hSub hu) (hSub hv) huv.ne huv
        rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hp,show purity G y = 1 by simp [purity,hp]]
        simp only [s,a,h1] at *
        omega
      · simpa [s,a,h1] using sc.2 (by omega)
    · change bareContacts G H y = 2 at h2
      have h3 : bareContacts G H y ≤ 3 := by omega
      have hSc := thin_high_low_score ctx ha hb6 hb9 h3
        (fun hg => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha h5 hg h3)
      simpa [s,a,h2] using hSc
    · change bareContacts G H y = 3 at h3
      have hSc := thin_high_low_score ctx ha hb6 hb9 h3.le
        (fun hg => grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha h5 hg h3.le)
      simpa [s,a,h3] using hSc
    · change bareContacts G H y = 4 at h4
      have hTop := (initial_high_caps ctx hH ha hyH).2.2.2.2
      have hTen : bareDegree G y ≠ 10 := by omega
      simp only [s,a,h4] at *
      by_cases h9 : bareDegree G y = 9 <;> simp [h9,hTen,h4] at hTop ⊢ <;> omega
  obtain ⟨hE,hW⟩ := nine_high_neighbourhood_weight_two ctx hH ha hHigh hx10 hx9 s hScore
  change 7 ≤ E at hE
  change 2*(14+E)+74 ≤ ∑ y ∈ P,s y at hW
  have hEm : (∑ y ∈ P, bareContacts G P y) = 0 :=
    sum_eq_zero (fun y hy => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      hInd hy (mem_filter.mp hj).1 (mem_filter.mp hj).2.1.ne (mem_filter.mp hj).2.1)))
  have hEq := sum_sdiff (f := bareContacts G P) hPH
  rw [hEm,add_zero,sum_bareContacts_comm (G := G) H P] at hEq
  have hOutside : H \ J = H \ P := by rw [hPJ]; ext j; simp [and_comm]
  have hOE : E = ∑ y ∈ H \ P, (bareContacts G P y-2) := by
    change (∑ y ∈ H \ J, (bareContacts G (J ∩ H) y-2)) = _
    rw [← hPJ,hOutside]
  have hOc : (H \ P).card = 4 := by rw [card_sdiff_of_subset hPH,hH,hPc]
  have hLe := sum_le_sum (s := H \ P) (fun (y : Fin 67) (_ : y ∈ H \ P) =>
    show bareContacts G P y ≤ bareContacts G P y-2+2 by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hOc,hEq,← hOE] at hLe
  change N ≤ E+4*2 at hLe
  let n2 := (P.filter fun y => a y=2).card
  let n3 := (P.filter fun y => 3≤a y).card
  have hMax (y : Fin 67) (hy : y ∈ P) :
      s y ≤ 12+(if a y=2 then 2 else 0)+(if 3≤a y then 3 else 0) := by
    have hh := hRange y hy
    have hCases : a y=1 ∨ a y=2 ∨ a y=3 ∨ a y=4 := by omega
    rcases hCases with h|h|h|h <;> simp [s,h]
  have hScoreSum := sum_le_sum hMax
  have hUpper : (∑ y ∈ P, (12+(if a y=2 then 2 else 0)+(if 3≤a y then 3 else 0))) =
      9*12+n2*2+n3*3 := by
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,smul_eq_mul,hPc,n2,n3]
  rw [hUpper] at hScoreSum
  have hCost (y : Fin 67) (hy : y ∈ P) :
      s y + (if 3≤a y then 3 else 0) = 10+2*a y := by
    have hh := hRange y hy
    have hCases : a y=1 ∨ a y=2 ∨ a y=3 ∨ a y=4 := by omega
    rcases hCases with h|h|h|h <;> simp [s,h]
  have hCount := sum_congr rfl hCost
  have hRhs : (∑ y ∈ P, (10+2*a y)) = 9*10+2*N := by
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hPc]
  rw [hRhs,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hCount
  change (∑ y ∈ P,s y)+n3*3 = 9*10+2*N at hCount
  change 3 ≤ n2 ∧ n3 ≤ 1
  omega

#print axioms rank_ten_original_nine_neighbours_independent_complement
end Erdos151.Order67.RankTenJoint
