import Order67ThirteenHighTenOneHighNonbareLowBudget

/-! A grade-ten root with nine high bare neighbours constrains all nine contact rows at once. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_nine_neighbours_contact_counts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      let P := H.filter (Bare G x)
      (P.filter (fun y => bareContacts G H y = 2)).card +
        4*(P.filter (fun y => 3 ≤ bareContacts G H y)).card ≤ 13 := by
  intro H x hx10 hx9
  let P := H.filter (Bare G x)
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
  have hxOut : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hx => (mem_filter.mp hx).2.1.ne rfl⟩
  have hAll (y : Fin 67) (hy : y ∈ J) : Bare G x y := (mem_filter.mp hy).2
  have hxB : bareContacts G J x = 10 := by
    change (J.filter (Bare G x)).card = 10
    rw [filter_eq_self.mpr hAll,hJc]
  have hxO : ordinaryContacts G J x = 10 := by
    change (J.filter (G.Adj x)).card = 10
    rw [filter_eq_self.mpr (fun y hy => (hAll y hy).1),hJc]
  have hxL : ordinaryContacts G (J \ H) x = 1 := by
    change ((J \ H).filter (G.Adj x)).card = 1
    rw [filter_eq_self.mpr (fun y hy => (hAll y (mem_sdiff.mp hy).1).1),hLc]
  have hxP : bareContacts G P x = 9 := by
    change (P.filter (Bare G x)).card = 9
    rw [filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2),hPc]
  have hRange (y : Fin 67) (hy : y ∈ P) : 1 ≤ a y ∧ a y ≤ 4 := by
    have hb := (mem_filter.mp hy).2
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,⟨hb.1.symm,fun ⟨w,h₁,h₂⟩ => hb.2 ⟨w,h₂,h₁⟩⟩⟩⟩,(hRows y hy).2.1⟩
  let s (y : Fin 67) := 13 + (if a y = 2 then 1 else 0) + (if a y = 4 then 2 else 0)
  have hScore (y : Fin 67) (hy : y ∈ P) :
      2*(bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ s y + purity G y := by
    have hyH := (mem_filter.mp hy).1
    obtain ⟨hb6,_,_,hc7,hb9⟩ := hRows y hy
    have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    have hh := hRange y hy
    have hCase : a y = 1 ∨ a y = 2 ∨ a y = 3 ∨ a y = 4 := by omega
    rcases hCase with h1|h2|h3|h4
    · change bareContacts G H y = 1 at h1
      simpa [s,a,h1] using (one_high_low_score ctx ha hyH hb6 (by omega) h1).1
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
  have hW := (rooted_weighted_scores ctx hH h5 hI hLocal hxOut
    (show 5*J.card+13 ≤ effective G J by rw [hJc]; exact hFloor)
    hxB.ge hxO.ge hxL.ge 2 (fun y => 2*(bareDegree G y-5)+G.degree y) s
    (fun _ _ => Nat.le_add_right _ _) (fun y hy => hScore y (hPJ.symm ▸ hy))).2
  rw [← hPJ,hxP,hPc,hJc] at hW
  change 2*(13+E+(10-max 2 9))+15*9+108+1 ≤ (∑ y ∈ P,s y)+17*10 at hW
  have hPH : P ⊆ H := filter_subset _ _
  have hInd : G.IsIndepSet P := hI.mono (by intro j hj; exact (mem_inter.mp (hPJ ▸ hj)).1)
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
  have hPoint (y : Fin 67) (hy : y ∈ P) :
      (if a y = 2 then 1 else 0)+(if 3 ≤ a y then 4 else 0)+s y = 11+2*a y := by
    have hh := hRange y hy
    have hCase : a y = 1 ∨ a y = 2 ∨ a y = 3 ∨ a y = 4 := by omega
    rcases hCase with ht|ht|ht|ht <;> simp [s,ht]
  have hCount := sum_congr rfl hPoint
  have hRhs : (∑ y ∈ P, (11+2*a y)) = 9*11+2*N := by
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hPc]
  rw [hRhs,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at hCount
  simp only [sum_const,smul_eq_mul,mul_one,hPc] at hCount
  change (P.filter (fun y => a y = 2)).card + (P.filter (fun y => 3 ≤ a y)).card*4 +
    (∑ y ∈ P,s y) = 9*11+2*N at hCount
  change (P.filter (fun y => a y = 2)).card + 4*(P.filter (fun y => 3 ≤ a y)).card ≤ 13
  omega

#print axioms rank_ten_original_nine_neighbours_contact_counts
end Erdos151.Order67.RankTenJoint
