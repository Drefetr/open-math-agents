import Order67ThirteenHighElevenFourNearSpokeProfile
import Order67ThirteenHighThirteenPSevenSupport

/-! The selected rows in a four-isolate near-spoke terminal have total omitted
high-contact capacity six plus three plus three. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_four_near_spoke_capacity
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hu : u ∈ isolates G H \ J)
    (hJ : G.IsIndepSet J) (hSize : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (J \ H) u) :
    (∑ x ∈ (H \ J).filter (fun x => x ∉ isolates G H),
      bareContacts G (J ∩ H) x) ≤ 12 := by
  let U := isolates G H
  let S := J ∩ H
  let P := S.filter (fun x => bareDegree G x = 10)
  let Q := S.filter (fun x => bareDegree G x = 9)
  let T := (H \ J).filter (fun x => x ∉ U)
  have hProf := rank_eleven_four_near_spoke_profile c hH hAlpha hMany hTenCap
    hu hJ hSize hWidth hRet
  dsimp [U,S] at hProf
  rcases hProf with ⟨_,_,hPcard,hQcard,hUgrade,hSpoke,hClass,_⟩
  have hTsub : T ⊆ H := by
    intro x hx
    exact (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hZero (y : Fin 67) (hyS : y ∈ S) (hyU : y ∈ U) :
      bareContacts G T y = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hpos' : 0 < (T.filter (Bare G y)).card := by simpa [bareContacts] using hpos
    obtain ⟨x,hx⟩ := card_pos.mp hpos'
    have hxT := (mem_filter.mp hx).1
    have hxy := (mem_filter.mp hx).2
    exact hIso y hyU x (hTsub hxT) hxy.1
  have hHcap (y : Fin 67) (hy : y ∈ S) :
      bareContacts G T y ≤ bareContacts G H y := by
    have hsub : T.filter (Bare G y) ⊆ H.filter (Bare G y) :=
      filter_subset_filter _ hTsub
    have hh := card_le_card hsub
    change bareContacts G T y ≤ bareContacts G H y at hh
    exact hh
  have hPcap (y : Fin 67) (hy : y ∈ P) : bareContacts G T y ≤ 6 := by
    have hyS := (mem_filter.mp hy).1
    have hy10 := (mem_filter.mp hy).2
    have hyNotU : y ∉ U := by
      intro hyU
      have hy8 := hUgrade y hyS hyU
      omega
    have hy4 := (hSpoke y hyS hyNotU).1 hy10
    have hc := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
      (G := G) (H := H) y
    rw [hy10,hy4] at hc
    norm_num at hc
    have hh := hHcap y hyS
    omega
  have hQcap (y : Fin 67) (hy : y ∈ Q) : bareContacts G T y ≤ 3 := by
    have hyS := (mem_filter.mp hy).1
    have hy9 := (mem_filter.mp hy).2
    have hyH := (mem_inter.mp hyS).2
    have hyNotU : y ∉ U := by
      intro hyU
      have hy8 := hUgrade y hyS hyU
      omega
    have hy6 := (hSpoke y hyS hyNotU).2 hy9
    have hc := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
      (G := G) (H := H) y
    rw [hy9,hy6] at hc
    norm_num at hc
    have hh := hHcap y hyS
    omega
  have hRow (y : Fin 67) (hy : y ∈ S) :
      bareContacts G T y ≤ (if y ∈ P then 6 else 0) + (if y ∈ Q then 3 else 0) := by
    by_cases hyU : y ∈ U
    · have hz := hZero y hy hyU
      rw [hz]
      simp
    · have htype := hClass y hy hyU
      rcases htype with h10 | h9
      · have hyP : y ∈ P := mem_filter.mpr ⟨hy,h10⟩
        have hyQ : y ∉ Q := by
          intro hq
          have h9 := (mem_filter.mp hq).2
          omega
        have hc := hPcap y hyP
        simp [hyP,hyQ]
        omega
      · have hyQ : y ∈ Q := mem_filter.mpr ⟨hy,h9⟩
        have hyP : y ∉ P := by
          intro hp
          have h10 := (mem_filter.mp hp).2
          omega
        have hc := hQcap y hyQ
        simp [hyP,hyQ]
        omega
  have hAllRows :
      (∑ y ∈ S, bareContacts G T y) ≤
        (∑ y ∈ S, (if y ∈ P then 6 else 0)) +
        (∑ y ∈ S, (if y ∈ Q then 3 else 0)) := by
    calc
      _ ≤ ∑ y ∈ S, ((if y ∈ P then 6 else 0) + (if y ∈ Q then 3 else 0)) :=
        sum_le_sum hRow
      _ = _ := by rw [sum_add_distrib]
  have hPsub : P ⊆ S := filter_subset _ _
  have hQsub : Q ⊆ S := filter_subset _ _
  have hPsum : (∑ y ∈ S, if y ∈ P then 6 else 0) = 6 * P.card := by
    rw [← sum_filter]
    have hEq : S.filter (fun y => y ∈ P) = P := by
      ext y
      simp [hPsub]
    rw [hEq,sum_const,smul_eq_mul]
    omega
  have hQsum : (∑ y ∈ S, if y ∈ Q then 3 else 0) = 3 * Q.card := by
    rw [← sum_filter]
    have hEq : S.filter (fun y => y ∈ Q) = Q := by
      ext y
      simp [hQsub]
    rw [hEq,sum_const,smul_eq_mul]
    omega
  have hSwap := sum_bareContacts_comm (G := G) T S
  have hUpper : (∑ x ∈ T, bareContacts G S x) ≤ 12 := by
    rw [← hSwap] at hAllRows
    rw [hPsum,hQsum,hPcard,hQcard] at hAllRows
    norm_num at hAllRows
    exact hAllRows
  exact hUpper

#print axioms rank_eleven_four_near_spoke_capacity

end Erdos151.Order67
