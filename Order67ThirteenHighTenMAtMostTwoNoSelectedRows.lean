import Order67ThirteenHighTenMAtMostTwoNoSelectedProfile
import Order67ThirteenHighThirteenPSevenSupport

/-! Graph-level row totals in the residual two-mark, no-selected-seven case. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_no_selected_two_mark_row_totals
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ w ∈ K ∩ H,
      bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∀ x ∈ K ∩ H, spokes G H x = 5 ∨ spokes G H x = 6) ∧
      (bareContacts G H w = 2 ∨ bareContacts G H w = 3) ∧
      (∀ x ∈ K ∩ H, x ≠ w →
        bareContacts G H x = 3 ∨ bareContacts G H x = 4) ∧
      (∀ z ∈ H.filter (fun x => spokes G H x = 7),
        bareContacts G (K ∩ H) z ≤ 1) ∧
      14 ≤ ∑ x ∈ K ∩ H, bareContacts G H x ∧
      (∑ x ∈ K ∩ H, bareContacts G H x) ≤ 15 ∧
      12 ≤ ∑ z ∈ (H \ K) \ (H.filter (fun x => spokes G H x = 7)),
        bareContacts G (K ∩ H) z := by
  let T := K ∩ H
  let M := H.filter (fun x => spokes G H x = 7)
  obtain ⟨w,hw,hwb,hOther,hMarkContacts,hDeltaLo,hDeltaHi⟩ :=
    thirteen_ten_mle2_no_selected_two_mark_profile
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  have hTcard : T.card = 5 := by simpa [T] using hWidth
  have hDegreeSum : (∑ x ∈ T, bareDegree G x) = 44 := by
    have hRest : (∑ x ∈ T.erase w, bareDegree G x) = 9 * (T.erase w).card := by
      calc
        _ = ∑ x ∈ T.erase w, (9 : ℕ) := sum_congr rfl (by
          intro x hx
          exact hOther x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
        _ = _ := by simp [Nat.mul_comm]
    have hsplit := sum_erase_add T (fun x => bareDegree G x) hw
    rw [hRest, card_erase_of_mem hw, hTcard] at hsplit
    rw [hwb] at hsplit
    norm_num at hsplit
    exact hsplit.symm
  let delta := ∑ x ∈ T, (7 - spokes G H x)
  have hEachSpoke (x : Fin 67) (hx : x ∈ T) : spokes G H x ≤ 6 := by
    have hxH := (mem_inter.mp hx).2
    have hs := hSpokes x hxH
    have hn := hNoSel x hx
    omega
  have hSpokeSum : (∑ x ∈ T, spokes G H x) + delta = 35 := by
    have hRows (x : Fin 67) (hx : x ∈ T) :
        spokes G H x + (7 - spokes G H x) = 7 := by
      have hs := hEachSpoke x hx
      omega
    have h := sum_congr rfl hRows
    rw [sum_add_distrib, sum_const, smul_eq_mul, hTcard] at h
    simpa [delta, Nat.mul_comm] using h
  have hDeltaLo' : 5 ≤ delta := by simpa [delta, T] using hDeltaLo
  have hDeltaHi' : delta ≤ 6 := by simpa [delta, T] using hDeltaHi
  have hDeltaRange : delta = 5 ∨ delta = 6 := by omega
  have hDefLo (x : Fin 67) (hx : x ∈ T) : 1 ≤ 7 - spokes G H x := by
    have hs := hEachSpoke x hx
    omega
  have hDefHi (x : Fin 67) (hx : x ∈ T) : 7 - spokes G H x ≤ 2 := by
    let d : Fin 67 → ℕ := fun y => 7 - spokes G H y
    have hRest : 4 ≤ ∑ y ∈ T.erase x, d y := by
      have hRows := sum_le_sum (s := T.erase x) (f := fun _ => (1 : ℕ))
        (g := d)
        (by
          intro y hy
          exact hDefLo y (mem_of_mem_erase hy))
      rw [sum_const, smul_eq_mul, card_erase_of_mem hx] at hRows
      rw [hTcard] at hRows
      omega
    have hEquation : (∑ y ∈ T.erase x, d y) + d x = delta := by
      calc
        _ = ∑ y ∈ T, d y := sum_erase_add T d hx
        _ = delta := rfl
    change d x ≤ 2
    omega
  have hSpokeFiveSix : ∀ x ∈ T, spokes G H x = 5 ∨ spokes G H x = 6 := by
    intro x hx
    have hlo := hDefLo x hx
    have hhi := hDefHi x hx
    omega
  have hWContact : bareContacts G H w = 2 ∨ bareContacts G H w = 3 := by
    have hs := hSpokeFiveSix w hw
    have hc := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
      (G := G) (H := H) w
    rw [hwb] at hc
    omega
  have hOtherContact : ∀ x ∈ T, x ≠ w →
      bareContacts G H x = 3 ∨ bareContacts G H x = 4 := by
    intro x hx hxw
    have hb := hOther x hx hxw
    have hs := hSpokeFiveSix x hx
    have hc := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
      (G := G) (H := H) x
    rw [hb] at hc
    omega
  have hRowIdentity :
      (∑ x ∈ T, bareContacts G H x) + (∑ x ∈ T, spokes G H x) =
        ∑ x ∈ T, bareDegree G x := by
    have hEach (x : Fin 67) (hx : x ∈ T) :
        bareContacts G H x + spokes G H x = bareDegree G x := by
      have hc := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
        (G := G) (H := H) x
      have hs := bare_grade_spoke_split (G := G) (H := H) x
      omega
    have h := sum_congr rfl hEach
    simpa [sum_add_distrib] using h
  have hTotal :
      14 ≤ ∑ x ∈ T, bareContacts G H x ∧
      (∑ x ∈ T, bareContacts G H x) ≤ 15 := by
    rw [hDegreeSum] at hRowIdentity
    rcases hDeltaRange with h5 | h6
    · have : (∑ x ∈ T, bareContacts G H x) = 14 := by omega
      omega
    · have : (∑ x ∈ T, bareContacts G H x) = 15 := by omega
      omega
  have hMsub : M ⊆ H \ K := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hz7 := (mem_filter.mp hz).2
    have hzK : z ∉ K := by
      intro hzKin
      exact hNoSel z (mem_inter.mpr ⟨hzKin,hzH⟩) hz7
    exact mem_sdiff.mpr ⟨hzH,hzK⟩
  have hSameRows : (∑ x ∈ T, bareContacts G (H \ K) x) =
      (∑ x ∈ T, bareContacts G H x) := by
    apply sum_congr rfl
    intro x hx
    have hxK := (mem_inter.mp hx).1
    have hFilter : H.filter (Bare G x) = (H \ K).filter (Bare G x) := by
      ext y
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hyH,hxy⟩
        refine ⟨⟨hyH,?_⟩,hxy⟩
        intro hyK
        have hne : x ≠ y := hxy.1.ne
        exact hK hxK hyK hne hxy.1
      · rintro ⟨⟨hyH,_⟩,hxy⟩
        exact ⟨hyH,hxy⟩
    simp [bareContacts,hFilter]
  have hSwap := sum_bareContacts_comm (G := G) T (H \ K)
  have hTotalOutside : 14 ≤ ∑ z ∈ H \ K, bareContacts G T z := by
    calc
      _ ≤ ∑ x ∈ T, bareContacts G H x := hTotal.1
      _ = ∑ x ∈ T, bareContacts G (H \ K) x := hSameRows.symm
      _ = _ := hSwap
  have hMsum : (∑ z ∈ M, bareContacts G T z) ≤ 2 := by
    calc
      _ ≤ ∑ _ ∈ M, (1 : ℕ) := sum_le_sum (by
        intro z hz
        exact hMarkContacts z hz)
      _ = M.card := by simp
      _ = 2 := by simpa [M] using hm
  have hSplitRows := sum_sdiff (f := fun z => bareContacts G T z) hMsub
  change (∑ z ∈ (H \ K) \ M, bareContacts G T z) +
      (∑ z ∈ M, bareContacts G T z) =
        ∑ z ∈ H \ K, bareContacts G T z at hSplitRows
  have hResidual : 12 ≤ ∑ z ∈ (H \ K) \ M, bareContacts G T z := by omega
  exact ⟨w,hw,hwb,hOther,hSpokeFiveSix,hWContact,hOtherContact,hMarkContacts,hTotal.1,hTotal.2,
    hResidual⟩

#print axioms thirteen_ten_mle2_no_selected_two_mark_row_totals

end

end Erdos151.Order67.ElevenHighThirteen
