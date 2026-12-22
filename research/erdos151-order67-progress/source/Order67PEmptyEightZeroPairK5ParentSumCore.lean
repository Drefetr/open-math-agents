import Order67PEmptyEightZeroPairK5Contract

/-! Counting the three omitted hubs forces one of two selected centers to have
at least two hub contacts. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph

private theorem bareContacts_mono_parentSum {G : SimpleGraph (Fin 67)}
    {S T : Finset (Fin 67)} (hST : S ⊆ T) (v : Fin 67) :
    bareContacts G S v ≤ bareContacts G T v :=
  by classical exact card_le_card (filter_subset_filter _ hST)

theorem zero_pair_k5_selected_parent_sum_forces_double
    {G : SimpleGraph (Fin 67)} {U Z S : Finset (Fin 67)} {D Q : Fin 67}
    (hZsub : Z ⊆ U)
    (hZcard : Z.card = 3)
    (hSprofile : S = {D, Q}) (hDQ : D ≠ Q)
    (hParents : ∀ z ∈ Z, ∃ c, c ∈ S ∧ Bare G c z)
    (hDcount : bareContacts G U D = 1) :
    2 ≤ bareContacts G U Q := by
  classical
  have hEach : ∀ z ∈ Z, 1 ≤ bareContacts G S z := by
    intro z hz
    obtain ⟨c, hcS, hcz⟩ := hParents z hz
    have hcz' : Bare G z c := by
      refine ⟨hcz.1.symm, ?_⟩
      intro hcommon
      rcases hcommon with ⟨w, hwz, hwc⟩
      exact hcz.2 ⟨w, hwc, hwz⟩
    have hMem : c ∈ S.filter (Bare G z) := mem_filter.mpr ⟨hcS, hcz'⟩
    have : 0 < (S.filter (Bare G z)).card := card_pos.mpr ⟨c, hMem⟩
    simpa [bareContacts] using this
  have hByOmitted : 3 ≤ ∑ z ∈ Z, bareContacts G S z := by
    calc
      3 = Z.card := hZcard.symm
      _ = ∑ z ∈ Z, 1 := by simp
      _ ≤ ∑ z ∈ Z, bareContacts G S z := sum_le_sum (fun z hz => hEach z hz)
  have hSwap := (sum_bareContacts_comm (G := G) S Z).symm
  have hByCenters : 3 ≤ ∑ c ∈ S, bareContacts G U c := by
    calc
      3 ≤ ∑ z ∈ Z, bareContacts G S z := hByOmitted
      _ = ∑ c ∈ S, bareContacts G Z c := hSwap
      _ ≤ ∑ c ∈ S, bareContacts G U c :=
        sum_le_sum (fun c hc => bareContacts_mono_parentSum hZsub c)
  rw [hSprofile] at hByCenters
  rw [Finset.sum_insert (by simp [hDQ]), Finset.sum_singleton] at hByCenters
  have hPair : 3 ≤ bareContacts G U D + bareContacts G U Q := by simpa using hByCenters
  rw [hDcount] at hPair
  omega

theorem zero_pair_k5_D_E_single_centers_impossible
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {x A D E : Fin 67}
    (hUeq : U = H.filter (fun z => ElevenHighThirteen.spokes G H z = 8))
    (hUcard : U.card = 8) (hJ : G.IsIndepSet J) (hxOmit : x ∉ J)
    (hRootCenter : A ∈ J ∩ H) (hAout : A ∉ U) (hAx : Bare G A x)
    (hNoPair : ∀ u ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8),
        u ≠ v → ¬ Bare G u v)
    (hk5 : (J ∩ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8)).card = 5)
    (hSlack : (∑ z ∈ J ∩ H, (7 - ElevenHighThirteen.spokes G H z)) +
      bareRemainingExcess G H J x +
      (∑ z ∈ (H \ J).erase x,
        (2 - bareContacts G (J ∩ H) z -
          (if z ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8)).card)
    (hCenters : (J ∩ H) \ U = {D, E}) (hDE : D ≠ E)
    (hDcount : bareContacts G U D = 1) (hEcount : bareContacts G U E = 1) :
    False := by
  classical
  let S := (J ∩ H) \ U
  let Z := U \ J
  have hUFilter : H.filter (fun y => ElevenHighThirteen.spokes G H y = 8) = U := hUeq.symm
  have hk5' : (J ∩ U).card = 5 := by simpa [hUFilter] using hk5
  have hOmit : Z.card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change Z.card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5'] at hs
    omega
  have hParent : ∀ z ∈ Z, ∃ c, c ∈ S ∧ Bare G c z := by
    intro z hz
    by_cases hzx : z = x
    · subst z
      exact ⟨A, by simpa [S] using And.intro hRootCenter hAout, hAx⟩
    · have hzFilter : z ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8) := by
        simpa [hUeq] using (mem_sdiff.mp hz).1
      obtain ⟨c, hcJH, hcNotFilter, hcz⟩ :=
        zero_pair_k5_omitted_hub_has_selected_nonhub_parent
          hJ hxOmit hNoPair hk5 hSlack hzFilter (mem_sdiff.mp hz).2 hzx
      have hcNotU : c ∉ U := by simpa [hUeq] using hcNotFilter
      exact ⟨c, by simpa [S] using And.intro hcJH hcNotU, hcz⟩
  have hDouble := zero_pair_k5_selected_parent_sum_forces_double
    (U := U) (Z := Z) (S := S) (D := D) (Q := E)
    sdiff_subset hOmit (by simpa [S] using hCenters) hDE hParent hDcount
  omega

open Classical in
theorem zero_pair_k5_d_root_D_E_single_row_impossible
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {d e D E : Fin 67}
    (hUeq : U = H.filter (fun z => ElevenHighThirteen.spokes G H z = 8))
    (hUcard : U.card = 8) (hJ : G.IsIndepSet J) (hdOmit : d ∉ J)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hNoPair : ∀ u ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8),
        u ≠ v → ¬ Bare G u v)
    (hk5 : (J ∩ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8)).card = 5)
    (hSlack : (∑ z ∈ J ∩ H, (7 - ElevenHighThirteen.spokes G H z)) +
      bareRemainingExcess G H J d +
      (∑ z ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) z -
          (if z ∈ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => ElevenHighThirteen.spokes G H y = 8)).card)
    (hS7 : (J ∩ H).card = 7)
    (hDout : D ∉ U)
    (hEselected : E ∈ J ∩ H) (hEout : E ∉ U) (hDE : D ≠ E)
    (hDFiber : U.filter (Bare G D) = {d})
    (hEFiber : U.filter (Bare G E) = {e}) :
    False := by
  have hUsub : U ⊆ H := by rw [hUeq]; exact filter_subset _ _
  have hk5U : (J ∩ U).card = 5 := by
    simpa [hUeq] using hk5
  have hSCard : ((J ∩ H) \ U).card = 2 := by
    have hInter : (J ∩ H) ∩ U = J ∩ U := by
      ext z
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨hzJ, hzH⟩, hzU⟩
        exact ⟨hzJ, hzU⟩
      · rintro ⟨hzJ, hzU⟩
        exact ⟨⟨hzJ, hUsub hzU⟩, hzU⟩
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hInter, hS7, hk5U] at hs
    omega
  have hPairSub : ({D, E} : Finset (Fin 67)) ⊆ (J ∩ H) \ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_sdiff.mpr ⟨hDselected, hDout⟩
    · exact mem_sdiff.mpr ⟨hEselected, hEout⟩
  have hCenters : (J ∩ H) \ U = {D, E} := by
    symm
    apply eq_of_subset_of_card_le hPairSub
    rw [hSCard]
    simp [hDE]
  have hDcount : bareContacts G U D = 1 := by
    change (U.filter (Bare G D)).card = 1
    rw [hDFiber]
    simp
  have hEcount : bareContacts G U E = 1 := by
    change (U.filter (Bare G E)).card = 1
    rw [hEFiber]
    simp
  exact zero_pair_k5_D_E_single_centers_impossible
    hUeq hUcard hJ hdOmit hDselected hDout hDd hNoPair hk5 hSlack
    hCenters hDE hDcount hEcount

#print axioms zero_pair_k5_selected_parent_sum_forces_double
#print axioms zero_pair_k5_D_E_single_centers_impossible
#print axioms zero_pair_k5_d_root_D_E_single_row_impossible

end Erdos151.Order67.ThirteenHighThirteen
