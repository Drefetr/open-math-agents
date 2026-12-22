import Order67ThirteenHighNineGradeEightOrdinary

/-! The retained-contact budget at a maximum nine-set with thirteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Parametric retained-contact budget: the private penalty zero case is linear
in the high count, with slope two. -/
theorem nine_retained_budget_of_card
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hOrdLow : ∀ v ∈ H, ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v))
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    (I ∩ H).card + bareContacts G (I \ H) u + 3 * bareContacts G I u ≤ 4 + 2 * H.card := by
  classical
  let S := I ∩ H
  let F := ∑ v ∈ S, (8 - bareDegree G v)
  let q := bareContacts G (I \ H) u
  change S.card + q + 3 * bareContacts G I u ≤ 4 + 2 * H.card
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hQ : q ≤ ordinaryContacts G (I \ H) u := bare_contacts_le_ordinary_contacts _ _
  have hPriv := ordinary_private_budget_of_local (P := ∅) hG hLocal
    (empty_subset _) (by simp)
  change (oneContact G I (univ \ I)).card + (∅ : Finset (Fin 67)).card ≤
    2 * I.card at hPriv
  have hPrivate : (oneContact G I (univ \ I)).card + 0 ≤ 2 * I.card := by
    simpa using hPriv
  have hL := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => hDegree v)
    hu huI hQ hPrivate
  rw [hI9] at hL
  change 2 * 67 + 15 * S.card + 0 + q ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * 9 + 2 * H.card at hL
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hBarePart := bareContacts_partition (I := I) (H := H) (G := G) u
  change q + bareContacts G S u = bareContacts G I u at hBarePart
  have hF : (∑ v ∈ S, bareDegree G v) + F = 8 * S.card := by
    dsimp [F]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (8 : Nat) := sum_congr rfl (fun v hv =>
        Nat.add_sub_of_le (hGrade v (mem_inter.mp hv).2))
      _ = _ := by simp [Nat.mul_comm]
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hSumLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hSumLow
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hUpper := sum_le_sum (s := S) (fun v hv => hOrdLow v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hUpper
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) ≤ S.card * 5 + 3 * F at hUpper
  omega

open Classical in
/-- For any maximum nine-set and omitted high `u`,
`|I∩H| + r_L + 3r ≤ 30` at thirteen highs. -/
theorem nine_retained_thirteen_budget
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hOrdLow : ∀ v ∈ H, ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v))
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    (I ∩ H).card + bareContacts G (I \ H) u + 3 * bareContacts G I u ≤ 30 := by
  have := nine_retained_budget_of_card hG hNo14 hAlpha hLow hGrade hOrdLow hI hI9 hu huI
  omega

#print axioms nine_retained_thirteen_budget

end Erdos151.Order67.ElevenHighThirteen
