import Order67ThirteenHighNineGradeEightPrivate

/-! Saturation of the ordinary-low cap under the tight private budget. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- If a maximum nine-set retains seven bare contacts to an omitted high,
has at most sixteen private outsiders, and satisfies `S + q = 7`, then every
selected high saturates its ordinary-low cap `5 + 3(8-b)`. -/
theorem nine_saturates_thirteen_of_tight_budget
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hOrdLow : ∀ v ∈ H, ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v))
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hPriv16 : (oneContact G I (univ \ I)).card ≤ 16)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I)
    (hr : bareContacts G I u = 7)
    (hTight : (I ∩ H).card + bareContacts G (I \ H) u = 7) :
    (∀ v ∈ I ∩ H,
        ordinaryContacts G (lows H) v = 5 + 3 * (8 - bareDegree G v)) ∧
      (∑ v ∈ I ∩ H, (8 - bareDegree G v)) = 3 * (I ∩ H).card - 12 := by
  classical
  let S := I ∩ H
  let F := ∑ v ∈ S, (8 - bareDegree G v)
  let q := bareContacts G (I \ H) u
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hQ : q ≤ ordinaryContacts G (I \ H) u := bare_contacts_le_ordinary_contacts _ _
  have hPrivate : (oneContact G I (univ \ I)).card + 2 ≤ 2 * I.card := by
    rw [hI9]; omega
  have hL := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => hDegree v)
    hu huI hQ hPrivate
  rw [hH, hI9] at hL
  change 2 * 67 + 15 * S.card + 2 + q ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * 9 + 2 * 13 at hL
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
  have hFbound : F ≤ 3 * S.card - 12 := by omega
  have hUpperCap : (∑ v ∈ S, (5 + 3 * (8 - bareDegree G v))) ≤
      5 * S.card + 3 * F := by
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    have : (∑ v ∈ S, 3 * (8 - bareDegree G v)) = 3 * F := by
      rw [← mul_sum]
    omega
  have hSumOrdLe : (∑ x ∈ S, ordinaryContacts G (lows H) x) ≤
      ∑ x ∈ S, (5 + 3 * (8 - bareDegree G x)) :=
    sum_le_sum (fun x hx => hOrdLow x (mem_inter.mp hx).2)
  have hFge : 3 * S.card - 12 ≤ F := by
    change S.card + q = 7 at hTight
    omega
  have hFeq : F = 3 * S.card - 12 := le_antisymm hFbound hFge
  have hSat : ∀ v ∈ S, ordinaryContacts G (lows H) v = 5 + 3 * (8 - bareDegree G v) := by
    intro v hv
    by_contra hne
    have hlt : ordinaryContacts G (lows H) v < 5 + 3 * (8 - bareDegree G v) :=
      lt_of_le_of_ne (hOrdLow v (mem_inter.mp hv).2) hne
    have hStrict : (∑ x ∈ S, ordinaryContacts G (lows H) x) <
        ∑ x ∈ S, (5 + 3 * (8 - bareDegree G x)) :=
      sum_lt_sum (fun x hx => hOrdLow x (mem_inter.mp hx).2) ⟨v, hv, hlt⟩
    have hSucc : (∑ x ∈ S, ordinaryContacts G (lows H) x) + 1 ≤
        ∑ x ∈ S, (5 + 3 * (8 - bareDegree G x)) := Nat.succ_le_of_lt hStrict
    change S.card + q = 7 at hTight
    omega
  exact ⟨by simpa [S] using hSat, by simpa [S, F] using hFeq⟩

#print axioms nine_saturates_thirteen_of_tight_budget

end Erdos151.Order67.ElevenHighThirteen
