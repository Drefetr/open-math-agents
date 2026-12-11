import Order67ThirteenHighTenSelectedMateDeltaFiveActualSaturatedColumnsRound4
/-! Saturated high rows have grade exactly eight. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K J R : Finset (Fin 67)} {v w z u y : Fin 67}
open Classical in
theorem thirteen_ten_saturated_high_rows_grade_eight_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hJ : G.IsIndepSet J) (hRJ : R ⊆ J ∩ H)
    (hRnotK : ∀ r ∈ R, r ∉ K)
    (hR4 : R.card = 4) (hSum : (∑ r ∈ R, bareDegree G r) = 32)
    (hRows : ∀ r ∈ R, bareContacts G (((K ∩ H).erase w).erase y) r = 1)
    (hRoot : ∀ t ∈ H, G.Adj v t → t ∈ K)
    (hW : w ∈ H) (hw7 : spokes G H w = 7)
    (hZ : z ∈ H) (hz7 : spokes G H z = 7)
    (hOutside : ∀ t ∈ H, t ∉ K → t ∉ J → t = v ∨ t = z ∨ t = u)
    (hNoU : ∀ r ∈ R, ¬ Bare G r u) :
    ∀ r ∈ R, bareDegree G r = 8 := by
  let S := ((K ∩ H).erase w).erase y
  have hEach (r : Fin 67) (hr : r ∈ R) : bareDegree G r ≤ 8 := by
    have hrJ := (mem_inter.mp (hRJ hr)).1
    have hrH := (mem_inter.mp (hRJ hr)).2
    have hrCap := hGrade r hrH
    by_contra hn
    have hr9 : bareDegree G r = 9 := by omega
    have hrNot7 := thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hGrade hrH
    have hrSpokes := hSpokes r hrH
    have hrSplit := bare_grade_spoke_split (G := G) (H := H) r
    let P := S.filter (Bare G r)
    let B := H.filter (Bare G r)
    have hp1 : P.card = 1 := hRows r hr
    have hMissMark (t : Fin 67) (htH : t ∈ H) (ht7 : spokes G H t = 7) : ¬ Bare G r t := by
      intro hrt
      have htRow : t ∈ bareRow G r ∩ H :=
        mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _,hrt⟩,htH⟩
      exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH hrH hr9 t htRow ht7
    have hSub : B ⊆ insert y P := by
      intro t ht
      have htH := (mem_filter.mp ht).1
      have hrt := (mem_filter.mp ht).2
      have htJ : t ∉ J := by intro htJ; exact hJ hrJ htJ hrt.1.ne hrt.1
      by_cases htK : t ∈ K
      · by_cases hty : t = y
        · exact mem_insert.mpr (Or.inl hty)
        · have htw : t ≠ w := by intro he; subst t; exact hMissMark w hW hw7 hrt
          exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ mem_erase.mpr ⟨ hty,mem_erase.mpr
            ⟨ htw,mem_inter.mpr ⟨ htK,htH⟩⟩⟩,hrt⟩))
      · rcases hOutside t htH htK htJ with he | he | he
        · subst t; exact False.elim (hRnotK r hr (hRoot r hrH hrt.1.symm))
        · subst t; exact False.elim (hMissMark z hZ hz7 hrt)
        · subst t; exact False.elim (hNoU r hr hrt)
    have hb2 : B.card ≤ 2 := by
      have hs := card_le_card hSub
      have hi := card_insert_le y P
      omega
    change bareContacts G H r ≤ 2 at hb2
    have hne : spokes G H r ≠ 7 := fun he => hrNot7 he hr9
    omega
  have hSumEq : (∑ r ∈ R, bareDegree G r) = ∑ _r ∈ R, (8 : Nat) := by
    simp [hSum,hR4]
  exact (Finset.sum_eq_sum_iff_of_le hEach).mp hSumEq
#print axioms thirteen_ten_saturated_high_rows_grade_eight_round4
end
end Erdos151.Order67.ElevenHighThirteen
