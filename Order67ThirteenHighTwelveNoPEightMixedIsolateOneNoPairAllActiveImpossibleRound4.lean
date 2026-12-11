import Order67ThirteenHighTwelveNoPEightMixedIsolateOneNoPairProfilesRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneDoubleTwoSinglesRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneSingleDoubleCapRound4
/-! Two double centers demand four edges from three single centers of total capacity three. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem no_p_eight_one_isolate_no_pair_all_active_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM0 : (noPEightPairMembers G H).card = 0) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    let Z := X.filter (fun p => (F p).card = 0)
    Z.card = 0 → False := by
  intro U X F Z hZ0
  let D := X.filter (fun p => (F p).card = 2)
  let S := X.filter (fun p => (F p).card = 1)
  have hProf := no_p_eight_one_isolate_no_pair_profiles_round4 ctx hH hAlpha hP h8 hI1 hM0
  change X.card = 5 ∧ Z.card ≤ 1 ∧ D.card = Z.card + 2 ∧
    (∀ p ∈ X, (F p).card ≤ 2) at hProf
  have hD2 : D.card = 2 := by omega
  have hDZ : D ⊆ X := filter_subset _ _
  have hSX : S ⊆ X := filter_subset _ _
  have hS1 (p : Fin 67) (hp : p ∈ S) : (F p).card = 1 := (mem_filter.mp hp).2
  have hDis : Disjoint S D := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpD
    have h1 := (mem_filter.mp hpS).2
    have h2 := (mem_filter.mp hpD).2
    omega
  have hSeq : S = X \ D := by
    ext p
    constructor
    · intro hp
      exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun hd => Finset.disjoint_left.mp hDis hp hd⟩
    · intro hp
      have hpX := (mem_sdiff.mp hp).1
      have hpNotD := (mem_sdiff.mp hp).2
      have hpNot0 : (F p).card ≠ 0 := by
        intro he
        have hpZ : p ∈ Z := mem_filter.mpr ⟨hpX,he⟩
        have hh : 0 < Z.card := card_pos.mpr ⟨p,hpZ⟩
        omega
      have hpNot2 : (F p).card ≠ 2 := fun he => hpNotD (mem_filter.mpr ⟨hpX,he⟩)
      have hpCap := hProf.2.2.2 p hpX
      have hp1 : (F p).card = 1 := by omega
      exact mem_filter.mpr ⟨hpX,hp1⟩
  have hS3 : S.card = 3 := by
    rw [hSeq,card_sdiff_of_subset hDZ,hProf.1,hD2]
  have hDouble (p : Fin 67) (hpD : p ∈ D) : 2 ≤ bareContacts G S p := by
    have hpX := (mem_filter.mp hpD).1
    have hpH := (mem_sdiff.mp hpX).1
    have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
    have hp2 := (mem_filter.mp hpD).2
    exact no_p_eight_one_isolate_double_two_single_contacts_round4 ctx hH hAlpha hP h8 hI1
      hpH hp8 hp2 hS3 hSX hS1
  have hSingle (p : Fin 67) (hpS : p ∈ S) : bareContacts G D p ≤ 1 :=
    no_p_eight_one_isolate_single_double_cap_round4 ctx hH hAlpha hP h8 hI1 hM0
      hpS hS3 hSX hDZ hDis hS1
  have hLower := sum_le_sum (s := D) hDouble
  have hUpper := sum_le_sum (s := S) hSingle
  have hSwap : (∑ p ∈ D, bareContacts G S p) = ∑ p ∈ S, bareContacts G D p :=
    sum_bareContacts_comm D S
  simp only [sum_const,smul_eq_mul,mul_one,hD2,hS3] at hLower hUpper
  omega
#print axioms no_p_eight_one_isolate_no_pair_all_active_impossible_round4
end Erdos151.Order67
