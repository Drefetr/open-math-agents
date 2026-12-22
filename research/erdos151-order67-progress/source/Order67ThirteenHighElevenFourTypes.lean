import Order67ThirteenHighElevenFourTerminal

/-! The two nonhub types and centered cap at the four-hub marked terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_four_eights_terminal_nonhub_types
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 4)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hJ : G.IsIndepSet J) (hn : J.card = 11)
    (hWidth : (J ∩ H).card = 5) (hRet : bareContacts G (J \ H) u = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ a ∈ J ∩ X, ∃ b ∈ J ∩ X, b ≠ a ∧ J ∩ X = {a,b} ∧
      21 ≤ bareDegree G a + bareDegree G b ∧
      bareContacts G J u ≤ 7 ∧
      (7 ≤ bareContacts G J u → bareDegree G a = 11 ∧ bareDegree G b = 11) := by
  intro U X a ha
  obtain ⟨hJU,hJX2,_,_,h48,hU9,_⟩ := rank_eleven_four_eights_terminal_profile
    c hH hAlpha hMany huH hu8 hJ hn hWidth hRet
  let S := J ∩ H
  let V := J ∩ U
  let T := J ∩ X
  have haT : a ∈ T := ha
  change T.card = 2 at hJX2
  obtain ⟨b,hbEq⟩ := card_eq_one.mp (show (T.erase a).card = 1 by
    rw [card_erase_of_mem haT,hJX2])
  have hbE : b ∈ T.erase a := hbEq.symm ▸ mem_singleton_self _
  obtain ⟨hba,hbT⟩ := mem_erase.mp hbE
  have hT : T = {a,b} := by rw [←insert_erase haT,hbEq]
  have hV3 : V.card = 3 := by
    change J ∩ U = U.erase u at hJU
    change (J ∩ U).card = 3
    rw [hJU,card_erase_of_mem (mem_filter.mpr ⟨huH,hu8⟩ : u ∈ U),show U.card = 4 from hMany]
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have he : S \ V = T := by ext x; simp [S,V,T,X,U]; tauto
  have hSum := sum_sdiff (f := bareDegree G) hVS
  rw [he,hT,sum_pair hba.symm] at hSum
  have hVRaw := sum_le_sum (s := V) (g := fun _ => 9) hU9
  rw [sum_const,smul_eq_mul,hV3] at hVRaw
  have ha11 := (bare_degree_le_independence_number G a).trans_eq hAlpha
  have hb11 := (bare_degree_le_independence_number G b).trans_eq hAlpha
  change 48 ≤ ∑ x ∈ S, bareDegree G x at h48
  have hMin : 21 ≤ bareDegree G a + bareDegree G b := by omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)) hn
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  have hTot := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hTot
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hTot
  exact ⟨b,hbT,hba,hT,hMin,by omega,fun h => ⟨by omega,by omega⟩⟩

#print axioms rank_eleven_four_eights_terminal_nonhub_types
end Erdos151.Order67
