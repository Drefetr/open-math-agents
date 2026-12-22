import Order67ThirteenHighElevenTwoASelected
import Order67ThirteenHighElevenIsolatedShortage

/-! Every omitted nonisolate has exactly two selected nonisolate contacts at an A terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_two_eights_a_terminal_crossings
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (huH : u ∈ H) (hu7 : spokes G H u = 7)
    (hu9 : bareDegree G u = 9) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hJ6 : (J ∩ H).card = 6) (hJ2 : (J ∩ isolates G H).card = 2)
    (hδ : sevenDeficit G H J = 4) (hr : bareContacts G (J \ H) u = 5)
    (hP2 : ((J ∩ H).filter fun x => bareDegree G x = 10).card = 2)
    (hRet : H.filter (Bare G u) ⊆ J) (hRaw : (∑ x ∈ J, bareDegree G x) = 79) :
    let U := isolates G H
    let S := (J ∩ H) \ U
    let T := (H \ U) \ J
    T.card = 7 ∧ (∀ x ∈ T, bareContacts G S x = 2) := by
  intro U S T
  let P := (J ∩ H).filter fun x => bareDegree G x = 10
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have huT : u ∈ T := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨huH,huU⟩,huJ⟩
  have hUJ : U ⊆ J := by
    have hh : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by rw [hTwo,hJ2])
    exact hh ▸ inter_subset_left
  have hV : (H \ U).card = 11 := by rw [card_sdiff_of_subset isolates_subset,hH,hTwo]
  have hS4 : S.card = 4 := by
    have he : (J ∩ H) ∩ U = J ∩ U := by ext x; simp only [mem_inter]; exact
      ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
    have hh := card_sdiff_add_card_inter (J ∩ H) U
    rw [he,hJ6,show (J ∩ U).card = 2 from hJ2] at hh
    change S.card + 2 = 6 at hh
    omega
  have hT7 : T.card = 7 := by
    have hPart := card_sdiff_add_card_inter (H \ U) J
    have he : (H \ U) ∩ J = S := by ext x; simp [S]; tauto
    rw [he,hV,hS4] at hPart
    change T.card + 4 = 11 at hPart
    omega
  have hPart (x : Fin 67) (hx : x ∈ H) : bareContacts G (J ∩ H) x = bareContacts G S x := by
    have h := bareContacts_partition (G := G) (I := J ∩ H) (H := U) x
    have h0 : ((J ∩ H) ∩ U).filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hIso y (mem_inter.mp (mem_filter.mp hy).1).2 x hx (mem_filter.mp hy).2.1.symm
    change bareContacts G S x + (((J ∩ H) ∩ U).filter (Bare G x)).card = _ at h
    rw [h0,card_empty,add_zero] at h
    exact h.symm
  let Z := T.erase u
  have hZ : Z ⊆ (H \ J).erase u := by
    intro x hx
    obtain ⟨hxu,⟨⟨hxH,_⟩,hxJ⟩⟩ := (mem_erase.mp hx).imp_right (fun h =>
      (mem_sdiff.mp h).imp_left mem_sdiff.mp)
    exact mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  have hZD : Disjoint Z U := Finset.disjoint_left.mpr fun x hx =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hx).2).1).2
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMark := rank_eleven_isolated_marked_budget_with_omitted_shortages c hH hIso hJ
    (mem_sdiff.mpr ⟨huH,huJ⟩) hZ hZD
  rw [hδ,hJ11,hJ2,hTwo,hr,if_neg huU] at hMark
  have hLower (x : Fin 67) (hx : x ∈ T) : 2 ≤ bareContacts G S x := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    by_cases hxu : x = u
    · subst x
      have hR : (H.filter (Bare G u)).card = 2 := by
        have hh := bareContacts_partition (G := G) (I := univ) (H := H) u
        rw [univ_inter] at hh
        change spokes G H u + (H.filter (Bare G u)).card = bareDegree G u at hh
        omega
      have hSub : H.filter (Bare G u) ⊆ (J ∩ H).filter (Bare G u) := fun y hy =>
        mem_filter.mpr ⟨mem_inter.mpr ⟨hRet hy,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2⟩
      have hh := card_le_card hSub
      rw [hR] at hh
      change 2 ≤ bareContacts G (J ∩ H) u at hh
      rwa [hPart u huH] at hh
    · have hh := single_le_sum (s := Z) (f := fun y => 2 - bareContacts G (J ∩ H) y)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hxu,hx⟩)
      rw [hPart x hxH] at hh
      omega
  obtain ⟨hPType,hAType⟩ := rank_eleven_two_eights_a_selected_types c hH hAlpha hTwo hJ11 hJ6 hJ2 hδ hP2 hRaw
  have hPS : P ⊆ S := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,(hPType x hx).1⟩
  have hCap (x : Fin 67) (hx : x ∈ S) :
      bareContacts G T x ≤ if x ∈ P then 5 else 2 := by
    have hSub : T ⊆ H := sdiff_subset.trans sdiff_subset
    have hh : bareContacts G T x ≤ bareContacts G H x := card_le_card (filter_subset_filter _ hSub)
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at hCut
    change spokes G H x + bareContacts G H x = bareDegree G x at hCut
    by_cases h : x ∈ P
    · have h10 := (mem_filter.mp h).2
      have h5 := (hPType x h).2
      rw [if_pos h]
      omega
    · obtain ⟨h9,h7⟩ := hAType x (mem_sdiff.mpr ⟨hx,h⟩)
      rw [if_neg h]
      omega
  let f := fun x => bareContacts G T x
  have hHiP := sum_le_sum (s := P) (f := f) (g := fun _ => 5) (fun x hx => by
    have hh := hCap x (hPS hx)
    rwa [if_pos hx] at hh)
  have hHiA := sum_le_sum (s := S \ P) (f := f) (g := fun _ => 2) (fun x hx => by
    have hh := hCap x (mem_sdiff.mp hx).1
    rwa [if_neg (mem_sdiff.mp hx).2] at hh)
  rw [sum_const,smul_eq_mul,show P.card = 2 from hP2] at hHiP
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset hPS,hS4,show P.card = 2 from hP2] at hHiA
  have hHi := sum_sdiff (f := f) hPS
  have hSwap := sum_bareContacts_comm (G := G) S T
  change (∑ x ∈ S, f x) = _ at hSwap
  have hUpper : (∑ x ∈ T, bareContacts G S x) ≤ 14 := by omega
  refine ⟨hT7,?_⟩
  intro x hx
  have hh := sum_le_sum (s := T.erase x) (f := fun _ => 2)
    (fun y hy => hLower y (mem_erase.mp hy).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hT7] at hh
  have hAdd := sum_erase_add T (fun y => bareContacts G S y) hx
  have h2 := hLower x hx
  omega

#print axioms rank_eleven_two_eights_a_terminal_crossings
end Erdos151.Order67
