import Order67PEmptyFourMixedRaw
import Order67PEmptyFourLeafParents

/-! At least three spokes have a bare parent. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_leaf_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let M := U.filter fun y => bareDegree G y = 9
    let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
    3 ≤ M.card ∧ M.card ≤ 4 ∧ K.card + M.card ≤ 9 ∧
      (M.card = 3 → ∃ a ∈ H, bareDegree G a = 10 ∧ spokes G H a = 7) := by
  intro U X M K
  obtain ⟨hGrade,hA,⟨J,_,_,_,_,hX4,hX7,_,hRaw⟩⟩ :=
    noP_four_mixed_raw_bounds hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  change 40 ≤ M.card + ∑ x ∈ J ∩ X, bareDegree G x at hRaw
  change (J ∩ X).card = 4 at hX4
  have hm4 := card_le_card (filter_subset (fun x => bareDegree G x = 9) U)
  change M.card ≤ U.card at hm4
  rw [show U.card = 4 from hCount] at hm4
  have hAtype (hm : M.card ≤ 3) : ∃ a ∈ H, bareDegree G a = 10 ∧ spokes G H a = 7 := by
    by_contra! hNone
    have hCap (x : Fin 67) (hx : x ∈ J ∩ X) : bareDegree G x ≤ 9 := by
      have hh := (mem_sdiff.mp (mem_inter.mp hx).2).1
      have hn := hNone x hh
      have hb := hGrade x hh
      have hc := hX7 x hx
      omega
    have hh := sum_le_sum (s := J ∩ X) (g := fun _ => 9) hCap
    simp only [sum_const,nsmul_eq_mul,hX4] at hh
    omega
  have hm3 : 3 ≤ M.card := by
    by_contra! hm
    obtain ⟨a,ha,ha10,ha7⟩ := hAtype (by omega)
    have hb : 3 ≤ M.card := hA a ha ha10 ha7
    omega
  obtain ⟨f,hf⟩ := (noP_four_grade_nine_hub_parents hG hNo14 hH hLow hSpokes hAlpha hP hCount).2
  have hMatch := (noP_four_mixed_matching hG hNo14 hH hLow hSpokes hAlpha hP hCount).2
  have hInj : Set.InjOn f (↑M : Set (Fin 67)) := by
    intro a ha b hb he
    obtain ⟨haU,ha9⟩ := mem_filter.mp (show a ∈ M from ha)
    obtain ⟨hbU,hb9⟩ := mem_filter.mp (show b ∈ M from hb)
    obtain ⟨hfa,haf,_⟩ := hf a haU ha9
    obtain ⟨_,hbf,_⟩ := hf b hbU hb9
    have h := (hMatch a haU (f a) (mem_sdiff.mp hfa).1 haf).2.1
    have hh : b ∈ U.filter (G.Adj (f a)) := mem_filter.mpr ⟨hbU,he.symm ▸ hbf.1.symm⟩
    rw [h] at hh
    exact (mem_singleton.mp hh).symm
  have hInto : M.image f ⊆ X \ K := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨haU,ha9⟩ := mem_filter.mp ha
    obtain ⟨hfa,haf,_⟩ := hf a haU ha9
    exact mem_sdiff.mpr ⟨hfa,fun h => (mem_filter.mp h).2 a haU haf.1.symm⟩
  have hK := card_le_card hInto
  rw [card_image_of_injOn hInj] at hK
  have hX9 : X.card = 9 := by rw [card_sdiff_of_subset (filter_subset _ _),hH,hCount]
  have hKX : K ⊆ X := filter_subset _ _
  rw [card_sdiff_of_subset hKX,hX9] at hK
  have hk9 := card_le_card hKX
  exact ⟨hm3,hm4,by omega,fun hm => hAtype hm.le⟩

#print axioms noP_four_mixed_leaf_count
end Erdos151.Order67.ThirteenHighThirteen
