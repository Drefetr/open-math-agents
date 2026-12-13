import Order67ThirteenHighTwelveTwoMarkTwoHubFourCycleGradeTenImpossible
import Order67ThirteenHighTwelveWordScreen

/-! Labelled physical bridge for the shared two-hub supplied graph. -/
namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private def hubI : Finset (Fin 13) := {11,12}
private def starI : Finset (Fin 13) := {2,3,4,5,6}
private def cycI : Finset (Fin 13) := {7,8,9,10}
private def markI : Finset (Fin 13) := {0,1}
private def leftI : Finset (Fin 13) := {7,8}
private def rightI : Finset (Fin 13) := {9,10}
def suppliedTwoHubRows : Array Nat := #[0,0,6144,6144,6144,6144,6144,1536,1536,384,384,124,124]
private def pat (i j : Fin 13) : Prop :=
  (i ∈ hubI ∧ j ∈ starI) ∨ (i ∈ starI ∧ j ∈ hubI) ∨
  (i ∈ leftI ∧ j ∈ rightI) ∨ (i ∈ rightI ∧ j ∈ leftI)
private instance (i j : Fin 13) : Decidable (pat i j) := by unfold pat; infer_instance
private def nb (i : Fin 13) : Finset (Fin 13) := univ.filter (pat i)

private theorem bit_spec : ∀ i j : Fin 13, (row suppliedTwoHubRows i).testBit j = true ↔ pat i j := by decide +kernel
private theorem label_partition : (univ : Finset (Fin 13)) = ((hubI ∪ starI) ∪ cycI) ∪ markI := by decide +kernel
private theorem label_disjoint : Disjoint hubI starI ∧ Disjoint hubI cycI ∧ Disjoint hubI markI ∧
    Disjoint starI cycI ∧ Disjoint starI markI ∧ Disjoint cycI markI := by decide +kernel
private theorem label_cards : starI.card = 5 ∧ cycI.card = 4 ∧ markI.card = 2 := by decide +kernel
private theorem nb_card : ∀ i : Fin 13, (nb i).card = if i ∈ hubI then 5 else if i ∈ markI then 0 else 2 := by decide +kernel
private theorem cycle_neighbour : ∀ i j : Fin 13, i ∈ cycI → pat i j → j ∈ cycI := by decide +kernel
private theorem hub_star_edge : ∀ i j : Fin 13, i ∈ hubI → j ∈ starI → pat i j := by decide +kernel

theorem two_hub_labelled_original_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (e : Fin 13 ↪ Fin 67) (hImg : univ.map e = H)
    (hBits : ∀ i j : Fin 13, (row suppliedTwoHubRows i).testBit j = true ↔ Bare G (e i) (e j))
    (hMarkCount : (H.filter fun z => spokes G H z = 8).card = 2)
    (hGrade0 : bareDegree G (e 0) = 8) (hGrade1 : bareDegree G (e 1) = 8)
    (hGrade11 : bareDegree G (e 11) = 10) (hGrade12 : bareDegree G (e 12) = 10) : False := by
  let A := hubI.map e
  let D := starI.map e
  let C := cycI.map e
  let M := markI.map e
  have hHmem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hAdj (i j : Fin 13) : Bare G (e i) (e j) ↔ pat i j := (hBits i j).symm.trans (bit_spec i j)
  have hNbr (i : Fin 13) : bareRow G (e i) ∩ H = (nb i).map e := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzRow,hzH⟩ := mem_inter.mp hz
      rw [← hImg] at hzH
      obtain ⟨j,_,rfl⟩ := mem_map.mp hzH
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hAdj i j).mp (mem_filter.mp hzRow).2⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hAdj i j).mpr (mem_filter.mp hj).2⟩,hHmem j⟩
  have hCard (i : Fin 13) : (bareRow G (e i) ∩ H).card = if i ∈ hubI then 5 else if i ∈ markI then 0 else 2 := by
    rw [hNbr,card_map,nb_card]
  have hSp0 : spokes G H (e 0) = 8 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) (e 0)).1
    have hh := hCard 0
    have hn : (0 : Fin 13) ∉ hubI := by decide +kernel
    have hm : (0 : Fin 13) ∈ markI := by decide +kernel
    rw [if_neg hn,if_pos hm] at hh
    omega
  have hSp1 : spokes G H (e 1) = 8 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) (e 1)).1
    have hh := hCard 1
    have hn : (1 : Fin 13) ∉ hubI := by decide +kernel
    have hm : (1 : Fin 13) ∈ markI := by decide +kernel
    rw [if_neg hn,if_pos hm] at hh
    omega
  have hMcard : M.card = 2 := by rw [show M = markI.map e from rfl,card_map]; exact label_cards.2.2
  have hMsub : M ⊆ H.filter (fun z => spokes G H z = 8) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    have hi' : i = 0 ∨ i = 1 := by simpa [markI] using hi
    rcases hi' with rfl | rfl
    · exact mem_filter.mpr ⟨hHmem 0,hSp0⟩
    · exact mem_filter.mpr ⟨hHmem 1,hSp1⟩
  have hMarks : (H.filter fun z => spokes G H z = 8) = M :=
    (eq_of_subset_of_card_le hMsub (by omega)).symm
  have hShape : H = ((A ∪ D) ∪ C) ∪ M := by
    rw [← hImg,label_partition,map_union,map_union,map_union]
  have hAeq : A = ({e 11,e 12} : Finset (Fin 67)) := by simp [A,hubI]
  have hCeq : C = ({e 7,e 9,e 8,e 10} : Finset (Fin 67)) := by
    simp only [C,cycI,map_insert,map_singleton]
    ext z; simp only [mem_insert,mem_singleton]; tauto
  have hAD : Disjoint A D := (disjoint_map e).mpr label_disjoint.1
  have hAC : Disjoint A C := (disjoint_map e).mpr label_disjoint.2.1
  have hAM : Disjoint A M := (disjoint_map e).mpr label_disjoint.2.2.1
  have hDC : Disjoint D C := (disjoint_map e).mpr label_disjoint.2.2.2.1
  have hDM : Disjoint D M := (disjoint_map e).mpr label_disjoint.2.2.2.2.1
  have hCM : Disjoint C M := (disjoint_map e).mpr label_disjoint.2.2.2.2.2
  have hD5 : D.card = 5 := by rw [show D = starI.map e from rfl,card_map]; exact label_cards.1
  have hC4 : C.card = 4 := by rw [show C = cycI.map e from rfl,card_map]; exact label_cards.2.1
  have hHubCap : ∀ z ∈ A, bareDegree G z ≤ 10 := by
    intro z hz
    rw [hAeq] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  have hHighA : ∀ z ∈ A, (bareRow G z ∩ H).card = 5 := by
    intro z hz
    rw [hAeq] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hCard,hubI]
  have hMIso : ∀ z ∈ M, (bareRow G z ∩ H).card = 0 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    have hi' : i = 0 ∨ i = 1 := by simpa [markI] using hi
    rcases hi' with rfl | rfl <;> simp [hCard,hubI,markI]
  have hCross : ∀ u ∈ A, ∀ z ∈ D, Bare G u z := by
    intro u hu z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    exact (hAdj i j).mpr (hub_star_edge i j hi hj)
  have hTwo : ∀ z ∈ D ∪ C, (bareRow G z ∩ H).card = 2 := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      have hh := hCard i
      have hn : i ∉ hubI := fun h => (Finset.disjoint_left.mp label_disjoint.1) h hi
      have hm : i ∉ markI := fun h => (Finset.disjoint_left.mp label_disjoint.2.2.2.2.1) hi h
      simp [hn,hm] at hh
      exact hh
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      have hh := hCard i
      have hn : i ∉ hubI := fun h => (Finset.disjoint_left.mp label_disjoint.2.1) h hi
      have hm : i ∉ markI := fun h => (Finset.disjoint_left.mp label_disjoint.2.2.2.2.2) hi h
      simp [hn,hm] at hh
      exact hh
  have hCold : ∀ z ∈ C, bareRow G z ∩ H ⊆ C := by
    intro z hz w hw
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    rw [hNbr i] at hw
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    exact mem_map.mpr ⟨j,cycle_neighbour i j hi (mem_filter.mp hj).2,rfl⟩
  have he79 : Bare G (e 7) (e 9) := (hAdj 7 9).mpr (by decide +kernel)
  have he98 : Bare G (e 9) (e 8) := (hAdj 9 8).mpr (by decide +kernel)
  have he810 : Bare G (e 8) (e 10) := (hAdj 8 10).mpr (by decide +kernel)
  have he107 : Bare G (e 10) (e 7) := (hAdj 10 7).mpr (by decide +kernel)
  have hxy : e 11 ≠ e 12 := fun h => (by decide : (11 : Fin 13) ≠ 12) (e.injective h)
  rw [hAeq] at hShape hAD hAC hAM hHubCap hHighA hCross
  exact AfterIsolation.two_hub_four_cycle_grade_ten_impossible ctx hH ha hGrade11 hxy hShape hD5 hC4 hMcard
    hAD hAC hAM hDC hDM hCM hHubCap hMIso hHighA hMarks hCross hTwo hCold hCeq he79 he98 he810 he107

#print axioms two_hub_labelled_original_impossible
end Erdos151.Order67.RankTwelveProfile
