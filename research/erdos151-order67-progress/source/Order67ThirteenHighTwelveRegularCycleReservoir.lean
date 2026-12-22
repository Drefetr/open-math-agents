import Order67ThirteenHighTwelveThreeMarkCycleExact
import Order67ThirteenHighTwelveThreeMarksActualCycleTenReservoir

/-! In the regular three-mark case, the actual ten-cycle forces the eighteen-low bound on every alternating support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

def EighteenLowSupport (G : SimpleGraph (Fin 67)) (H S : Finset (Fin 67)) : Prop :=
  ∃ D : Finset (Fin 67), D = (lows H).filter (fun l => bareContacts G S l = 0) ∧
    18 ≤ D.card ∧
    (∀ x ∈ H \ S, bareContacts G D x = 4 ∧
      (∑ y ∈ (H \ S).erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1) ∧
    (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧ ∀ T ⊆ D, Safe G T → T.card ≤ 5

def RegularThreeMarkCycles (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  let M := H.filter (fun z => spokes G H z = 8)
  ∃ (split : Bool) (f : Fin 10 ↪ Fin 67), univ.map f = H \ M ∧
    (∀ i j, (Bare G (f i) (f j) ↔ ThreeMarkCycles.step split i = j ∨ ThreeMarkCycles.step split j = i) ∧
      (G.Adj (f i) (f j) ↔ ThreeMarkCycles.step split i = j ∨ ThreeMarkCycles.step split j = i)) ∧
    (split = false → ∀ S ⊆ H, G.IsIndepSet S → S.card = 8 → M ⊆ S → EighteenLowSupport G H S)

private theorem cycle10_step : ∀ i j : Fin 10, cycle10Adj i j →
    ThreeMarkCycles.step false i = j ∨ ThreeMarkCycles.step false j = i := by decide +kernel

theorem three_marks_all_nine_seven_cycles_and_reservoir {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    RegularThreeMarkCycles G H := by
  obtain ⟨split,f,hImg,hAdj⟩ := three_marks_all_nine_seven_exact_cycles ctx hH hAlpha h hm hRows
  refine ⟨split,f,hImg,hAdj,?_⟩
  rintro rfl S hS hInd hSc hMarks
  let M := H.filter fun z => spokes G H z = 8
  have hM : M ⊆ H := filter_subset _ _
  have hIm : univ.image f = H \ M := by simpa only [map_eq_image] using hImg
  have hPart : H = M ∪ univ.image f := by
    rw [hIm]
    ext z
    by_cases hz : z ∈ M
    · simp [hz,hM hz]
    · simp [hz]
  have hDis : Disjoint M (univ.image f) := by
    rw [hIm]
    exact Finset.disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)
  exact three_marks_actual_cycle_ten_eighteen_low_full_constraints ctx hH hAlpha hP h hm hRows
    f f.injective (fun i j hij => (hAdj i j).2.mpr (cycle10_step i j hij))
    hPart hDis S hS hInd hSc hMarks

#print axioms three_marks_all_nine_seven_cycles_and_reservoir
end Erdos151.Order67.AfterIsolation
