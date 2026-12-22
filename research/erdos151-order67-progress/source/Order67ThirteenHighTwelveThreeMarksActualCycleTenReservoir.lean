import Order67ThirteenHighTwelveCycleTenActualHighSupportUnique
import Order67ThirteenHighTwelveThreeMarksUniqueHighHalfEighteenLowFullConstraints

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_actual_cycle_ten_eighteen_low_full_constraints
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (f : Fin 10 → Fin 67) (hf : Function.Injective f)
    (hEdges : ∀ i j, cycle10Adj i j → G.Adj (f i) (f j))
    (hPartition : H = (H.filter fun z => spokes G H z = 8) ∪ univ.image f)
    (hDis : Disjoint (H.filter fun z => spokes G H z = 8) (univ.image f))
    (S : Finset (Fin 67)) (hSsub : S ⊆ H) (hSind : G.IsIndepSet S) (hScard : S.card = 8)
    (hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S) :
    ∃ D : Finset (Fin 67), D = (lows H).filter (fun l => bareContacts G S l = 0) ∧
      18 ≤ D.card ∧
      (∀ x ∈ H \ S, bareContacts G D x = 4 ∧
        (∑ y ∈ (H \ S).erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1) ∧
      (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧
      ∀ T ⊆ D, Safe G T → T.card ≤ 5 := by
  apply three_marks_unique_high_half_eighteen_low_full_constraints ctx hH hAlpha hP h hm hRows S hSsub hSind hScard hMarks
  intro x hx T hTsub hTind hTc hTM hxT
  have hxF : x ∈ univ.image f := by
    have hxH := (mem_sdiff.mp hx).1
    rw [hPartition] at hxH
    rcases mem_union.mp hxH with hxM | hxF
    · exact ((mem_sdiff.mp hx).2 (hMarks hxM)).elim
    · exact hxF
  apply cycle_ten_actual_high_support_missing_vertex_unique G f hf hEdges
    (H.filter fun z => spokes G H z = 8) T S hm hDis hTM hMarks
    ?_ ?_ hTc hScard hTind hSind x hxF hxT (mem_sdiff.mp hx).2
  · rw [← hPartition]; exact hTsub
  · rw [← hPartition]; exact hSsub

#print axioms three_marks_actual_cycle_ten_eighteen_low_full_constraints
end Erdos151.Order67.AfterIsolation
