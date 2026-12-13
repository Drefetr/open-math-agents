import Order67ThirteenHighTwelveLocalEndpoint

/-! Propagation along three actual bare edges grades an entire four-cycle. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem grade_nine_propagates_four_high_path
    {G : SimpleGraph (Fin 67)} {C : Finset (Fin 67)} {a b c d : Fin 67}
    (hC : C = {a,b,c,d})
    (hab : Bare G a b) (hbc : Bare G b c) (hcd : Bare G c d)
    (hStep : ∀ u ∈ C, bareDegree G u = 9 →
      ∀ v ∈ C, Bare G u v → bareDegree G v = 9)
    (ha : bareDegree G a = 9) : ∀ v ∈ C, bareDegree G v = 9 := by
  have haC : a ∈ C := by rw [hC]; simp
  have hbC : b ∈ C := by rw [hC]; simp
  have hcC : c ∈ C := by rw [hC]; simp
  have hdC : d ∈ C := by rw [hC]; simp
  have hb : bareDegree G b = 9 := hStep a haC ha b hbC hab
  have hc : bareDegree G c = 9 := hStep b hbC hb c hcC hbc
  have hd : bareDegree G d = 9 := hStep c hcC hc d hdC hcd
  intro v hv
  rw [hC] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

theorem grade_nine_propagates_four_high_cycle_from_one
    {G : SimpleGraph (Fin 67)} {C : Finset (Fin 67)} {a b c d : Fin 67}
    (hC : C = {a,b,c,d})
    (hab : Bare G a b) (hbc : Bare G b c) (hcd : Bare G c d) (hda : Bare G d a)
    (hStep : ∀ u ∈ C, bareDegree G u = 9 →
      ∀ v ∈ C, Bare G u v → bareDegree G v = 9)
    (hOne : ∃ u ∈ C, bareDegree G u = 9) : ∀ v ∈ C, bareDegree G v = 9 := by
  have haC : a ∈ C := by rw [hC]; simp
  have hbC : b ∈ C := by rw [hC]; simp
  have hcC : c ∈ C := by rw [hC]; simp
  have hdC : d ∈ C := by rw [hC]; simp
  obtain ⟨u,huC,hu9⟩ := hOne
  rw [hC] at huC
  simp only [mem_insert,mem_singleton] at huC
  have ha9 : bareDegree G a = 9 := by
    rcases huC with h | h | h | h
    · simpa [h] using hu9
    · have hb : bareDegree G b = 9 := by simpa [h] using hu9
      exact hStep b hbC hb a haC (RankTwelveCrossing.flipBare hab)
    · have hc : bareDegree G c = 9 := by simpa [h] using hu9
      have hb : bareDegree G b = 9 := hStep c hcC hc b hbC (RankTwelveCrossing.flipBare hbc)
      exact hStep b hbC hb a haC (RankTwelveCrossing.flipBare hab)
    · have hd : bareDegree G d = 9 := by simpa [h] using hu9
      exact hStep d hdC hd a haC hda
  exact grade_nine_propagates_four_high_path hC hab hbc hcd hStep ha9

#print axioms grade_nine_propagates_four_high_path
#print axioms grade_nine_propagates_four_high_cycle_from_one
end Erdos151.Order67.AfterIsolation
