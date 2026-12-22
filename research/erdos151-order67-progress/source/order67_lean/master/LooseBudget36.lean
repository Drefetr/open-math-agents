import order67_lean.master.DoubleIncidence36

/-! At a degree-thirteen zero, sum the link degrees above two,
charging every missing unit of a neighbour's degree as well. A
third common neighbour of a high outsider costs two further units. -/
namespace Erdos151.Order67.Master.Spend36.Loose
open Reduction Exterior41 LowerPrices Busy35
open scoped Classical
variable {G : Host} {v x i : V}

noncomputable def excess (G : Host) (v i : V) : Int :=
  (into G (G.adj v) i : Int) + loss G i - 2

theorem nonneg (f : Facts G) (p : Exterior G) (a : (marked G).adj v i) :
    0 ≤ excess G v i := by
  have := pair_cost f p a
  unfold excess
  omega

theorem fuel_nonnegative (G : Host) (v : V) : 0 ≤ Pay.fuel G v := by
  unfold Pay.fuel
  rw [← Exterior41.total_zero]
  apply Exterior41.total_le
  intro x
  unfold keep
  simp only [Exterior41.total_zero]
  split <;> omega

theorem budget (f : Facts G) (d : degree G v = 13) :
    neighbours (marked G) (excess G v) v + 2 * Pay.fuel G v ≤
      9 + 9*(highBare G v : Int) - 7*internal G v := by
  obtain ⟨_,L,_,_⟩ := completedLinks f.free
  have floor := physical_floor f.free f.cap v
  have basic := (Pay.basic_raw L.cover v).2
  let M := marked G
  have bound : Pay.rawSupply G (fun i => Exterior41.total (L.u i)) v +
      neighbours M (excess G v) v ≤
      15 * (degree M v : Int) + 8 * ((Reduction.bareDegree G v : Int) - highBare G v)
      + 24 * highBare G v := by
    rw [Pay.rawSupply,Pay.rawBare,Int.mul_sub]
    unfold neighbours
    change _ ≤ 15 * (count (M.adj v) : Int) +
      (8 * (count (Reduction.Bare G v) : Int) - 8 * highBare G v) + 24 * highBare G v
    unfold highBare
    simp only [← indicator,← total_mul,← total_sub,← total_add]
    apply Exterior41.total_le
    intro y
    have top := degree_le f.free f.cap y
    have split := degree_split G y
    by_cases edge : M.adj v y
    · have paired := M.symm edge
      have no : ¬ Reduction.Bare G v y := fun h => h.2 edge.2
      have lt := L.degree_lt paired
      have le : into G (G.adj v) y ≤ degree (L.F y) v :=
        count_mono fun z h => L.extendsLink y v z paired.1 h.2 h.1
      change (marked G).adj v y at edge
      change (marked G).adj y v at paired
      simp only [M,Links.u,Links.units,if_pos paired,keep,if_pos edge,if_pos edge.1,
        no,false_and,if_false,excess,loss]
      omega
    have z := L.off edge
    by_cases e : G.adj v y
    · have bare : Reduction.Bare G v y := ⟨e,fun h => edge ⟨e,h⟩⟩
      change ¬ (marked G).adj v y at edge
      by_cases h : 6 ≤ Reduction.bareDegree G y <;>
        simp [M,z,keep,e,edge,bare,h] <;> omega
    have bare : ¬ Reduction.Bare G v y := fun h => e h.1
    change ¬ (marked G).adj v y at edge
    simp [M,z,keep,e,edge,bare]
  have table : ∀ b : Fin 14, contacts 13 b = 186 := by decide +kernel
  have split := degree_split G v
  have eq : contacts (degree G v) (Reduction.bareDegree G v) = 186 := by
    rw [d]; exact table ⟨Reduction.bareDegree G v,by omega⟩
  rw [eq] at floor
  unfold M at bound
  unfold internal
  omega

theorem range (f : Facts G) (p : Exterior G) (d : degree G v = 13)
    (s : highBare G v ≤ 1) : Reduction.bareDegree G v ≤ 3 := by
  have h := budget f d
  have := fuel_nonnegative G v
  have pos : 0 ≤ neighbours (marked G) (excess G v) v := by
    unfold neighbours
    rw [← Exterior41.total_zero]
    apply Exterior41.total_le
    intro y
    unfold keep
    split
    · exact nonneg f p ‹_›
    exact Int.le_refl _
  unfold internal at h
  omega

end Erdos151.Order67.Master.Spend36.Loose
