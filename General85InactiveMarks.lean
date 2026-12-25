import GeneralLower

/-! Inactive marked incidences when the active boundary has no marks. -/
namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

theorem no_crossing_mark {n : Nat} {G : SimpleGraph (Fin n)}
    (zero : graphCrossingMarks G (active G) = 0)
    {x y : Fin n} (hx : active G x) (hy : ¬ active G y) :
    ¬ (markedGraph G).Adj x y := by
  intro edge
  have one : 1 ≤ graphCrossingMarkedAt G (active G) x := by
    unfold graphCrossingMarkedAt
    rw [← gcount_singleton y]
    apply gcount_mono
    intro u hu
    subst u
    exact ⟨edge,hy⟩
  have le := Finset.single_le_sum
    (f := fun v => if active G v then (graphCrossingMarkedAt G (active G) v : Int) else 0)
    (fun v _ => by split <;> omega) (Finset.mem_univ x)
  unfold graphCrossingMarks at zero
  rw [if_pos hx, zero] at le
  omega

noncomputable def inactiveDeficit {n : Nat} (G : SimpleGraph (Fin n)) : Int :=
  ∑ v ∈ inactiveVertices G, max 0 (((safeSetCap n : Int)-4)-graphDegree G v)

noncomputable def inactiveMarkedEdges {n : Nat} (G : SimpleGraph (Fin n)) : Int :=
  GeneralAllowance.graphEdgeCount (restrict (markedGraph G) (inactiveVertices G))

theorem inactive_marked_mass {n : Nat} {G : SimpleGraph (Fin n)}
    (zero : graphCrossingMarks G (active G) = 0) :
    (∑ v ∈ inactiveVertices G, (graphMarkedDegree G v : Int)) =
      2*inactiveMarkedEdges G := by
  let I := inactiveVertices G
  have eq (v : Fin n) (hv : v ∈ I) :
      into (markedGraph G) I v = (graphMarkedDegree G v : Int) := by
    rw [into_card]
    change ((I.filter ((markedGraph G).Adj v)).card : Int) = _
    unfold graphMarkedDegree gcount graphSupport
    apply congrArg (fun W : Finset (Fin n) => (W.card : Int))
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro vu
      refine ⟨?_,vu⟩
      have mem (u : Fin n) : u ∈ I ↔ ¬ active G u := by
        simp [I,inactiveVertices,graphSupport]
      exact (mem u).mpr (fun au => no_crossing_mark zero au ((mem v).mp hv)
        ((markedGraph G).adj_symm vu))
  have h : mass (markedGraph G) I =
      ∑ v ∈ I, (graphMarkedDegree G v : Int) := by
    unfold mass
    exact Finset.sum_congr rfl eq
  rw [← mass_restrict, mass_univ, twice_eq_edges] at h
  exact h.symm

theorem inactive_exact_budget {n : Nat} {G : SimpleGraph (Fin n)}
    (zero : graphCrossingMarks G (active G) = 0) (P : Finset (Fin n)) :
    graphWidthSlack G (active G) = 2*(inactiveDeficit G+inactiveMarkedEdges G) ∧
    (∑ v ∈ inactiveVertices G, into (bare G) P v) =
      ((inactiveVertices G).card : Int)*((safeSetCap n : Int)-4) +
      (∑ v : Fin n, graphPureExcess G (active G) v) -
        inactiveDeficit G-2*inactiveMarkedEdges G-inactiveBareLoss G P := by
  have marked := inactive_marked_mass zero
  constructor
  · have slack : graphWidthSlack G (active G) =
        ∑ v ∈ inactiveVertices G, ((graphMarkedDegree G v : Int) +
          2*max 0 (((safeSetCap n : Int)-4)-graphDegree G v)) := by
      unfold graphWidthSlack inactiveVertices graphSupport
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : active G v <;> simp [h]
    rw [slack, Finset.sum_add_distrib, ← Finset.mul_sum, marked, inactiveDeficit]
    omega
  · have point (v : Fin n) (hv : v ∈ inactiveVertices G) :
        (graphBareDegree G v : Int)+(graphMarkedDegree G v : Int) +
          max 0 (((safeSetCap n : Int)-4)-graphDegree G v) =
        ((safeSetCap n : Int)-4)+graphPureExcess G (active G) v := by
      have h := degree_partition G v
      change graphDegree G v = graphBareDegree G v + graphMarkedDegree G v at h
      have hn : ¬ active G v := by simpa [inactiveVertices, graphSupport] using hv
      simp [graphPureExcess, hn]
      omega
    have sum := Finset.sum_congr rfl point
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
    have pure : ∑ v ∈ inactiveVertices G, graphPureExcess G (active G) v =
        ∑ v, graphPureExcess G (active G) v := by
      rw [inactiveVertices, graphSupport, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : active G v <;> simp [graphPureExcess,h]
    rw [marked,pure] at sum
    unfold inactiveDeficit inactiveBareLoss
    omega

theorem inactive_marked_gap {n : Nat} {G : SimpleGraph (Fin n)}
    (zero : graphCrossingMarks G (active G) = 0) :
    inactiveMarkedEdges G = 0 ∨ 3 ≤ inactiveMarkedEdges G := by
  classical
  let I := inactiveVertices G
  have mem (x : Fin n) : x ∈ I ↔ ¬ active G x := by simp [I,inactiveVertices,graphSupport]
  have two {x y z : Fin n} (xy : (markedGraph G).Adj x y)
      (xz : (markedGraph G).Adj x z) (yz : y ≠ z) :
      2 ≤ (graphMarkedDegree G x : Int) := by
    unfold graphMarkedDegree gcount graphSupport
    have subset : ({y,z} : Finset (Fin n)) ⊆
        Finset.univ.filter (graphMarkedAdj G x) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy⟩
      · obtain rfl := Finset.mem_singleton.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xz⟩
    have card := Finset.card_le_card subset
    simp [yz] at card
    exact_mod_cast card
  by_cases h : ∃ x ∈ I, ∃ y ∈ I, (markedGraph G).Adj x y
  · obtain ⟨x,hx,y,hy,xy⟩ := h
    obtain ⟨a,z,b,c⟩ := xy
    have xy' : (markedGraph G).Adj x y := ⟨a,z,b,c⟩
    have xz : (markedGraph G).Adj x z := ⟨b.symm,y,a.symm,c.symm⟩
    have yz : (markedGraph G).Adj y z := ⟨c.symm,x,a,b.symm⟩
    have hz : z ∈ I := (mem z).mpr (fun act => no_crossing_mark zero act ((mem x).mp hx) xz.symm)
    have nxy := a.ne
    have nxz := b.symm.ne
    have nyz := c.symm.ne
    have dx := two xy' xz nyz
    have dy := two xy'.symm yz nxz
    have dz := two xz.symm yz.symm nxy
    have sub : ({x,y,z} : Finset (Fin n)) ⊆ I := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have sum := Finset.sum_le_sum_of_subset_of_nonneg sub
      (f := fun v => (graphMarkedDegree G v : Int)) (fun _ _ _ => by omega)
    rw [Finset.sum_insert (by simp [nxy,nxz]), Finset.sum_insert (by simp [nyz]),
      Finset.sum_singleton] at sum
    have mass := inactive_marked_mass zero
    change (∑ v ∈ I, (graphMarkedDegree G v : Int)) = 2*inactiveMarkedEdges G at mass
    exact Or.inr (by omega)
  · left
    have empty : restrict (markedGraph G) I = ⊥ := by
      apply SimpleGraph.ext
      funext x y
      apply propext
      exact ⟨fun e => (h ⟨x,e.2.1,y,e.2.2,e.1⟩).elim, False.elim⟩
    simp [inactiveMarkedEdges, ← show I = inactiveVertices G from rfl, empty,
      GeneralAllowance.graphEdgeCount]

theorem inactiveBareLoss_nonneg {n : Nat} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :
    0 ≤ inactiveBareLoss G P := by
  unfold inactiveBareLoss
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro v _
  have mono := into_mono (bare G) (Finset.subset_univ P) v
  rw [into_card (bare G) Finset.univ] at mono
  exact mono

theorem Walk.payment_even {n : Nat} {G : SimpleGraph (Fin n)}
    {j P p a} (w : Walk G j P p a) : p % 2 = 0 := by
  induction w with
  | root => decide
  | step w hx ih => unfold payAt; omega

end Erdos151.GeneralLower.PaidDeletion
