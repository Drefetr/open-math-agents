import ComponentExit

/-! Degree-eight neighbours in the initial active set are all live
    whenever the centre is live. Group whole components by the step
    at which they leave the live set. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Survivors of arbitrary initial degree that are off the last live set. -/
structure Survivors (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (U : Finset (Fin n)) : Prop where
  sub : U ⊆ T.erase z ∩ activeSet G
  off : Disjoint U (liveSet G T)

structure Eligible (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (U : Finset (Fin n)) : Prop where
  sub : U ⊆ T.erase z ∩ activeSet G
  eight : ∀ y ∈ U, into (markedGraph G) (activeSet G) y = 8
  off : Disjoint U (liveSet G T)

theorem Eligible.survivors (u : Eligible G T z U) : Survivors G T z U := ⟨u.sub,u.off⟩

def layer (G : SimpleGraph (Fin n)) (U P : Finset (Fin n)) (x : Fin n) :=
  (U ∩ liveSet G P) \ (U ∩ liveSet G (P.erase x))

theorem touch (h : y ∈ A) (e : Q.Adj x y) : 1 ≤ into Q A x := by
  rw [into_card]
  have := card_pos.mpr (show (A.filter (Q.Adj x)).Nonempty from ⟨y,mem_filter.mpr ⟨h,e⟩⟩)
  omega

theorem propagate (h4 : G.CliqueFree 4) (eight : into (markedGraph G) (activeSet G) y = 8)
    (live : y ∈ liveSet G P) (on : x ∈ activeSet G) (e : (markedGraph G).Adj y x) :
    x ∈ liveSet G P := by
  by_contra off
  have high := touch (mem_sdiff.mpr ⟨on,off⟩) e
  have split : into (markedGraph G) (activeSet G \ liveSet G P) y +
      into (markedGraph G) (liveSet G P) y = into (markedGraph G) (activeSet G) y :=
    sum_sdiff (live_in_active.trans inter_subset_right)
  have := live_weight_nonneg h4 live
  omega

theorem layer_closed (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    {i j} (hi : i ∈ layer G U P x) (hj : j ∈ U) (e : (markedGraph G).Adj i j) :
    j ∈ layer G U P x := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hi
  obtain ⟨ui,li⟩ := mem_inter.mp mem
  have active (v) (hv : v ∈ U) := (mem_inter.mp (u.sub hv)).2
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hj,propagate h4 (u.eight i ui) li (active j hj) e⟩,?_⟩
  intro live
  exact out (mem_inter.mpr ⟨ui,propagate h4 (u.eight j hj) (mem_inter.mp live).2 (active i ui) e.symm⟩)

theorem paid_layer (h4 : G.CliqueFree 4) (u : Eligible G T z U) (sel : Live G P x) :
    into (markedGraph G) (layer G U P x) x = into (markedGraph G) (U ∩ liveSet G P) x := by
  rw [into_card,into_card]
  congr 2
  ext y
  simp only [mem_filter,layer,mem_sdiff]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro later
  have on := (mem_inter.mp (live_in_active (mem_filter.mpr ⟨sel.mem,sel⟩))).2
  have live := propagate h4 (u.eight y (mem_inter.mp h.1).1) (mem_inter.mp later).2 on h.2.symm
  exact (mem_erase.mp (mem_filter.mp live).1).1 rfl

theorem layer_sum_general (s : Series C q β G T z D P k p) (u : Survivors G T z U)
    (f : Fin n → ℤ) :
    (∑ x ∈ P \ T.erase z, ∑ y ∈ layer G U (D x) x, f y) = ∑ y ∈ U ∩ liveSet G P, f y := by
  have split (R : Finset (Fin n)) (x : Fin n) :
      (∑ y ∈ layer G U R x, f y) + (∑ y ∈ U ∩ liveSet G (R.erase x), f y) =
        ∑ y ∈ U ∩ liveSet G R, f y :=
    sum_sdiff (inter_subset_inter Subset.rfl (liveSet_subset (erase_subset ..)))
  induction s with
  | stop hz _ _ eq =>
    rw [show T \ T.erase z = {z} by ext y; by_cases h : y = z <;> simp [h,hz.mem],
      sum_singleton,eq]
    have empty := disjoint_iff_inter_eq_empty.mp
      (u.off.mono_right (liveSet_subset (erase_subset z T)))
    simpa only [empty,sum_empty,add_zero] using split T z
  | @step R l x b hx _ eq next ih =>
    have chosen : x ∈ R \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ chosen,show (R \ T.erase z).erase x = R.erase x \ T.erase z by
      ext; simp; tauto,ih,eq]
    exact split R x

theorem layer_sum (s : Series C q β G T z D P k p) (u : Eligible G T z U)
    (f : Fin n → ℤ) :
    (∑ x ∈ P \ T.erase z, ∑ y ∈ layer G U (D x) x, f y) = ∑ y ∈ U ∩ liveSet G P, f y :=
  layer_sum_general s u.survivors f

#print axioms layer_sum_general
#print axioms propagate
#print axioms layer_closed
#print axioms paid_layer
#print axioms layer_sum
end
end Erdos151.Adaptive.Component
