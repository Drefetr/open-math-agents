import Order67ThirteenHighTwelveEightTenSixPathFrame

/-! Each isolate terminal selects both endpoints of the three-vertex path. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

namespace SixHubPathFrame

abbrev vertices {m : ℕ} (f : SixHubPathFrame G H m) : Finset (Fin 67) := univ.map f.path
noncomputable abbrev isolateSet {m : ℕ} (f : SixHubPathFrame G H m) : Finset (Fin 67) := eightTenHighs G H \ f.vertices

theorem path_mem {m : ℕ} (f : SixHubPathFrame G H m) (i : Fin m) : f.path i ∈ f.vertices :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem path_family {m : ℕ} (f : SixHubPathFrame G H m) (i : Fin m) : f.path i ∈ eightTenHighs G H :=
  f.inside (f.path_mem i)

theorem path_not_isolate {m : ℕ} (f : SixHubPathFrame G H m) (i : Fin m) : f.path i ∉ f.isolateSet :=
  fun h => (mem_sdiff.mp h).2 (f.path_mem i)

theorem three_isolates (f : SixHubPathFrame G H 3) (hP6 : (eightTenHighs G H).card = 6) :
    f.isolateSet.card = 3 := by
  rw [show f.isolateSet = _ \ f.vertices from rfl,card_sdiff_of_subset f.inside,hP6]
  simp

structure P3Probe (f : SixHubPathFrame G H 3) (u : Fin 67) extends SixIsolateProbe G H u where
  left_selected : f.path 0 ∈ anchors
  right_selected : f.path 2 ∈ anchors
  other_selected : ∀ v ∈ f.isolateSet, v ≠ u → v ∈ anchors

open Classical in
theorem p3_probe_exists (f : SixHubPathFrame G H 3)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) {u : Fin 67} (hu : u ∈ f.isolateSet) :
    Nonempty (P3Probe f u) := by
  let P := eightTenHighs G H
  obtain ⟨K⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha (mem_sdiff.mp hu).1 (f.isolates u hu)
  let O := P \ K.anchors
  have huO : u ∈ O := mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,K.omits⟩
  have h2 : O.card = 2 := K.complement_card hP6
  have hEq {x y : Fin 67} (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y) :
      O = {x,y} := by
    refine (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) ?_).symm
    rw [h2,card_insert_of_notMem (fun h => hxy (mem_singleton.mp h)),card_singleton]
  have hNe (i : Fin 3) : f.path i ≠ u := fun h => f.path_not_isolate i (h.symm ▸ hu)
  have hMiddle : f.path 1 ∉ K.anchors := by
    intro hM
    have h01 := (f.adjacent 0 1 (by decide)).mpr (by decide)
    have h12 := (f.adjacent 1 2 (by decide)).mpr (by decide)
    have hx : f.path 0 ∈ O := mem_sdiff.mpr ⟨f.path_family 0,fun h => K.indep h hM h01.1.ne h01.1⟩
    have hy : f.path 2 ∈ O := mem_sdiff.mpr ⟨f.path_family 2,fun h => K.indep hM h h12.1.ne h12.1⟩
    have hEq' := hEq hx hy (fun h => (by decide : (0 : Fin 3) ≠ 2) (f.path.injective h))
    have hu' := hEq' ▸ huO
    rw [mem_insert,mem_singleton] at hu'
    exact hu'.elim (fun h => hNe 0 h.symm) (fun h => hNe 2 h.symm)
  have hO : O = {u,f.path 1} := hEq huO (mem_sdiff.mpr ⟨f.path_family 1,hMiddle⟩) (hNe 1).symm
  have hSel {x : Fin 67} (hx : x ∈ P) (hxu : x ≠ u) (hxm : x ≠ f.path 1) : x ∈ K.anchors := by
    by_contra h
    have h' : x ∈ ({u,f.path 1} : Finset (Fin 67)) := hO ▸ (show x ∈ O from mem_sdiff.mpr ⟨hx,h⟩)
    rw [mem_insert,mem_singleton] at h'
    exact h'.elim hxu hxm
  have h0 := hSel (f.path_family 0) (hNe 0) (fun h => (by decide : (0 : Fin 3) ≠ 1) (f.path.injective h))
  have h2' := hSel (f.path_family 2) (hNe 2) (fun h => (by decide : (2 : Fin 3) ≠ 1) (f.path.injective h))
  exact ⟨⟨K,h0,h2',fun v hv hvu => hSel (mem_sdiff.mp hv).1 hvu (fun h => f.path_not_isolate 1 (h ▸ hv))⟩⟩

#print axioms p3_probe_exists
end SixHubPathFrame
end Erdos151.Order67.RankTwelveCrossing
