import order67_lean.master.WideCharge37

/-! The common neighbours of an edge form one independent side
in the link. The other side contains the opposite endpoint as an
isolated vertex and must still contain two distinct edges. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41
open scoped Classical
open private WitnessCore.path_of_no_split WitnessCore.three from order67_lean.witness.SmallLink
variable {Q G : Host}

theorem link_active (f : Facts G) {i v : V} (u : active G i) (a : (marked G).adj v i) :
    into G (G.adj v) i + Reduction.bareDegree G i ≤ 9 := by
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp u
  let R : Set67 := fun j => Q.adj i j ∧ ¬ G.adj v j ∧ j ≠ v
  have lower : 3 ≤ count R := by
    by_contra n
    have bad := WitnessCore.no_split w.2 s
    have loc : ∀ ⦃x y⦄, Q.adj i x → Q.adj i y → Q.adj x y →
        decide (G.adj v x) = decide (G.adj v y) → R x ∧ R y := by
      intro x y ix iy xy eq
      have same : G.adj v x ↔ G.adj v y := by simpa using eq
      have no : ¬ G.adj v x := fun h => f.free v i x y a.1 h (same.mp h) ⟨(w.1 ix).1,(w.1 xy).1,(w.1 (Q.symm iy)).1⟩
      have no' := mt same.mpr no
      exact ⟨⟨ix,no,fun e => no' (e ▸ (w.1 xy).1)⟩,⟨iy,no',fun e => no (e ▸ (w.1 (Q.symm xy)).1)⟩⟩
    obtain ⟨x,y,z,hx,hy,hz,yx,yz,xz⟩ := WitnessCore.path_of_no_split bad
      (R := R) (by omega) (fun j => decide (G.adj v j)) loc
    have xy : x ≠ y := fun h => Q.loopless y (h ▸ yx)
    have yzne : y ≠ z := fun h => Q.loopless z (h ▸ yz)
    have := (WitnessCore.three hx hy hz xy xz yzne).1
    omega
  have room : into G (G.adj v) i + count R ≤ count (fun j => (marked G).adj i j ∧ j ≠ v) :=
    count_disjoint_le (fun _ h => ⟨⟨h.2,v,a.1,h.1⟩,fun e => G.loopless v (e ▸ h.1)⟩)
      (fun _ h => ⟨w.1 h.1,h.2.2⟩) (fun _ h t => t.2.1 h.1)
  have more : count (fun j => (marked G).adj i j ∧ j ≠ v) < degree (marked G) i :=
    count_lt (fun _ h => h.1) (v := v) ((marked G).symm a) (fun h => h.2 rfl)
  have := degree_split G i
  have := degree_le f.free f.cap i
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Wide
