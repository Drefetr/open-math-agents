import order67_lean.master.FullWitness37

/-! The common neighbours of an edge form one independent side
in the link. The other side contains the opposite endpoint as an
isolated vertex and must still contain two distinct edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41
open scoped Classical
open private WitnessCore.path_of_no_split WitnessCore.three from order67_lean.witness.SmallLink
variable {Q G : Host}

theorem link_gap (k : K4Free Q) (m : Minimal Q) {i v : V} (a : Q.adj v i) :
    into Q (Q.adj v) i + 4 ≤ degree Q i := by
  let R : Set67 := fun j => Q.adj i j ∧ ¬ Q.adj v j ∧ j ≠ v
  have lower : 3 ≤ count R := by
    by_contra n
    have bad := WitnessCore.no_split m (show support Q i from ⟨v,Q.symm a⟩)
    have loc : ∀ ⦃x y⦄, Q.adj i x → Q.adj i y → Q.adj x y →
        decide (Q.adj v x) = decide (Q.adj v y) → R x ∧ R y := by
      intro x y ix iy xy eq
      have same : Q.adj v x ↔ Q.adj v y := by simpa using eq
      have no : ¬ Q.adj v x := fun h => k v i x y a h (same.mp h) ⟨ix,xy,Q.symm iy⟩
      have no' := mt same.mpr no
      exact ⟨⟨ix,no,fun e => no' (e ▸ xy)⟩,⟨iy,no',fun e => no (e ▸ Q.symm xy)⟩⟩
    obtain ⟨x,y,z,hx,hy,hz,yx,yz,xz⟩ := WitnessCore.path_of_no_split bad
      (R := R) (by omega) (fun j => decide (Q.adj v j)) loc
    have xy : x ≠ y := fun h => Q.loopless y (h ▸ yx)
    have yzne : y ≠ z := fun h => Q.loopless z (h ▸ yz)
    have := (WitnessCore.three hx hy hz xy xz yzne).1
    omega
  have room : into Q (Q.adj v) i + count R ≤ count (fun j => Q.adj i j ∧ j ≠ v) :=
    count_disjoint_le (fun _ h => ⟨h.2,fun e => Q.loopless v (e ▸ h.1)⟩)
      (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h t => t.2.1 h.1)
  have more : count (fun j => Q.adj i j ∧ j ≠ v) < degree Q i :=
    count_lt (fun _ h => h.1) (v := v) (Q.symm a) (fun h => h.2 rfl)
  omega

theorem link_high (f : Facts G) (w : Witness G (marked G)) {v i : V}
    (a : (marked G).adj v i) :
    into G (G.adj v) i + Reduction.bareDegree G i ≤ 9 := by
  have b : into G (G.adj v) i ≤ into (marked G) ((marked G).adj v) i :=
    count_mono fun _ h => ⟨⟨h.1,i,G.symm a.1,h.2⟩,⟨h.2,v,a.1,h.1⟩⟩
  have gap := link_gap (f.free.mono (marked_sub G)) w.2 a
  have := degree_split G i
  have := degree_le f.free f.cap i
  omega

end Erdos151.Order67.Master
