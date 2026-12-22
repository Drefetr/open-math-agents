import Order67ResidualRootOrbit
import Order67ResidualDensityTwelveFourRootLabeling

/-! Normalize a physical root's crossing widths using checked link automorphisms. -/
namespace Erdos151.Order67

open Finset SimpleGraph ResidualRootOrbit

private def relabeledWidths {d : Nat} (w : Fin d → Nat) (images : Array Nat) : List Nat :=
  (List.finRange d).map (fun i => w (permutationOfArray images i))

/-- Every candidate width vector can be taken to a listed representative. -/
def fourFiveWidthOrbitCheck (d : Nat) (neighbors : Array Nat) (permutations : List (Array Nat))
    (candidates : List (Fin d → Nat)) (representatives : List (List Nat)) : Bool :=
  permutations.all (fun images => permCheck neighbors (permutationOfArray (d := d) images)) &&
    candidates.all (fun w => permutations.any (fun images => representatives.contains (relabeledWidths w images)))

open Classical in
theorem four_five_root_width_orbit_of_check {n d s : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (v : Fin n) (neighbors : Array Nat) (eN : Fin d ↪ Fin n) (eS : Fin s ↪ Fin n)
    (hN : univ.map eN = G.neighborFinset v)
    (hAdj : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    {permutations : List (Array Nat)} {candidates : List (Fin d → Nat)} {representatives : List (List Nat)}
    (hWidths : (fun i : Fin d => (residualRootLabeledSelection G eS eN i.val).card) ∈ candidates)
    (hCheck : fourFiveWidthOrbitCheck d neighbors permutations candidates representatives = true) :
    ∃ widths ∈ representatives, ∃ f : Fin d ↪ Fin n,
      univ.map f = G.neighborFinset v ∧
      (∀ i j, G.Adj (f i) (f j) ↔ (atlasGraphOfRows neighbors).Adj i j) ∧
      (∀ i : Fin d, (residualRootLabeledSelection G eS f i.val).card = widths[i.val]?.getD 0) := by
  let w (i : Fin d) := (residualRootLabeledSelection G eS eN i.val).card
  simp only [fourFiveWidthOrbitCheck, Bool.and_eq_true] at hCheck
  obtain ⟨hPerms, hCoverage⟩ := hCheck
  obtain ⟨images, himages, hRepresentative⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCoverage w hWidths)
  have hPerm := List.all_eq_true.mp hPerms images himages
  simp only [permCheck, Bool.and_eq_true, decide_eq_true_eq] at hPerm
  let p := permutationOfArray (d := d) images
  have hInj : Function.Injective p := fun {_ _} he => hPerm.1.1 _ _ he
  let perm : Fin d ≃ Fin d := Equiv.ofBijective p ⟨hInj, Finite.surjective_of_injective hInj⟩
  let f := perm.toEmbedding.trans eN
  refine ⟨relabeledWidths w images, List.contains_iff_mem.mp hRepresentative, f, ?_, ?_, ?_⟩
  · rw [show f = perm.toEmbedding.trans eN from rfl, ← Finset.map_map,
      map_univ_of_surjective perm.surjective, hN]
  · intro i j
    change G.Adj (eN (p i)) (eN (p j)) ↔ (atlasGraphOfRows neighbors).Adj i j
    rw [hAdj, ← residualRootAdj_iff, hPerm.1.2 i j, residualRootAdj_iff]
  · intro i
    have hi := i.isLt
    rw [List.getElem?_eq_getElem (by simp [relabeledWidths])]
    simp [relabeledWidths, w, f, perm, p, residualRootLabeledSelection, hi] <;> rfl

end Erdos151.Order67
