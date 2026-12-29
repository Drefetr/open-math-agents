import SenderCentre
import Signing
import Pentagons

/-! One reference signal for all three actual links. -/
namespace Price58.Walk
open Finset Sum FiveIndex
variable {U : Type} {G : Graph (U ⊕ Fin 3)} {h : ℕ} {link : U → U → Prop}

structure Signals (G : Graph (U ⊕ Fin 3)) (h : ℕ) (link : U → U → Prop) where
  copies : ∀ x y, link x y → Senders G.oldPart x y h
  label : Fin 3 → Fin 9 → U
  inj : ∀ a, Function.Injective (label a)
  exact_rim : ∀ a x y, rim G a x y ↔ ∃ i, SamePair x y (label a (left i)) (label a (right i))
  covered : ∀ a x y, rim G a x y → link x y
  actual : ∀ x y, link x y → ∃ a, rim G a x y
  u : U
  v : U
  reference : ∀ a i, ∀ p : link (label a (left i)) (label a (right i)),
    let S := copies _ _ p
    S.a = u ∧ S.b = v ∧ S.same = present false i

namespace Signals
variable (d : Signals G h link) (s : Signing G) (b : Bool)

include d in
theorem marked {x y : U} (p : link x y) : Marked G (inl x) (inl y) := by
  obtain ⟨a,l,r,e⟩ := d.actual _ _ p
  exact ⟨e,_,l,r⟩

private theorem colour (c ref b : Bool) (i : Fin 10)
    (same : c = ref ↔ present false i = true) :
    c = b ↔ present (decide (ref ≠ b)) i = true := by
  unfold present at *
  split at same <;>
    cases c <;> cases ref <;> cases b <;> simp_all

def five (positive : 0 < h) (a : Fin 3) : DoubleFive (s.side b) (rim G a) where
  label := d.label a
  inj := d.inj a
  exact_rim := d.exact_rim a
  flip := decide (s.c d.u d.v ≠ b)
  status := by
    intro i
    have p := d.covered a _ _ ((d.exact_rim a _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)
    let S := d.copies _ _ p
    let j : Fin h := ⟨0,positive⟩
    have same := S.forces j s.c s.sym fun x y z e f g =>
      s.good x y z (S.sub j e) (S.sub j f) (S.sub j g)
    obtain ⟨hu,hv,hs⟩ := d.reference a i p
    rw [show S.a = _ from hu, show S.b = _ from hv, show S.same = _ from hs] at same
    exact (s.on_mark (d.marked p) b).trans (colour _ _ _ _ same)

include d in
theorem centres {x y : U} (p : link x y) :
    ∃ Z : Finset U, h ≤ Z.card ∧ ∀ z ∈ Z, G.oldPart.adj x z ∧ G.oldPart.adj y z ∧
      ((s.side b).adj x z ↔ ¬ (s.side b).adj x y) ∧
      ((s.side b).adj y z ↔ ¬ (s.side b).adj x y) := by
  obtain ⟨Z,sz,all⟩ := (d.copies _ _ p).centres s.c s.sym s.good
  refine ⟨Z,sz,?_⟩
  intro z hz
  obtain ⟨xz,yz,f,g⟩ := all z hz
  have xy := d.marked p
  have l : Marked G (inl x) (inl z) := ⟨xz,_,G.symm xy.1,yz⟩
  have r : Marked G (inl y) (inl z) := ⟨yz,_,xy.1,xz⟩
  refine ⟨xz,yz,?_⟩
  rw [s.on_mark l,s.on_mark r,s.on_mark xy]
  generalize s.c x z = u, s.c y z = v, s.c x y = w at *
  cases u <;> cases v <;> cases w <;> cases b <;> simp_all

end Signals
end Price58.Walk
