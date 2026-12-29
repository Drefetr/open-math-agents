import Audit69
import Return

namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap

variable {V W : Type}

def prodEnum (d : Enumeration V) (e : Enumeration W) : Enumeration (V × W) where
  labels := d.labels.flatMap fun x => e.labels.map (Prod.mk x)
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact List.Pairwise.map _ (fun _ _ ne h => ne (congrArg Prod.snd h)) e.nodup
    · refine List.Pairwise.imp ?_ d.nodup
      intro a b ne x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun h => ne (congrArg Prod.fst h)
  covers := by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.covers _, List.mem_map_of_mem (e.covers y)⟩

def K4Free (G : Graph V) : Prop :=
  ∀ a b c d, G.adj a b → G.adj a c → G.adj a d → Triangle G b c d → False

def Cap (G : Graph V) (e : Enumeration V) (q : Nat) : Prop :=
  ∀ A, Safe G A → e.card A ≤ q

def Mark (G : Graph V) (p : V × V) : Prop := MarkedIn G allV p.1 p.2

/-- Each marked edge is counted in both directions. -/
noncomputable def marks (G : Graph V) (e : Enumeration V) : Nat :=
  (prodEnum e e).card (Mark G)

theorem card_le_of_inj (d : Enumeration V) (e : Enumeration W)
    {P : V → Prop} {Q : W → Prop} {f : V → W}
    (inj : Function.Injective f) (sub : ∀ x, P x → Q (f x)) :
    d.card P ≤ e.card Q := by
  rw [← card_image e d inj P]
  apply e.mono
  rintro _ ⟨x, hx, rfl⟩
  exact sub x hx

def induce (G : Graph V) (f : W → V) : Graph W where
  adj a b := G.adj (f a) (f b)
  symm := G.symm
  loopless a := G.loopless (f a)

variable {G : Graph V} {e : Enumeration V} {C n : Nat}

/-- Every intrinsic witness in the pullback maps to an ambient witness. -/
theorem induced_bounds (k : K4Free G) (c : Cap G e C) (d : Enumeration W)
    {f : W → V} (inj : Function.Injective f) :
    K4Free (induce G f) ∧ Cap (induce G f) d C ∧ marks (induce G f) d ≤ marks G e := by
  have paid {x y : W} (h : MarkedIn (induce G f) allV x y) :
      MarkedIn G allV (f x) (f y) := by
    obtain ⟨xy, z, _, xz, yz⟩ := h
    exact ⟨xy, f z, trivial, xz, yz⟩
  refine ⟨fun a b u v => k (f a) (f b) (f u) (f v), ?_, ?_⟩
  · intro A hA
    rw [← card_image e d inj A]
    apply c
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ xy
      exact paid (hA.2.1 x y hx hy xy)
    · rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact hA.2.2 x y z hx hy hz
  · apply card_le_of_inj (prodEnum d d) (prodEnum e e)
      (f := fun p => (f p.1, f p.2))
    · intro p q eq
      exact Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
    · exact fun _ h => paid h

/-- Trim to any specified order while recomputing all markings. -/
theorem trim (k : K4Free G) (c : Cap G e C) (le : n ≤ e.card allV) :
    ∃ (W : Type) (H : Graph W) (d : Enumeration W),
      K4Free H ∧ Cap H d C ∧ d.card allV = n ∧ marks H d ≤ marks G e := by
  obtain ⟨f, inj, _⟩ := index_set le
  obtain ⟨free, cap, bound⟩ := induced_bounds k c (indices n) inj
  exact ⟨Fin n, induce G f, indices n, free, cap, card_indices n, bound⟩

#check card_le_of_inj
#print axioms card_le_of_inj
#check induced_bounds
#print axioms induced_bounds
#check trim
#print axioms trim

end Erdos151.Restore109
