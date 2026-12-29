import Leaves73
import R6Contracts

/-! Common data supplied both by the selector of 73 and by the assembly
interface. Neither conversion changes the core, the graph or the parts. -/
namespace Price58.R6.Switches
open Finset Sum

variable {M : Type} [Fintype M] [DecidableEq M]

structure Input {M : Type} [Fintype M] [DecidableEq M] (Q : Graph (M ⊕ Fin 3)) (T : Type) [Fintype T] [DecidableEq T] where
  H : Graph T
  marker : (M ⊕ Fin 3) ↪ T
  tf : H.TriangleFree
  c : ℕ
  cap : ∀ S P, Leaves.Misses Q S → H.Free P → (∀ x ∈ S, marker x ∉ P) → S.card + P.card ≤ c
  full : Finset T
  full_size : full.card = c
  full_free : H.Free full
  full_mark : ∀ x, marker x ∈ full
  witness : ∀ A, Leaves.IsTri Q A → ∃ B : Finset T,
    H.Free B ∧ B.card + 2 = c ∧ ∀ x, marker x ∈ B ↔ x ∉ A
  O : Finset ℕ
  last : ℕ
  part : ℕ → Finset T
  last_mem : last ∈ O
  greatest : ∀ i ∈ O, i ≤ last
  two : 2 ≤ O.card
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cover : ∀ u, ∃ i ∈ O, u ∈ part i
  final_part : ∀ u, u ∈ part last ↔ ∃ a, marker (inr a) = u
  free : ∀ i, H.Free (part i)

namespace Input
variable {T : Type} [Fintype T] [DecidableEq T] {Q : Graph (M ⊕ Fin 3)}

def ofLeaves (K : LeafKit Q T) : Input Q T :=
  ⟨K.H,K.marker,K.tf,K.c,K.cap,K.full,K.full_size,K.full_free,K.full_mark,
    fun A h => ⟨K.D A,K.D_spec h⟩,
    K.O,K.last,K.part,K.last_mem,K.greatest,K.two,K.apart,K.cover,K.final_part,K.free⟩

def ofContract {h : ℕ} (C : Contracts.CoreKit h) (K : Contracts.LeafKit C T) :
    Input C.Q T where
  H := K.H
  marker := K.marker
  tf := K.tf
  c := K.c
  cap S P miss := K.cap S P (fun x y z xy xz yz => miss _ ⟨x,y,z,xy,xz,yz,rfl⟩)
  full := K.full
  full_size := K.full_size
  full_free := K.full_free
  full_mark := K.full_mark
  witness := by
    rintro _ ⟨x,y,z,xy,xz,yz,rfl⟩
    exact K.witness x y z xy xz yz
  O := K.O
  last := K.last
  part := K.part
  last_mem := K.last_mem
  greatest := K.greatest
  two := K.two
  apart := K.apart
  cover := K.cover
  final_part := K.final_part
  free := K.free

variable (K : Input Q T)

theorem markers (x y : M ⊕ Fin 3) : ¬ K.H.adj (K.marker x) (K.marker y) :=
  K.full_free _ (K.full_mark x) _ (K.full_mark y)

theorem grouped (i : ℕ) (a : Fin 3) (h : K.marker (inr a) ∈ K.part i) : i = K.last := by
  by_contra ne
  exact disjoint_left.mp (K.apart _ _ ne) h ((K.final_part _).mpr ⟨a,rfl⟩)

theorem parts : K.O.biUnion K.part = univ :=
  eq_univ_of_forall fun u => mem_biUnion.mpr (K.cover u)

end Input
end Price58.R6.Switches
