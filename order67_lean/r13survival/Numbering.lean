import order67_lean.r13survival.Projection
import order67_lean.r13survival.Enumerate

/-! A labelled link is just a finite adjacency matrix and a vector of
excesses. The projection on this type has no access to Q. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

structure Link (n : Nat) where
  adj : Fin n → Fin n → Prop
  w : Fin n → Nat

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

structure Numbering (Q : Host) (x : V) {n : Nat} (L : Link n) where
  f : Fin n → V
  inj : ∀ {i j}, f i = f j → i = j
  adj : ∀ i, Q.adj x (f i)
  onto : ∀ y, Q.adj x y → ∃ i, f i = y
  edge : ∀ i j, Q.adj (f i) (f j) ↔ L.adj i j
  label : ∀ i, degree Q (f i) = 8 + L.w i

def Image (a : Numbering Q x L) (P : Set67) (s : Fin n → Prop) : Prop :=
  (∀ z, P z → Q.adj x z) ∧ ∀ i, P (a.f i) ↔ s i

noncomputable def positions (s : Fin n → Prop) :=
  (List.finRange n).filter fun i => decide (s i)

theorem mem_positions (s : Fin n → Prop) (i : Fin n) : i ∈ positions s ↔ s i := by
  simp [positions,List.mem_finRange]

variable {a : Numbering Q x L} {P : Set67} {s : Fin n → Prop}

theorem Image.perm (h : Image a P s) :
    ((positions s).map a.f).Perm (members P) := by
  have nd : (positions s).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (show ((positions s).map a.f).Nodup from nd.map a.f (fun _ _ ne h => ne (a.inj h))) (members_nodup _)).mpr
  intro z
  rw [mem_members,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (h.2 i).mpr ((mem_positions s i).mp hi)
  · intro hz
    obtain ⟨i,rfl⟩ := a.onto z (h.1 z hz)
    exact ⟨i,(mem_positions s i).mpr ((h.2 i).mp hz),rfl⟩

theorem Image.card (h : Image a P s) : count P = count s := by
  have := h.perm.length_eq
  rw [List.length_map] at this
  exact this.symm

theorem Numbering.all (a : Numbering Q x L) : Image a (Q.adj x) (fun _ => True) :=
  ⟨fun _ e => e,fun i => iff_true_intro (a.adj i)⟩

theorem Numbering.size (a : Numbering Q x L) : degree Q x = n :=
  a.all.card.trans (count_all _)

end Erdos151.Order67.R13
