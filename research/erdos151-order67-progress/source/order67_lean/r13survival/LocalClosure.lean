import order67_lean.r13survival.Numbering

/-! The omitted masks depend only on the adjacency matrix and excess labels.
Transport the least closed superset in both directions along a numbering. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

def Link.Closed (L : Link n) (t : Fin n → Prop) : Prop :=
  ∀ i, L.w i ≤ count (fun j => t j ∧ L.adj i j) → t i

def Link.gone (L : Link n) (s : Fin n → Prop) : Fin n → Prop :=
  fun i => ∀ t, L.Closed t → (∀ j, s j → t j) → t i

def Link.omitted (L : Link n) (i : Fin n) := L.gone (fun j => j = i)

def Link.extra (L : Link n) (i j : Fin n) := L.gone (fun k => L.omitted i k ∨ k = j)

variable {a : Numbering Q x L} {P : Set67} {s : Fin n → Prop}

theorem Image.degree_into_mask (h : Image a P s) (i : Fin n) :
    into Q P (a.f i) = count (fun j => s j ∧ L.adj i j) := by
  have pair : Image a (fun y => P y ∧ Q.adj (a.f i) y) (fun j => s j ∧ L.adj i j) :=
    ⟨fun y hy => h.1 y hy.1,fun j => and_congr (h.2 j) (a.edge i j)⟩
  exact pair.card

theorem Image.closed_iff (h : Image a P s) : Closed Q x P ↔ L.Closed s := by
  have threshold (i : Fin n) :
      degree Q (a.f i) - 8 ≤ into Q P (a.f i) ↔
        L.w i ≤ count (fun j => s j ∧ L.adj i j) := by
    rw [h.degree_into_mask i,a.label i,Nat.add_sub_cancel_left]
  constructor
  · exact fun cl i hit => (h.2 i).mp (cl _ (a.adj i) ((threshold i).mpr hit))
  · intro cl y xy hit
    obtain ⟨i,rfl⟩ := a.onto y xy
    exact (h.2 i).mpr (cl i ((threshold i).mp hit))

theorem Image.gone_eq (h : Image a P s) : Image a (gone Q x P) (L.gone s) := by
  have sub := gone_sub h.1
  refine ⟨sub,fun i => ?_⟩
  constructor
  · intro gi t cl seed
    let Z : Set67 := fun y => ∃ j, a.f j = y ∧ t j
    have lift : Image a Z t := by
      constructor
      · rintro _ ⟨j,rfl,_⟩
        exact a.adj j
      · intro j
        constructor
        · rintro ⟨k,eq,hk⟩
          exact a.inj eq ▸ hk
        · exact fun hj => ⟨j,rfl,hj⟩
    have base : ∀ y, P y → Z y := by
      intro y hy
      obtain ⟨j,rfl⟩ := a.onto y (h.1 y hy)
      exact ⟨j,rfl,seed j ((h.2 j).mp hy)⟩
    exact (lift.2 i).mp (gi Z (lift.closed_iff.mpr cl) base)
  · intro gi
    have pull : Image a (gone Q x P) (fun j => gone Q x P (a.f j)) :=
      ⟨sub,fun _ => Iff.rfl⟩
    exact gi _ (pull.closed_iff.mp (gone_closed Q x P))
      (fun j hj => gone_seed ((h.2 j).mpr hj))

theorem Numbering.omitted_eq (a : Numbering Q x L) (i : Fin n) :
    Image a (omitted Q x (a.f i)) (L.omitted i) := by
  apply Image.gone_eq
  exact ⟨fun _ eq => eq.symm ▸ a.adj i,fun _ => ⟨a.inj,congrArg a.f⟩⟩

theorem Numbering.extra_eq (a : Numbering Q x L) (i j : Fin n) :
    Image a (extra Q x (a.f i) (a.f j)) (L.extra i j) := by
  apply Image.gone_eq
  have h := a.omitted_eq i
  exact ⟨fun y hy => hy.elim (h.1 y) (fun eq => eq.symm ▸ a.adj j),
    fun k => or_congr (h.2 k) ⟨a.inj,congrArg a.f⟩⟩

end Erdos151.Order67.R13
