import order67_lean.r13survival.Numbering

/-! The cut test on any subset of a numbered link. Transport both
directions of a split, then compare the one- and two-position tests. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

def Link.Split (L : Link n) (s : Fin n → Prop) : Prop :=
  ∃ b : Fin n → Bool, ∀ ⦃i j k l⦄,
    s i → s j → L.adj i j → b i = b j →
    s k → s l → L.adj k l → b k = b l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def Link.Strong (L : Link n) (s : Fin n → Prop) : Prop :=
  8 ≤ count s ∧ ¬ L.Split s

def Link.Trigger (L : Link n) (i : Fin n) : Prop :=
  ¬ L.Strong (fun j => j ≠ i ∧ (L.adj i j → 1 ≤ L.w j))

noncomputable def Link.give (L : Link n) (i : Fin n) : Nat :=
  if L.Strong (fun j => j ≠ i) then
    1 + count (fun j => L.adj i j ∧ L.Strong (fun k => k ≠ i ∧ k ≠ j))
  else 0

variable {a : Numbering Q x L} {P : Set67} {s : Fin n → Prop}

theorem Image.split_eq (h : Image a P s) :
    WitnessCore.Split Q P ↔ L.Split s := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun i => b (a.f i),?_⟩
    intro i j k l si sj ij bij sk sl kl bkl
    rcases hb ((h.2 i).mpr si) ((h.2 j).mpr sj) ((a.edge i j).mpr ij) bij
      ((h.2 k).mpr sk) ((h.2 l).mpr sl) ((a.edge k l).mpr kl) bkl with ⟨u,v⟩ | ⟨u,v⟩
    · exact .inl ⟨a.inj u,a.inj v⟩
    · exact .inr ⟨a.inj u,a.inj v⟩
  · rintro ⟨b,hb⟩
    let c := fun z => decide (∃ i, a.f i = z ∧ b i = true)
    have pull (i : Fin n) : c (a.f i) = b i := by
      rw [Bool.eq_iff_iff]
      unfold c
      rw [decide_eq_true_iff]
      exact ⟨fun ⟨_,e,hi⟩ => a.inj e ▸ hi,fun hi => ⟨i,rfl,hi⟩⟩
    refine ⟨c,?_⟩
    intro u v w z pu pv uv cuv pw pz wz cwz
    obtain ⟨i,rfl⟩ := a.onto u (h.1 _ pu)
    obtain ⟨j,rfl⟩ := a.onto v (h.1 _ pv)
    obtain ⟨k,rfl⟩ := a.onto w (h.1 _ pw)
    obtain ⟨l,rfl⟩ := a.onto z (h.1 _ pz)
    rw [pull,pull] at cuv cwz
    rcases hb ((h.2 i).mp pu) ((h.2 j).mp pv) ((a.edge i j).mp uv) cuv
      ((h.2 k).mp pw) ((h.2 l).mp pz) ((a.edge k l).mp wz) cwz with ⟨e,f⟩ | ⟨e,f⟩
    · exact .inl ⟨congrArg a.f e,congrArg a.f f⟩
    · exact .inr ⟨congrArg a.f e,congrArg a.f f⟩

theorem Image.strong_eq (h : Image a P s) : Strong Q P ↔ L.Strong s := by
  rw [Strong,Link.Strong,h.card,h.split_eq]

theorem Numbering.trigger_eq (a : Numbering Q x L) (i : Fin n) :
    Trigger Q x (a.f i) ↔ L.Trigger i := by
  have im : Image a (initial Q x (a.f i))
      (fun j => j ≠ i ∧ (L.adj i j → 1 ≤ L.w j)) := by
    refine ⟨fun _ h => h.1.1,?_⟩
    intro j
    rw [initial,dropOne,and_iff_right (a.adj j),a.edge,a.label]
    exact and_congr ⟨fun h e => h (congrArg a.f e),fun h e => h (a.inj e)⟩
      (imp_congr_right fun _ => by omega)
  rw [Trigger,and_iff_right (a.adj i),im.strong_eq,Link.Trigger]

theorem Numbering.give_eq (a : Numbering Q x L) (i : Fin n) :
    give Q x (a.f i) = L.give i := by
  have ne (j k : Fin n) : a.f j ≠ a.f k ↔ j ≠ k :=
    ⟨fun h e => h (congrArg a.f e),fun h e => h (a.inj e)⟩
  have one : Image a (dropOne Q x (a.f i)) (fun j => j ≠ i) :=
    ⟨fun _ h => h.1,fun j => (and_iff_right (a.adj j)).trans (ne j i)⟩
  have two (j : Fin n) : Image a (fun z => dropOne Q x (a.f i) z ∧ z ≠ a.f j)
      (fun k => k ≠ i ∧ k ≠ j) :=
    ⟨fun _ h => h.1.1,fun k => and_congr (one.2 k) (ne k j)⟩
  have cap : Image a (spare Q x (a.f i))
      (fun j => L.adj i j ∧ L.Strong (fun k => k ≠ i ∧ k ≠ j)) := by
    refine ⟨fun _ h => h.1.1,?_⟩
    intro j
    rw [spare,shared,and_iff_right (a.adj j),a.edge,(two j).strong_eq]
  simp only [give,Link.give,one.strong_eq,cap.card]

end Erdos151.Order67.R13
