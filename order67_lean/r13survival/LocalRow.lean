import order67_lean.r13survival.Seeds
import order67_lean.r13survival.LocalClosure
import order67_lean.r13survival.LocalStrong
import order67_lean.r13survival.LocalLoss

/-! The row computed on a numbered link agrees with the one charged
to the graph. Renumbering all positions leaves the sorted row unchanged. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

variable {n : Nat} {Q : Host} {x : V} {L : Link n}

def Link.Forced (L : Link n) (i j : Fin n) : Prop :=
  L.Trigger i ∧ ¬ L.omitted i j ∧ 58 < L.loss (L.extra i j)

noncomputable def Link.ask (L : Link n) (j : Fin n) : Nat :=
  (if ∃ i, L.Forced i j then 1 else 0) +
    count (fun l => L.adj j l ∧ ∃ i, L.Forced i j ∧ L.omitted i l)

noncomputable def Link.token (L : Link n) (i : Fin n) :=
  pack (L.w i) (encode ((positions (L.adj i)).map L.w)) (L.give i) (L.ask i)

noncomputable def Link.row (L : Link n) : Row :=
  (n,((List.finRange n).map L.token).mergeSort)

def Link.Screens (L : Link n) : Prop :=
  ∀ i, L.Trigger i → (10 ≤ n → L.Pre i) ∧ L.loss (L.omitted i) ≤ 58

theorem Numbering.screens (a : Numbering Q x L) (k : K4Free Q) (caps : AllCaps Q)
    (starts : Starts Q) : L.Screens := by
  intro i t
  obtain ⟨⟨S,out,pre⟩,loss⟩ := R13.screens k caps starts ((a.trigger_eq i).mpr t)
  rw [(a.omitted_eq i).loss_eq] at loss
  exact ⟨fun _ => a.pre out pre,loss⟩

theorem Numbering.force_eq (a : Numbering Q x L) (i j : Fin n) :
    Forced Q x (a.f i) (a.f j) ↔ L.Forced i j := by
  rw [Forced,a.trigger_eq,and_iff_right (a.adj j),(a.omitted_eq i).2 j,
    (a.extra_eq i j).loss_eq,Link.Forced]

theorem Numbering.ask_eq (a : Numbering Q x L) (j : Fin n) :
    ask Q x (a.f j) = L.ask j := by
  have test : needed Q x (a.f j) ↔ ∃ i, L.Forced i j := by
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨i,rfl⟩ := a.onto v h.1.1
      exact ⟨i,(a.force_eq i j).mp h⟩
    · rintro ⟨i,h⟩
      exact ⟨a.f i,(a.force_eq i j).mpr h⟩
  have image : Image a (missing Q x (a.f j))
      (fun l => L.adj j l ∧ ∃ i, L.Forced i j ∧ L.omitted i l) := by
    constructor
    · rintro z ⟨_,v,h,hz⟩
      exact gone_sub (B := fun z => z = v) (by rintro _ rfl; exact h.1.1) z hz
    intro l
    rw [missing,a.edge]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨v,h,hz⟩
      obtain ⟨i,rfl⟩ := a.onto v h.1.1
      exact ⟨i,(a.force_eq i j).mp h,((a.omitted_eq i).2 l).mp hz⟩
    · rintro ⟨i,h,hz⟩
      exact ⟨a.f i,(a.force_eq i j).mpr h,((a.omitted_eq i).2 l).mpr hz⟩
  simp only [ask,Link.ask,test,image.card]

theorem Numbering.token_eq (a : Numbering Q x L) (i : Fin n) :
    edgeToken Q x (a.f i) = L.token i := by
  have p := (a.neighbours i).perm.map (fun y => degree Q y - 8)
  rw [List.map_map] at p
  have e : (fun y => degree Q y - 8) ∘ a.f = L.w := by
    funext j; simp [a.label]
  rw [e] at p
  rw [edgeToken,Link.token,word,a.label,a.give_eq,a.ask_eq,encode_perm p.symm]
  simp

theorem sorted_eq {l m : List Nat} (p : l.Perm m) : l.mergeSort = m.mergeSort := by
  have ord (u : List Nat) : u.mergeSort.Pairwise (fun a b => a ≤ b) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) u
    simpa using h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (ord _) (ord _)
    ((List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm))

theorem Numbering.row_eq (a : Numbering Q x L) : row Q x = L.row := by
  have p := a.all.perm.map (edgeToken Q x)
  have e : edgeToken Q x ∘ a.f = L.token := funext a.token_eq
  rw [List.map_map,e,show positions (fun _ : Fin n => True) = List.finRange n
    from by simp [positions]] at p
  rw [row,Link.row,a.size,sorted_eq p.symm]

theorem isomorphic_rows {R : Host} {y : V} (a : Numbering Q x L) (b : Numbering R y L) :
    row Q x = row R y := a.row_eq.trans b.row_eq.symm

end Erdos151.Order67.R13
