import Order67G11ElevenRootFinitePay
import Order67G11ElevenRootFiniteFiveCheck
import Order67G11ElevenRootSmallTest

/-! Auxiliary requests are witnessed by actual positive anchors. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.Five
open Finset ZeroCover
open scoped Classical
local notation "V" => Fin 67

variable {D : Data 5} {g : Link 5} {s : State 5} {P : Finset V} {L : List Request}

def Present (D : Data 5) (g : Link 5) (L : List Request) : Prop :=
  ∀ f ∈ L, ∃ a ∈ positive D, f (anchor D g a) = true

theorem has_visit (good : D.Valid g) (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true) :
    Present D g visit := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,ha,ai⟩ := cov i
  exact ⟨a,pos_node good ha ai, List.contains_iff_mem.mpr ((D.nodes_iff _ _).mpr ai)⟩

theorem has_apart (good : D.Valid g) {i j} (no : ¬ Test5.anchors D i ⊆ Test5.anchors D j) :
    ∃ a ∈ positive D, apart i j (anchor D g a) = true := by
  obtain ⟨a,ha,hj⟩ := Set.not_subset.mp no
  obtain ⟨sa,ai⟩ := mem_filter.mp ha
  have aj : D.belongs a j = false := by
    by_contra! h
    exact hj (mem_filter.mpr ⟨sa,by simpa using h⟩)
  exact ⟨a,pos_node good sa ai,by simp [apart,anchor,row,D.nodes_iff,ai,aj]⟩

theorem has_ask (good : D.Valid g) (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {i j} (h : Test5.possible D g i j) : Present D g (ask i j) := by
  obtain ⟨_,⟨a,ha⟩,ij,ji⟩ := h
  obtain ⟨sa,ai⟩ := mem_filter.mp (mem_inter.mp ha).1
  have aj := (mem_filter.mp (mem_inter.mp ha).2).2
  intro f hf
  simp only [ask,List.mem_cons] at hf
  rcases hf with rfl|rfl|rfl|v
  · exact ⟨a,pos_node good sa ai,by simp [both,anchor,row,D.nodes_iff,ai,aj]⟩
  · exact has_apart good ij
  · exact has_apart good ji
  · exact has_visit good cov f v

theorem pick (h : Run D g s P) (present : Present D g L) (pos : 0 < s.left) :
    ∃ y ∈ positive D \ P, allowed L s (anchor D g y) = true := by
  cases hm : more L s with
  | nil =>
    obtain ⟨y,hy,use⟩ := h.pick pos
    exact ⟨y,hy,by simp [allowed,hm,use]⟩
  | cons f fs =>
    have ht : s.tickets.isEmpty = true := by
      by_contra no
      simp [more,no] at hm
    have mem : f ∈ more L s := by simp [hm]
    rw [more,if_pos ht] at mem
    obtain ⟨fl,fail⟩ := List.mem_filter.mp mem
    obtain ⟨y,hy,hit⟩ := present f fl
    have ny : y ∉ P := by
      intro member
      have ok : s.picked.any f = true := List.any_eq_true.mpr ⟨_,h.listed _ member,hit⟩
      simp [ok] at fail
    have yp := mem_sdiff.mpr ⟨hy,ny⟩
    have le : (anchor D g y).m ≤ s.left := by
      rw [h.left]
      exact single_le_sum (f:=D.cost) (fun _ _ => Nat.zero_le _) yp
    have tt : s.tickets = [] := by simpa using ht
    exact ⟨y,yp,by simp [allowed,hm,hit,State.useful,le,tt]⟩

theorem done (h : Run D g s P) (good : D.Valid g) (present : Present D g L)
    {fuel : Nat} (ok : test g L (deck g) fuel s = true) :
    ∃ t : State 5, Run D g t (positive D) ∧ t.tickets = [] ∧ finish g t = true := by
  induction fuel generalizing s P with
  | zero =>
    rw [test,Bool.and_eq_true] at ok
    obtain ⟨rfl,tt⟩ := h.done (of_decide_eq_true ok.1)
    exact ⟨s,h,tt,ok.2⟩
  | succ k ih =>
    rw [test] at ok
    split at ok
    · next z =>
      obtain ⟨rfl,tt⟩ := h.done (eq_of_beq z)
      exact ⟨s,h,tt,ok⟩
    next z =>
      obtain ⟨y,hy,use⟩ := pick h present (by simp at z; omega)
      obtain ⟨sy,pos⟩ := mem_filter.mp (mem_sdiff.mp hy).1
      have testOK := List.all_eq_true.mp ok _
        (useful_mem (row_mem good sy pos) (Bool.and_eq_true_iff.mp use).1)
      simp only [use,Bool.not_true,Bool.false_or] at testOK
      exact ih (h.step good hy) testOK

theorem cand_of_possible (good : D.Valid g) (h : Run D g s (positive D))
    (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {i j} (p : Test5.possible D g i j) : cand g s.picked i j = true := by
  have ok : ∀ f ∈ ask i j, s.picked.any f = true := by
    intro f hf
    obtain ⟨a,ha,e⟩ := has_ask good cov p f hf
    exact List.any_eq_true.mpr ⟨_,h.listed _ ha,e⟩
  rw [cand]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨p.1,ok _ (by simp [ask])⟩,ok _ (by simp [ask])⟩,ok _ (by simp [ask])⟩

theorem candidate_mem (good : D.Valid g) (h : Run D g s (positive D))
    (cov : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {i j} (p : Test5.possible D g i j) : (i,j) ∈ candidates g s.picked :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩,
    cand_of_possible good h cov p⟩

theorem free_of_check (no : triangle g sites = false) : Test5.free g := by
  intro i j k h
  have t : triangle g sites = true := by
    simp only [triangle,List.any_eq_true,Bool.and_eq_true]
    exact ⟨i,List.mem_finRange _,j,List.mem_finRange _,h.1,
      k,List.mem_finRange _,h.2⟩
  exact Bool.false_ne_true (no.symm.trans t)

end Erdos151.Order67.G11.PureAnchor.Eleven.Five
