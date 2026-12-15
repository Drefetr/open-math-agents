import Order67G11ElevenRootFiniteCheck
import Order67G11ElevenRootFiniteBase
import Order67G11ZeroTotal

namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover G11Core.Nine
open scoped Classical
local notation "V" => Fin 67

variable {n : Nat} {D : Data n} {g : Link n} {s : State n} {P : Finset V}

theorem subset_row {α : Type} {xs ys : List α} (h : ys ∈ sublists xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [sublists] at h; exact h ▸ List.Sublist.refl _
  | cons a xs ih =>
    rw [sublists,List.mem_append] at h
    rcases h with h | h
    · exact List.Sublist.cons a (ih h)
    · obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
      exact List.Sublist.cons_cons a (ih m)

theorem filtered_row {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ sublists xs := by
  induction xs with
  | nil => simp [sublists]
  | cons a xs ih =>
    by_cases h : p a
    · simp only [List.filter_cons,h,if_true,sublists,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · simp only [List.filter_cons,h,sublists,List.mem_append]
      exact Or.inl ih

theorem setbit {e : Edge n} {l : List (Edge n)} (he : e ∈ l) :
    (pack l).testBit (idx e.1 e.2) = true := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp he with h|h
    · subst e; simp
    · exact Or.inr (ih h)

theorem bit_hit {a b k : Nat} (h : a.testBit k = true) (u : b.testBit k = true) :
    a &&& b ≠ 0 := by
  intro e
  have t := congrArg (fun j : Nat => j.testBit k) e
  simp [Nat.testBit_and,h,u] at t

def anchor (D : Data n) (g : Link n) (y : V) : Row n :=
  row g (D.nodes y) (D.cost y)

theorem paid_bit {e : Edge n} (he : e ∈ edges g) {y : V} (hy : y ∈ D.supports e) :
    (anchor D g y).give.testBit (idx e.1 e.2) = true :=
  setbit (List.mem_filter.mpr ⟨he,(D.covers_iff y ((D.supports_iff _ _).mp hy).1 e).mpr hy⟩)

theorem force_other (good : D.Valid g) {y : V} (hy : y ∈ D.S)
    {t : Nat} (ht : t ∈ (anchor D g y).ask) :
    ∃ e ∈ edges g, t.testBit (idx e.1 e.2) = true ∧
      ∃ z ∈ D.supports e, z ≠ y := by
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hu,len⟩ := List.mem_filter.mp hu
  have nd : U.Nodup := (subset_row hu).nodup (List.filter_sublist.nodup (List.nodup_finRange n))
  have sub := (subset_row hu).subset
  by_contra! none
  have le := good.capacity y hy U nd sub (by
    intro e he hit
    apply card_le_one.mpr
    intro a ha b hb
    have h := none e he (setbit (List.mem_filter.mpr ⟨he,hit⟩))
    exact (h a ha).trans (h b hb).symm)
  have eq := eq_of_beq len
  omega

theorem row_mem (good : D.Valid g) {y : V} (hy : y ∈ D.S) (pos : 0 < D.cost y) :
    anchor D g y ∈ rows g := by
  refine List.mem_flatMap.mpr ⟨D.nodes y,filtered_row _ _,?_⟩
  rw [good.free y hy,if_neg (by decide : ¬false = true)]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨D.cost y,?_,rfl⟩,?_⟩
  · have := good.small y hy
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  · simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro h
    obtain ⟨_,_,hit,_⟩ := force_other good hy (List.contains_iff_mem.mp h)
    simp at hit

theorem useful_mem {r : Row n} (mem : r ∈ rows g) (ok : s.useful r = true) :
    r ∈ options (deck g) s := by
  obtain ⟨le,hit⟩ := Bool.and_eq_true_iff.mp ok
  have up := of_decide_eq_true le
  have pos : 0 < r.m := by
    obtain ⟨J,_,hm⟩ := List.mem_flatMap.mp mem
    split at hm
    · simp at hm
    obtain ⟨m,mem3,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    change 0 < m
    simp only [List.mem_cons,List.not_mem_nil] at mem3
    rcases mem3 with rfl|rfl|rfl|h <;> first | contradiction | decide
  have inc {L : List (Row n)} (h : r ∈ L) : r ∈ (bucket L).get s.left := by
    unfold Bucket.get
    split
    · exact List.mem_filter.mpr ⟨h,by simp; omega⟩
    split
    · exact List.mem_filter.mpr ⟨h,by simp; omega⟩
    exact h
  simp only [options]
  cases hl : (deck g).1.lookup (s.tickets.headD 0) with
  | none => exact inc mem
  | some b =>
    obtain ⟨u,v,eq,_⟩ := List.lookup_eq_some_iff.mp hl
    have h : (s.tickets.headD 0,b) ∈ (deck g).1 := by rw [eq]; simp
    obtain ⟨e,_,eq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at eq
    rw [Option.getD_some,←eq.2]
    apply inc
    refine List.mem_filter.mpr ⟨mem,?_⟩
    have ee := eq.1
    cases ht : s.tickets with
    | nil => simp [ht] at ee
    | cons a l => simpa [ee,ht] using (show a &&& r.give != 0 from by simpa [ht] using hit)

end Erdos151.Order67.G11.PureAnchor.Eleven
