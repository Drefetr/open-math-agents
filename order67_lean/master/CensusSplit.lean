import order67_lean.master.CensusWalkProof

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

/-- A contiguous block of masks from one parent certificate.  `chunks` is the
usual 20-bit token stream (chunked 64 tokens per Nat), `cnt` its token count,
and `acc` the bitwise-OR of `2^S` over the masks in the block. -/
structure Seg where
  chunks : List Nat
  cnt : Nat
  acc : Nat

/-- Run certificate entries until the token stream is exhausted. -/
def segAux (n : Nat) (children : List Nat) (P : Nat) :
    Nat → Cursor → Nat → Bool × Cursor × Nat
  | 0, st, acc => (false, st, acc)
  | fuel + 1, st, acc =>
      if st.rem = 0 then
        (true, st, acc)
      else
        let (S, st1) := nextTok st
        let (b, st2) := walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0
        if b then segAux n children P fuel st2 (acc ||| (2 ^ S))
        else (false, st2, acc)

theorem segAux_zero_eq (n : Nat) (children : List Nat) (P : Nat)
    (st : Cursor) (acc : Nat) :
    segAux n children P 0 st acc = (false, st, acc) := rfl

theorem segAux_succ_eq (n : Nat) (children : List Nat) (P : Nat)
    (fuel : Nat) (st : Cursor) (acc : Nat) :
    segAux n children P (fuel + 1) st acc =
      (if st.rem = 0 then
        (true, st, acc)
      else
        let (S, st1) := nextTok st
        let (b, st2) := walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0
        if b then segAux n children P fuel st2 (acc ||| (2 ^ S))
        else (false, st2, acc)) := rfl

/-- Run a whole certificate segment. -/
def segRun (n : Nat) (children : List Nat) (P : Nat)
    (chunks : List Nat) (cnt : Nat) : Bool × Cursor × Nat :=
  segAux n children P 1000000
    { cur := 0, left := 0, rem := cnt, chunks := chunks } 0

/-- Check one certificate segment and its precomputed accumulated mask. -/
def segCheck (n : Nat) (children : List Nat) (P : Nat)
    (chunks : List Nat) (cnt acc : Nat) : Bool :=
  let r := segRun n children P chunks cnt
  r.1 && (r.2.2 == acc)

theorem segCheck_run {n : Nat} {children : List Nat} {P : Nat}
    {chunks : List Nat} {cnt acc : Nat}
    (h : segCheck n children P chunks cnt acc = true) :
    (segRun n children P chunks cnt).1 = true ∧
      (segRun n children P chunks cnt).2.2 = acc := by
  unfold segCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem segAux_find {n : Nat} {children : List Nat} {P S : Nat} :
    ∀ (fuel : Nat) (st : Cursor) (acc : Nat),
      (segAux n children P fuel st acc).1 = true →
      (segAux n children P fuel st acc).2.2.testBit S = true →
      acc.testBit S = false →
      ∃ stX stY, nextTok stX = (S, stY) ∧
        (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h
    rw [segAux_zero_eq] at h
    exact (Bool.false_ne_true h).elim
  | succ fuel ih =>
    intro st acc h hfinal hzero
    rw [segAux_succ_eq] at h hfinal
    by_cases hrem : st.rem = 0
    · rw [if_pos hrem] at h hfinal
      change acc.testBit S = true at hfinal
      rw [hzero] at hfinal
      exact (Bool.false_ne_true hfinal).elim
    · rw [if_neg hrem] at h hfinal
      generalize htok : nextTok st = p at h hfinal
      cases p with
      | mk mask st1 =>
        dsimp only at h hfinal
        generalize hw : walk n mask (2 ^ n) (popOf mask) children 4096 st1 P 0 0 = q
          at h hfinal
        cases q with
        | mk b st2 =>
          dsimp only at h hfinal
          by_cases hb : b = true
          · simp only [hb, if_true] at h hfinal
            by_cases hmask : mask = S
            · subst mask
              have hwtrue : (walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0).1 = true := by
                rw [hw]
                simpa using hb
              exact ⟨st, st1, htok, hwtrue⟩
            · have hbit0 : (2 ^ mask).testBit S = false := by
                rw [Nat.testBit_two_pow]
                simp [hmask]
              have hacc' : (acc ||| (2 ^ mask)).testBit S = false := by
                rw [Nat.testBit_or, hzero, hbit0]
                rfl
              exact ih st2 (acc ||| (2 ^ mask)) h hfinal hacc'
          · simp only [hb] at h
            exact (Bool.false_ne_true h).elim

theorem segRun_find {n : Nat} {children : List Nat} {P : Nat}
    {S : Nat} {chunks : List Nat} {cnt acc : Nat}
    (h : segCheck n children P chunks cnt acc = true)
    (hbit : acc.testBit S = true) :
    ∃ stX stY, nextTok stX = (S, stY) ∧
      (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  obtain ⟨hrun, hacc⟩ := segCheck_run h
  have hfin : (segRun n children P chunks cnt).2.2.testBit S = true := by
    rw [hacc]
    exact hbit
  exact segAux_find 1000000
    { cur := 0, left := 0, rem := cnt, chunks := chunks } 0
    hrun hfin (Nat.zero_testBit S)

/-- All segments of one parent verify their internal walks. -/
def SegsOK (n : Nat) (children : List Nat) (P : Nat) : List Seg → Prop
  | [] => True
  | s :: ss => segCheck n children P s.chunks s.cnt s.acc = true ∧
      SegsOK n children P ss

theorem segsOK_mem {n : Nat} {children : List Nat} {P : Nat} :
    ∀ (segs : List Seg), SegsOK n children P segs →
      ∀ s ∈ segs, segCheck n children P s.chunks s.cnt s.acc = true := by
  intro segs
  induction segs with
  | nil =>
    intro h s hs
    simp at hs
  | cons a as ih =>
    intro h s hs
    rw [List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact h.1
    · exact ih h.2 s hmem

theorem foldl_or_testBit (l : List Nat) (init S : Nat) :
    (l.foldl (fun a b => a ||| b) init).testBit S = true ↔
      init.testBit S = true ∨ ∃ a ∈ l, a.testBit S = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (init ||| a), Nat.testBit_or, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with (hinit | ha) | ⟨x, hx, hbit⟩
      · exact Or.inl hinit
      · exact Or.inr ⟨a, by simp, ha⟩
      · exact Or.inr ⟨x, by simp [hx], hbit⟩
    · intro h
      rcases h with hinit | ⟨x, hx, hbit⟩
      · exact Or.inl (Or.inl hinit)
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl (Or.inr hbit)
        · exact Or.inr ⟨x, hx, hbit⟩

/-- One parent: all segment walks hold and the segment accumulators cover
exactly the admissible mask bitset. -/
def SingleParentOK (n : Nat) (children : List Nat) (P : Nat)
    (segs : List Seg) : Prop :=
  SegsOK n children P segs ∧
    (segs.map Seg.acc).foldl (fun a b => a ||| b) 0 = needBits n P

theorem SingleParentOK_find {n : Nat} {children : List Nat} {P S : Nat}
    {segs : List Seg} (h : SingleParentOK n children P segs)
    (hS : (needBits n P).testBit S = true) :
    ∃ stX stY, nextTok stX = (S, stY) ∧
      (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  obtain ⟨hsegs, hcov⟩ := h
  have hfold : ((segs.map Seg.acc).foldl (fun a b => a ||| b) 0).testBit S = true := by
    rw [hcov]
    exact hS
  have hfold' := (foldl_or_testBit (segs.map Seg.acc) 0 S).mp hfold
  rcases hfold' with hzero | ⟨a, ha, hbit⟩
  · rw [Nat.zero_testBit] at hzero
    exact (Bool.false_ne_true hzero).elim
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have hsc := segsOK_mem segs hsegs s hs
    exact segRun_find hsc hbit

/-- All parent classes of one level, aligned with the segment data. -/
def AllParentsOK (n : Nat) (children : List Nat) :
    List Nat → List (List Seg) → Prop
  | [], [] => True
  | P :: Ps, segs :: Ss =>
      SingleParentOK n children P segs ∧ AllParentsOK n children Ps Ss
  | _, _ => False

theorem AllParentsOK_find (n : Nat) (children : List Nat) :
    ∀ (parents : List Nat) (splits : List (List Seg)),
      AllParentsOK n children parents splits →
      ∀ P, P ∈ parents →
      ∀ S, (needBits n P).testBit S = true →
        ∃ stX stY, nextTok stX = (S, stY) ∧
          (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  intro parents
  induction parents with
  | nil =>
    intro splits h P hmem
    simp at hmem
  | cons P0 Ps ih =>
    intro splits h P hmem
    cases splits with
    | nil => cases h
    | cons segs Ss =>
      obtain ⟨hhead, htail⟩ := h
      rw [List.mem_cons] at hmem
      intro S hS
      rcases hmem with rfl | hmem
      · exact SingleParentOK_find hhead hS
      · exact ih Ss htail P hmem S hS

/-- All packed parents on a level are `PackedGood`. -/
def ParentsGood (n : Nat) : List Nat → Prop
  | [] => True
  | P :: Ps => PackedGood n P ∧ ParentsGood n Ps

theorem parentsGood_mem {n : Nat} :
    ∀ (parents : List Nat), ParentsGood n parents →
      ∀ P, P ∈ parents → PackedGood n P := by
  intro parents
  induction parents with
  | nil =>
    intro h P hmem
    simp at hmem
  | cons P0 Ps ih =>
    intro h P hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact h.1
    · exact ih h.2 P hmem

end Erdos151.Order67.Master.Region14
