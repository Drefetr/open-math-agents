import order67_lean.pathrank.Numbering
import Witness16.Words
import Mathlib.Data.Finset.Card

/-! Local response predicates and bit operations on numbered links of size at most ten. -/

namespace Erdos151.GeneralLower.Order27.Link93

open Erdos151.Order67.PathRank

def full (r : List ℕ) := 2^r.length - 1
def num (r : List ℕ) (s : ℕ) := bits r.length s
def intoM (r : List ℕ) (s : ℕ) (i : Fin r.length) := num r (r.get i &&& s)
def edges (r : List ℕ) (a b : ℕ) :=
  ((List.finRange r.length).map fun i => if a.testBit i.val then intoM r b i else 0).sum
def nine (r : List ℕ) (l t : ℕ) := full r ^^^ (l ||| t)

def GoodCut (r : List ℕ) (z : ℕ) : Prop :=
  ∀ c : ℕ, let s := full r ^^^ z
           let a := s &&& c
           let b := s ^^^ a
           2 < edges r a a + edges r b b

structure Keep (r : List ℕ) (l : ℕ) (v : Fin r.length) (z : ℕ) : Prop where
  bound : z < 2^r.length
  here : z.testBit v.val = true
  small : num r z + 8 ≤ r.length
  spread : ∀ i j : Fin r.length, z.testBit i.val = true → l.testBit j.val = true →
    (r.get i).testBit j.val = true → z.testBit j.val = true
  firm : GoodCut r (2^v.val)

structure Loss (r : List ℕ) (l t : ℕ) (v : Fin r.length) (z : ℕ) : Prop where
  bound : z < 2^r.length
  here : z.testBit v.val = true
  lights : ∀ i : Fin r.length, l.testBit i.val = true → z.testBit i.val = true
  stable : ∀ i : Fin r.length, z.testBit i.val = false →
    intoM r z i ≤ (if t.testBit i.val then 1 else 0)
  bill : 120 + 2*r.length + 16*num r z + 2*num r (z &&& t) ≤
    212 + 2*num r l + edges r z z

structure Row (r : List ℕ) (l t : ℕ) : Prop where
  light : l < 2^r.length
  ten : t < 2^r.length
  dis : ∀ i : Fin r.length, l.testBit i.val = true → t.testBit i.val = false
  price : r.length + num r t ≤ num r l +
    (if r.length = 8 then 15 else if r.length = 9 then 13 else if t = 0 then 10 else 9)
  diamond : r.length = 8 → ∀ i : Fin r.length, l.testBit i.val = true → intoM r l i ≤ 1
  response : ∀ v : Fin r.length, (∃ z, Keep r l v z) ∨ (∃ z, Loss r l t v z)

def Goal (r : List ℕ) (l t : ℕ) : Prop :=
  let u := edges r (full r) (full r)
  let n := nine r l t
  if r.length = 8 then u + 54 ≤ 2 * edges r n t + 15 * edges r t t
  else if r.length = 9 then u + 2 * edges r l t ≤ 12 + 4 * num r t
  else u + 4 * num r n + 15 * edges r l t ≤ 80

def Valid (r : List ℕ) : Prop := ∀ l t, Row r l t → Goal r l t

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93

open Finset Erdos151.Order67.PathRank

/-- Only branch at positions present in the mask. -/
def submasks : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | d+1, a =>
    let low := submasks d a
    if a.testBit d then low ++ low.map (· + 2^d) else low

theorem mem_submasks {d a b : ℕ} (bd : b < 2^d)
    (sub : ∀ i : Fin d, b.testBit i.val = true → a.testBit i.val = true) :
    b ∈ submasks d a := by
  induction d generalizing b with
  | zero =>
    have : b = 0 := by simpa using bd
    simp [this, submasks]
  | succ d ih =>
    rw [submasks]
    by_cases small : b < 2^d
    · have low := ih small (fun i => sub i.castSucc)
      split
      · exact List.mem_append_left _ low
      exact low
    have div : b / 2^d = 1 := Nat.div_eq_of_lt_le
      (by simpa using Nat.le_of_not_gt small)
      (by simpa [Nat.pow_succ,Nat.mul_comm] using bd)
    have bit : b.testBit d = true := by simp [Nat.testBit_eq_decide_div_mod_eq, div]
    have on : a.testBit d = true := sub ⟨d,Nat.lt_succ_self _⟩ bit
    have eq : b % 2^d + 2^d = b := by simpa [div] using Nat.mod_add_div b (2^d)
    rw [if_pos on]
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨b % 2^d,ih (Nat.mod_lt _ (Nat.two_pow_pos d)) ?_,eq⟩
    intro i h
    apply sub i.castSucc
    simpa [Nat.testBit_mod_two_pow,i.isLt] using h

/-- Four bits per entry, indexed by the low ten bits. -/
private def pop (a : ℕ) : ℕ :=
  (0xa998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) &&& 15

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem pop_checked : ∀ i : Fin 1024, pop i.val = bits 10 i.val := by
  decide +kernel

private theorem extend_bits {d : ℕ} (h : d ≤ 10) (a : ℕ) :
    bits d a = bits 10 (a % 2^d) := by
  let l := (List.finRange d).filter fun i => a.testBit i.val
  let u := (List.finRange 10).filter fun i => (a % 2^d).testBit i.val
  have dl : l.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have du : u.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  rw [bits,bits,List.countP_eq_length_filter,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup dl, ← List.toFinset_card_of_nodup du]
  apply card_bij (fun i _ => Fin.castLE h i)
  · intro i hi
    simpa [l,u,Nat.testBit_mod_two_pow,i.isLt] using hi
  · intro i _ j _ eq
    exact Fin.ext (congrArg (fun t : Fin 10 => t.val) eq)
  · intro i hi
    have t : i.val < d ∧ a.testBit i.val = true := by
      simpa [u,Nat.testBit_mod_two_pow] using hi
    exact ⟨⟨i.val,t.1⟩,by simp [l,t.2],rfl⟩

def count (r : List ℕ) (a : ℕ) : ℕ :=
  if r.length ≤ 10 then pop (a % 2^r.length) else num r a

theorem count_eq (r : List ℕ) (a : ℕ) : count r a = num r a := by
  unfold count
  split
  next h =>
    have bd : a % 2^r.length < 1024 :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    exact (pop_checked ⟨_,bd⟩).trans (extend_bits h a).symm
  rfl

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93

/-- Ordered incidences from the first mask to the second, using the
checked population count of each row intersection. -/
def fastEdges (r : List ℕ) (a b : ℕ) :=
  (List.finRange r.length).foldr
    (fun i n => if a.testBit i.val then count r (r.get i &&& b) + n else n) 0

theorem fastEdges_eq (r : List ℕ) (a b : ℕ) : fastEdges r a b = edges r a b := by
  unfold fastEdges edges
  induction List.finRange r.length with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,ih]
    cases a.testBit i.val <;> simp [intoM,count_eq]

/-- A certificate entry names a selection and a cut after removing
that selection. Both parts together must contain at most one edge. -/
def blocked (r : List ℕ) (cs : List (ℕ × ℕ)) (i : Fin r.length) : Bool :=
  let s := full r ^^^ 2^i.val
  cs.any fun p =>
    p.1 == i.val &&
    (let a := s &&& p.2
     let b := s ^^^ a
     decide (fastEdges r a a + fastEdges r b b ≤ 2))

/-- A surviving centre still needs eight positions. Count the selected
position and its light neighbours, then propagate once more through
each such neighbour. -/
def canKeep (r : List ℕ) (l : ℕ) (i : Fin r.length) : Bool :=
  let a := r.get i &&& l
  if a = 0 then decide (9 ≤ r.length) else
    let b := 2^i.val ||| a
    decide (count r b + 8 ≤ r.length) &&
    (List.finRange r.length).all fun j =>
      !(a.testBit j.val) || decide (count r (b ||| (r.get j &&& l)) + 8 ≤ r.length)

theorem keep_ok {r : List ℕ} {l z : ℕ} {i : Fin r.length}
    (cs : List (ℕ × ℕ)) (h : Keep r l i z) :
    blocked r cs i = false ∧ canKeep r l i = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨p,_,hit⟩ := List.any_eq_true.mp bad
    have cheap := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
    rw [fastEdges_eq,fastEdges_eq] at cheap
    exact (h.firm p.2).not_ge cheap
  have enough : 9 ≤ r.length := by
    have pos : 0 < num r z := List.countP_pos_iff.mpr ⟨i,by simp,h.here⟩
    have := h.small
    omega
  have fits {s : ℕ} (sub : ∀ j : Fin r.length, s.testBit j.val = true → z.testBit j.val = true) :
      decide (count r s + 8 ≤ r.length) = true := by
    rw [count_eq]
    have le : num r s ≤ num r z := List.countP_mono_left fun j _ => sub j
    exact decide_eq_true ((Nat.add_le_add_right le 8).trans h.small)
  have nextLight (u j : Fin r.length) (gone : z.testBit u.val = true)
      (hit : (r.get u &&& l).testBit j.val = true) : z.testBit j.val = true := by
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    exact h.spread u j gone hit.2 hit.1
  have first (j : Fin r.length)
      (hit : (2^i.val ||| (r.get i &&& l)).testBit j.val = true) : z.testBit j.val = true := by
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with eq | e
    · rw [← eq]
      exact h.here
    exact nextLight i j h.here e
  unfold canKeep
  dsimp only
  split
  · exact decide_eq_true enough
  refine Bool.and_eq_true_iff.mpr ⟨fits first,List.all_eq_true.mpr ?_⟩
  intro j _
  cases seen : (r.get i &&& l).testBit j.val with
  | false => rfl
  | true =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply fits
    intro u hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (first u) (nextLight j u (nextLight i j h.here seen))

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93

open Erdos151.Order67.PathRank

/-- Each bit position t prices the intersection of a with t. The high
half spends one unit exactly when the new position belongs to a. -/
def fits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, a, b =>
    if d+1 ≤ b then 2^(2^(d+1)) - 1 else
    let lo := fits d a b
    let hi := if a.testBit d then (if b = 0 then 0 else fits d a (b-1)) else lo
    lo ||| (hi <<< (2^d))

/-- Bit t is available when t contains all required positions of a. -/
def needs : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, a =>
    let hi := needs d a
    let lo := if a.testBit d then 0 else hi
    lo ||| (hi <<< (2^d))

private theorem upper_half {d t : ℕ} (bd : t < 2^(d+1)) (hi : 2^d ≤ t) :
    t.testBit d = true ∧ t - 2^d = t % 2^d := by
  have div : t / 2^d = 1 := Nat.div_eq_of_lt_le
    (by simpa using hi)
    (by simpa [Nat.pow_succ,Nat.mul_comm] using bd)
  have eq : t % 2^d + 2^d = t := by simpa [div] using Nat.mod_add_div t (2^d)
  exact ⟨by simp [Nat.testBit_eq_decide_div_mod_eq,div],by omega⟩

private theorem bits_step (d a t : ℕ) :
    bits (d+1) (a &&& t) = bits d (a &&& t) +
      if a.testBit d && t.testBit d then 1 else 0 := by
  unfold bits
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last, Nat.testBit_and]

private theorem bits_low (d a t : ℕ) :
    bits d (a &&& (t % 2^d)) = bits d (a &&& t) := by
  unfold bits
  apply List.countP_congr
  intro i _
  simp [Nat.testBit_and,Nat.testBit_mod_two_pow,i.isLt]

theorem fits_ok {d a b t : ℕ} (bd : t < 2^d) (le : bits d (a &&& t) ≤ b) :
    (fits d a b).testBit t = true := by
  induction d generalizing b t with
  | zero =>
    have : t = 0 := by simpa using bd
    simp [this,fits]
  | succ d ih =>
    rw [bits_step] at le
    rw [fits]
    by_cases room : d+1 ≤ b
    · rw [if_pos room, Nat.testBit_two_pow_sub_one, decide_eq_true bd]
    rw [if_neg room]
    dsimp only
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases low : t < 2^d
    · exact .inl (ih low (by omega))
    have hi := Nat.le_of_not_gt low
    obtain ⟨on,rem⟩ := upper_half bd hi
    right
    rw [Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and, rem]
    by_cases act : a.testBit d = true
    · simp [act,on] at le
      rw [if_pos act, if_neg (show b ≠ 0 by omega)]
      apply ih (Nat.mod_lt _ (Nat.two_pow_pos d))
      rw [bits_low]
      omega
    rw [if_neg act]
    apply ih (Nat.mod_lt _ (Nat.two_pow_pos d))
    rw [bits_low]
    omega

theorem needs_ok {d a t : ℕ} (bd : t < 2^d)
    (sub : ∀ i : Fin d, a.testBit i.val = true → t.testBit i.val = true) :
    (needs d a).testBit t = true := by
  induction d generalizing t with
  | zero =>
    have : t = 0 := by simpa using bd
    simp [this,needs]
  | succ d ih =>
    rw [needs]
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases low : t < 2^d
    · have off : ¬ a.testBit d = true := by
        intro bit
        have on : t.testBit d = true := sub ⟨d,Nat.lt_succ_self _⟩ bit
        rw [Nat.testBit_lt_two_pow low] at on
        contradiction
      rw [if_neg off]
      exact .inl (ih low (fun i => sub i.castSucc))
    have hi := Nat.le_of_not_gt low
    right
    rw [Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and, (upper_half bd hi).2]
    apply ih (Nat.mod_lt _ (Nat.two_pow_pos d))
    intro i h
    simp [Nat.testBit_mod_two_pow,i.isLt,show t.testBit i.val = true from sub i.castSucc h]

end Erdos151.GeneralLower.Order27.Link93
