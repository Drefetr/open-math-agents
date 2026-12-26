import General93Masks

/-! A kernel checker for the three order-23 inequalities. Each bit indexes a possible mask. -/

/-
Bit-parallel pruning of missing sets

Each bit of a word represents one possible missing set. The two
accumulators record at least one and at least two hits in a row.
A surviving vertex cannot have two hits, regardless of its degree label.
Only the set bits in the resulting word are visited during enumeration.
-/

namespace Erdos151.GeneralLower.Order27.Link93

open Erdos151.Order67.PathRank

/-- Bit z of column j indicates that the missing set z contains j. -/
private def lossColumn : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem lossColumns :
    ∀ j : Fin 10, lossColumn j.val = Witness16.column 10 j.val := by decide +kernel

private theorem lossColumn_at {j z : ℕ} (hj : j < 10) (hz : z < 2^10) :
    (lossColumn j).testBit z = z.testBit j := by
  have eq : lossColumn j = Witness16.column 10 j := lossColumns ⟨j,hj⟩
  rw [eq,Witness16.mem_column hj hz]

private def scanHits {d : ℕ} (a : ℕ) : List (Fin d) → ℕ × ℕ
  | [] => (0, 0)
  | j :: js =>
    let p := scanHits a js
    if a.testBit j.val then
      let c := lossColumn j.val
      (p.1 ||| c, p.2 ||| (p.1 &&& c))
    else p

private theorem scanHits_at {d z : ℕ} (len : d ≤ 10) (hz : z < 2^10)
    (a : ℕ) (js : List (Fin d)) :
    ((scanHits a js).1.testBit z = true ↔
      1 ≤ js.countP (fun j => a.testBit j.val && z.testBit j.val)) ∧
    ((scanHits a js).2.testBit z = true ↔
      2 ≤ js.countP (fun j => a.testBit j.val && z.testBit j.val)) := by
  induction js with
  | nil => simp [scanHits]
  | cons j js ih =>
    have col := lossColumn_at (j.isLt.trans_le len) hz
    cases aj : a.testBit j.val <;> cases zj : z.testBit j.val <;>
      simp [scanHits, Nat.testBit_or, Nat.testBit_and,
        Bool.or_eq_true, Bool.and_eq_true, aj, col, zj, ih.1, ih.2]
    intro two
    have pos : 0 < js.countP (fun j => a.testBit j.val && z.testBit j.val) := by omega
    simpa using pos

private theorem fullBit {d z : ℕ} (lt : z < 2^d) :
    (Witness16.full d).testBit z = true := by
  rw [Witness16.full,Nat.testBit_two_pow_sub_one,decide_eq_true lt]

private def accepts (r : List ℕ) (i : Fin r.length) :=
  lossColumn i.val |||
    (Witness16.full 10 ^^^ (scanHits (r.get i) (List.finRange r.length)).2)

private theorem accepts_loss {r : List ℕ} {l t z : ℕ} {i : Fin r.length}
    (len : r.length ≤ 10) (h : Loss r l t i z) (j : Fin r.length) :
    (accepts r j).testBit z = true := by
  have hz := h.bound.trans_le (Nat.pow_le_pow_right (by decide) len)
  rw [accepts,Nat.testBit_or,lossColumn_at (j.isLt.trans_le len) hz]
  cases on : z.testBit j.val with
  | true => simp
  | false =>
    have miss : (scanHits (r.get j) (List.finRange r.length)).2.testBit z = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have two : 2 ≤ intoM r z j := by
        have many := (scanHits_at len hz _ _).2.mp hit
        simpa only [intoM,num,bits,Nat.testBit_and] using many
      have one := h.stable j on
      split at one <;> omega
    rw [Nat.testBit_xor,miss,fullBit hz]
    rfl

/-- Split nonzero words into halves. A zero subtree costs one test. -/
private def collectHits : ℕ → ℕ → ℕ → List ℕ
  | 0, w, base => if w = 0 then [] else [base]
  | d+1, w, base =>
    if w = 0 then [] else
      collectHits d (w &&& Witness16.full d) base ++
      collectHits d (w >>> 2^d) (base + 2^d)

private theorem collectHits_mem {d w z : ℕ} (base : ℕ)
    (lt : z < 2^d) (hit : w.testBit z = true) : base+z ∈ collectHits d w base := by
  induction d generalizing z w base with
  | zero =>
    have ne : w ≠ 0 := by intro eq; simp [eq] at hit
    have zero : z = 0 := by simp at lt; omega
    simp [collectHits,ne,zero]
  | succ d ih =>
    have ne : w ≠ 0 := by intro eq; simp [eq] at hit
    rw [collectHits,if_neg ne,List.mem_append]
    by_cases lo : z < 2^d
    · left
      apply ih base lo
      simp [Witness16.full,lo,hit]
    · right
      have hi : z - 2^d < 2^d := by rw [Nat.pow_succ] at lt; omega
      rw [show base + z = base + 2^d + (z - 2^d) by omega]
      apply ih _ hi
      rw [Nat.testBit_shiftRight]
      convert hit using 2
      omega

/-- For links of size at most ten, enumerate nonempty masks with at most one
missing neighbour at each surviving position. No graph or labelling hypotheses
enter the scan. -/
def losses (r : List ℕ) : List ℕ :=
  let w := Witness16.meet r.length (List.finRange r.length) (accepts r)
  collectHits r.length (w &&& (Witness16.full 10 ^^^ 2^0)) 0

theorem loss_mem {r : List ℕ} {l t z : ℕ} {i : Fin r.length}
    (len : r.length ≤ 10) (h : Loss r l t i z) : z ∈ losses r := by
  have ne : z ≠ 0 := by
    intro eq
    have := h.here
    simp [eq] at this
  have hz := h.bound.trans_le (Nat.pow_le_pow_right (by decide) len)
  unfold losses
  dsimp only
  rw [← Nat.zero_add z]
  apply collectHits_mem 0 h.bound
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨(Witness16.mem_meet h.bound).mpr (fun j _ => accepts_loss len h j),?_⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,fullBit hz,decide_eq_false (Ne.symm ne)]
  rfl

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93


/-- Visit the set bits of a word indexed by masks on d positions. -/
def unpackWord (d word : ℕ) : List ℕ := collectHits d word 0

theorem unpackWord_ok {d word z : ℕ} (bd : z < 2^d) (bit : word.testBit z = true) :
    z ∈ unpackWord d word := by
  simpa only [Nat.zero_add,unpackWord] using collectHits_mem 0 bd bit

/-- Retain only stable missing sets containing the selected position.
Intersecting before enumeration discards entire empty subtrees. -/
def atPivot (r : List ℕ) (i : Fin r.length) : List ℕ :=
  let w := Witness16.meet r.length (List.finRange r.length) (accepts r)
  unpackWord r.length (w &&& lossColumn i.val)

theorem atPivot_ok {r : List ℕ} {l t z : ℕ} {i : Fin r.length}
    (len : r.length ≤ 10) (h : Loss r l t i z) : z ∈ atPivot r i := by
  have hz := h.bound.trans_le (Nat.pow_le_pow_right (by decide) len)
  unfold atPivot
  apply unpackWord_ok h.bound
  rw [Nat.testBit_and,Bool.and_eq_true,lossColumn_at (i.isLt.trans_le len) hz]
  exact ⟨(Witness16.mem_meet h.bound).mpr (fun j _ => accepts_loss len h j),h.here⟩

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93

open Erdos151.Order67.PathRank

open private pack reads from order67_lean.pathrank.Numbering

variable {r : List ℕ} {l t z : ℕ} {i : Fin r.length}

def sub (a b : ℕ) := a &&& b == a

theorem sub_of_bits {d a b : ℕ} (bd : a < 2^d)
    (h : ∀ i : Fin d, a.testBit i.val = true → b.testBit i.val = true) : sub a b := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < d
  · cases ha : a.testBit j
    · rfl
    · rw [h ⟨j,hj⟩ ha]; rfl
  · simp [Nat.testBit_lt_two_pow (bd.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ j)))]

private theorem mono {a b : ℕ}
    (h : ∀ i : Fin r.length, a.testBit i.val = true → b.testBit i.val = true) :
    num r a ≤ num r b := List.countP_mono_left fun i _ => h i

/-- Survivors incident to the loss must be tens. -/
def must (r : List ℕ) (z : ℕ) :=
  pack ((List.finRange r.length).filter fun i => !z.testBit i.val && (r.get i &&& z != 0))

theorem must_bits (h : Loss r l t i z) (j : Fin r.length)
    (bit : (must r z).testBit j.val = true) : t.testBit j.val = true := by
  simp [must,reads] at bit
  obtain ⟨out,ne⟩ := bit
  have pos : 0 < intoM r z j := by
    apply List.countP_pos_iff.mpr
    by_contra empty
    apply ne
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases ha : a < r.length
    · have h0 : (r.get j &&& z).testBit a ≠ true :=
        fun atA => empty ⟨⟨a,ha⟩,by simp,atA⟩
      exact (Bool.eq_false_iff.mpr h0).trans (by simp)
    · have eq := Nat.testBit_lt_two_pow
        (h.bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : r.length ≤ a)))
      simp [Nat.testBit_and,eq]
  have stable := h.stable j out
  split at stable
  · assumption
  · omega

private theorem pack_bound {d} (js : List (Fin d)) : pack js < 2^d := by
  induction js with
  | nil => exact Nat.two_pow_pos _
  | cons j _ ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) j.isLt) ih

def limit (r : List ℕ) (t : ℕ) : ℕ :=
  if r.length = 8 then 15 else if r.length = 9 then 13 else if t = 0 then 10 else 9

def priced (r : List ℕ) (a t : ℕ) : Bool :=
  decide (r.length + count r t ≤ count r a + limit r t)


private theorem cheap (h : Row r l t) (p : Loss r l t i z) :
    priced r l (must r z) := by
  have le := mono (must_bits p)
  have hn : t = 0 → must r z = 0 := by
    intro ht
    have eq : sub (must r z) t := sub_of_bits (pack_bound _) (must_bits p)
    symm; simpa [sub,ht] using eq
  have mx : limit r t ≤ limit r (must r z) := by
    by_cases ht : t = 0
    · rw [hn ht,ht]
    · unfold limit; split_ifs <;> omega
  have hp : r.length + num r t ≤ num r l + limit r t := h.price
  simp only [priced,count_eq,decide_eq_true_eq]; omega

def charge (r : List ℕ) (z : ℕ) := 120 + 2*r.length + 16*count r z
def room (r : List ℕ) (l z : ℕ) := 212 + 2*count r l + fastEdges r z z

def possible (r : List ℕ) (l z : ℕ) :=
  priced r l (must r z) && decide (charge r z ≤ room r l z)

def pool (r : List ℕ) :=
  (losses r).filter fun z => possible r z z

def options (r : List ℕ) (l : ℕ) :=
  (pool r).filter fun z => sub l z && possible r l z

theorem loss_checked (len : r.length ≤ 10) (h : Row r l t) (p : Loss r l t i z) :
    z ∈ options r l ∧ charge r z + 2*num r (z &&& t) ≤ room r l z := by
  have price := cheap h p
  have lt := mono p.lights
  have bill : charge r z + 2*num r (z &&& t) ≤ room r l z := by
    simpa only [charge,room,count_eq,fastEdges_eq] using p.bill
  have room_le : room r l z ≤ room r z z := by simp only [room,count_eq]; omega
  have cheapZ : priced r z (must r z) := by
    simp only [priced,count_eq,decide_eq_true_eq] at price ⊢
    omega
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨loss_mem len p,?_⟩,?_⟩,bill⟩
  · simp only [possible,cheapZ,Bool.true_and,decide_eq_true_eq]
    omega
  · simp only [possible,price,sub_of_bits h.light p.lights,Bool.true_and,decide_eq_true_eq]
    omega

end Erdos151.GeneralLower.Order27.Link93

namespace Erdos151.GeneralLower.Order27.Link93

open Erdos151.Order67.PathRank

/-
A blocked position must admit a loss. Choose one such position as a pivot,
then try only light masks contained in a corresponding loss. For each light
mask, filter out incompatible losses before enumerating the disjoint ten masks.
The supplied cuts only guide the search. Missing cuts weaken the filter.
-/

variable {r : List ℕ} {l t z : ℕ} {i : Fin r.length}

def demand (r : List ℕ) (cs : List (ℕ × ℕ)) (l : ℕ) :=
  (List.finRange r.length).filter fun i => blocked r cs i || !canKeep r l i

def pivot (r : List ℕ) (cs : List (ℕ × ℕ)) :=
  cs.head?.bind fun pair =>
    if h : pair.1 < r.length then
      let i : Fin r.length := ⟨pair.1,h⟩
      if blocked r cs i then some i else none
    else none

private theorem pivot_ok (cs : List (ℕ × ℕ)) (hp : pivot r cs = some i) :
    blocked r cs i = true := by
  unfold pivot at hp
  cases cs with
  | nil => contradiction
  | cons p ps =>
    simp only [List.head?_cons,Option.bind_some] at hp
    split at hp
    · split at hp
      · cases Option.some.inj hp; assumption
      · contradiction
    · contradiction

def lightChoices (r : List ℕ) (cs : List (ℕ × ℕ)) :=
  match pivot r cs with
  | none => submasks r.length (full r)
  | some v =>
    ((atPivot r v).filter fun z => possible r z z).flatMap (submasks r.length)

private theorem forced (cs : List (ℕ × ℕ)) (h : Row r l t)
    (hi : blocked r cs i = true ∨ canKeep r l i = false) : ∃ z, Loss r l t i z := by
  rcases h.response i with ⟨z,hz⟩|ok
  · obtain ⟨hb,hk⟩ := keep_ok cs hz
    simp [hb,hk] at hi
  · exact ok

theorem lightChoices_ok (cs : List (ℕ × ℕ)) (len : r.length ≤ 10) (h : Row r l t) :
    l ∈ lightChoices r cs := by
  unfold lightChoices
  split
  · exact mem_submasks h.light fun j _ => by simp [full]
  · rename_i v hp
    obtain ⟨z,hz⟩ := forced cs h (Or.inl (pivot_ok cs hp))
    have hzP := (List.mem_filter.mp (loss_checked len h hz).1).1
    exact List.mem_flatMap.mpr ⟨z,List.mem_filter.mpr ⟨atPivot_ok len hz,(List.mem_filter.mp hzP).2⟩,mem_submasks h.light hz.lights⟩

def target (r : List ℕ) (l t : ℕ) :=
  let u := fastEdges r (full r) (full r)
  let n := nine r l t
  if r.length = 8 then decide (u + 54 ≤ 2 * fastEdges r n t + 15 * fastEdges r t t)
  else if r.length = 9 then decide (u + 2 * fastEdges r l t ≤ 12 + 4 * count r t)
  else decide (u + 4 * count r n + 15 * fastEdges r l t ≤ 80)

private theorem target_ok (h : target r l t) : Goal r l t := by
  unfold target at h
  unfold Goal
  simp only [count_eq,fastEdges_eq] at h
  split_ifs at * <;> exact of_decide_eq_true h

/-- A bit in position t denotes an assignment of ten labels. -/
def paymentWord (r : List ℕ) (l z : ℕ) :=
  needs r.length (must r z) &&&
    fits r.length z ((room r l z - charge r z) / 2)

def tenWord (r : List ℕ) (cs : List (ℕ × ℕ)) (l : ℕ) :=
  let ds := demand r cs l
  let zs := options r l
  if ds.all (fun v => zs.any (fun z => z.testBit v.val)) then
    fits r.length l 0 &&&
    fits r.length (full r) (count r l + limit r 1 - r.length) &&&
    Witness16.meet r.length ds fun v =>
      Witness16.join zs fun z => if z.testBit v.val then paymentWord r l z else 0
  else 0

private theorem ten_ok (cs : List (ℕ × ℕ)) (len : r.length ≤ 10) (h : Row r l t) :
    (tenWord r cs l).testBit t = true := by
  have witness : ∀ i ∈ demand r cs l, ∃ z ∈ options r l,
      z.testBit i.val = true ∧ (paymentWord r l z).testBit t = true := by
    intro i hi
    obtain ⟨z,hz⟩ := forced cs h (i := i) (by simpa [demand] using hi)
    obtain ⟨ok,le⟩ := loss_checked len h hz
    refine ⟨z,ok,hz.here,?_⟩
    rw [paymentWord,Nat.testBit_and,needs_ok h.ten (must_bits hz),Bool.true_and]
    apply fits_ok h.ten
    change num r (z &&& t) ≤ _
    omega
  have base : (demand r cs l).all (fun v => (options r l).any
      (fun z => z.testBit v.val)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨z,hz,here,_⟩ := witness i hi
    exact List.any_eq_true.mpr ⟨z,hz,here⟩
  simp only [tenWord,base,if_true,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨fits_ok h.ten ?_,fits_ok h.ten ?_⟩,(Witness16.mem_meet h.ten).mpr ?_⟩
  · apply Nat.le_zero.mpr
    apply List.countP_eq_zero.mpr
    intro i _ hi
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    exact Bool.noConfusion ((h.dis i hi.1).symm.trans hi.2)
  · rw [count_eq]
    by_cases ht : t = 0
    · simp [ht,bits]
    · have mx : r.length + num r t ≤ num r l + limit r 1 := by
        simpa [limit,ht] using h.price
      have le : bits r.length (full r &&& t) ≤ num r t :=
        List.countP_mono_left fun i _ h0 => by
          rw [Nat.testBit_and,Bool.and_eq_true] at h0; exact h0.2
      omega
  · intro i hi
    obtain ⟨z,hz,here,p⟩ := witness i hi
    exact Witness16.mem_join.mpr ⟨z,hz,by rw [if_pos here]; exact p⟩

def verify (r : List ℕ) (cs : List (ℕ × ℕ)) :=
  decide (r.length ≤ 10) && (lightChoices r cs).all fun l =>
    (unpackWord r.length (tenWord r cs l)).all (target r l)

theorem verify_valid {cs : List (ℕ × ℕ)} (hv : verify r cs = true) : Valid r := by
  intro l t h
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  exact target_ok (hv.2 l (lightChoices_ok cs hv.1 h) t (unpackWord_ok h.ten (ten_ok cs hv.1 h)))

end Erdos151.GeneralLower.Order27.Link93
