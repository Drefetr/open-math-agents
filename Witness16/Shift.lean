import Witness16.Pairs

/-!
Recolour a pair of light vertices in a link. All incident link edges
are changed together. Clearing their bits gives the common address
of the block. A right shift tests a particular replacement at that
address. Intersect the tests for a family and take the union over
all possible families, then put back the original bits.
-/
namespace Erdos151.Witness16

variable {n : Nat}

/-- Each affected cell has one assigned bit position. -/
abbrev Patch (n : Nat) := Cell n → Option Nat

def freeze (P : Patch n) (c : Cell n → Bool) (e : Cell n) :=
  if (P e).isSome then false else c e

def paint (P : Patch n) (z : Nat) (e : Cell n) :=
  match P e with
  | some i => z.testBit i
  | none => false

def agrees (P : Patch n) (E : Table n) (c d : Cell n → Bool) (z : Nat) : Prop :=
  ∀ e ∈ E, d e = (if (P e).isSome then paint P z e else c e)

theorem address {P : Patch n} {E : Table n} {c d : Cell n → Bool} {z : Nat}
    (h : agrees P E c d z) :
    encode d E = encode (freeze P c) E + encode (paint P z) E := by
  apply encode_split
  intro e he
  rw [h e he]
  cases ep : P e <;> simp [freeze,paint,ep]

def blank (P : Patch n) (E : Table n) :=
  meet E.length E.zipIdx fun (e,i) =>
    if (P e).isSome then colour E.length i false else full E.length

theorem blank_ok (P : Patch n) (E : Table n) (c : Cell n → Bool) :
    (blank P E).testBit (encode (freeze P c) E) = true := by
  apply (mem_meet (encode_lt ..)).mpr
  rintro ⟨e,i⟩ hi
  obtain ⟨_,lt,eq⟩ := List.mem_zipIdx hi
  simp only [Nat.zero_add,Nat.sub_zero] at lt eq
  dsimp only
  split
  next some =>
    rw [mem_colour lt (encode_lt ..),encode_at (freeze P c) E i lt,← eq,freeze,if_pos some]
  next => simp [full,encode_lt]

def block (E : Table n) (P : Patch n) (O : List Nat) (a c S : Nat) :=
  blank P E &&& join O fun m =>
    meet E.length (decode a c m) fun z => S >>> encode (paint P z) E

def shift (E : Table n) (P : Patch n) (O : List Nat) (a c S : Nat) :=
  let base := block E P O a c S
  S &&& join (List.range (2^(1+a+c))) fun z => base <<< encode (paint P z) E

/-- S can be any superset of the actual words. There is no need for the
reply family to include the initial colouring itself. -/
theorem shift_ok {E : Table n} {P : Patch n} {O : List Nat} {a c S : Nat}
    {f : Cell n → Bool} (prior : S.testBit (encode f E) = true)
    (old : ∃ z < 2^(1+a+c), agrees P E f f z)
    (new : ∃ m ∈ O, ∀ z ∈ decode a c m,
      ∃ d, agrees P E f d z ∧ S.testBit (encode d E) = true) :
    (shift E P O a c S).testBit (encode f E) = true := by
  let b := encode (freeze P f) E
  have base : (block E P O a c S).testBit b = true := by
    obtain ⟨m,hm,H⟩ := new
    rw [block,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨blank_ok ..,mem_join.mpr ⟨m,hm,(mem_meet (encode_lt ..)).mpr ?_⟩⟩
    intro z hz
    obtain ⟨d,e,h⟩ := H z hz
    rw [Nat.testBit_shiftRight,Nat.add_comm,← address e]
    exact h
  obtain ⟨z,lt,agree⟩ := old
  dsimp only [shift]
  rw [Nat.testBit_and,prior,Bool.true_and]
  refine mem_join.mpr ⟨z,List.mem_range.mpr lt,?_⟩
  rw [Nat.testBit_shiftLeft,address agree,decide_eq_true (Nat.le_add_left ..),
    Nat.add_sub_cancel,Bool.true_and]
  exact base

variable {r : List Nat}

/-- Bit zero gives the common edge. The following two groups are
ordered as in the actual centre's link. -/
def patch (r : List Nat) (x y : Site r) : Patch r.length := fun e =>
  let A := neighbours r x y
  let C := neighbours r y x
  let left (t : Site r) := if t = y then some 0 else some (1+A.idxOf t)
  let right (t : Site r) := some (1+A.length+C.idxOf t)
  if e.1 = x then left e.2 else if e.2 = x then left e.1
  else if e.1 = y then right e.2 else if e.2 = y then right e.1
  else none

def play (O : Options) (r : List Nat) (S : Nat) (p : Cell r.length) :=
  let a := (neighbours r p.1 p.2).length
  let c := (neighbours r p.2 p.1).length
  shift (board r) (patch r p.1 p.2) (O a c) a c S

def allowed (r : List Nat) (p : Cell r.length) :=
  let a := (neighbours r p.1 p.2).length
  let c := (neighbours r p.2 p.1).length
  (r.get p.1).testBit p.2.val && decide ((a,c) ∈ [(1,2),(2,2),(2,3)])

def wins (O : Options) (r : List Nat) (plan : List (Cell r.length)) :=
  plan.all (allowed r) && (plan.foldl (play O r) (blocked (board r)) == 0)

end Erdos151.Witness16
