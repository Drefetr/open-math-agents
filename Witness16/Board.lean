import Witness16.Words

/-!
A link is encoded by a list of adjacency masks. We store an edge once,
at the ordered pair of its two slots. An edge colouring of the link
blocks a spoke pattern exactly when some edge matches both spokes.
-/
namespace Erdos151.Witness16

abbrev Site (r : List Nat) := Fin r.length
abbrev Cell (n : Nat) := Fin n × Fin n
abbrev Table (n : Nat) := List (Cell n)

def board (r : List Nat) : Table r.length :=
  (List.finRange r.length).flatMap fun i =>
    ((List.finRange r.length).filter fun j =>
      decide (i < j) && (r.get i).testBit j.val).map fun j => (i,j)

theorem in_board {r : List Nat} {i j : Site r} :
    (i,j) ∈ board r ↔ i < j ∧ (r.get i).testBit j.val = true := by
  simp [board,List.mem_flatMap,List.mem_finRange]

def neighbours (r : List Nat) (i j : Site r) : List (Site r) :=
  (List.finRange r.length).filter fun h => h != j && (r.get i).testBit h.val

theorem in_neighbours {r : List Nat} {i j h : Site r} :
    h ∈ neighbours r i j ↔ h ≠ j ∧ (r.get i).testBit h.val = true := by
  simp [neighbours,List.mem_finRange]

variable {n : Nat}

def rim (r : List Nat) (i j : Site r) : Table r.length :=
  (board r).filter fun e => e.1 != i && e.1 != j && e.2 != i && e.2 != j

def readBit (s : Nat) (x : Fin n) := s.testBit x.val

def conflict (E : Table n) (s : Nat) : Nat :=
  join E.zipIdx fun (e,i) =>
    let b := readBit s e.1
    if b = readBit s e.2 then colour E.length i b else 0

theorem mem_conflict (E : Table n) (c : Cell n → Bool) (s : Nat) :
    (conflict E s).testBit (encode c E) = true ↔
    ∃ e ∈ E, readBit s e.1 = c e ∧ c e = readBit s e.2 := by
  rw [conflict,mem_join]
  constructor
  · rintro ⟨⟨e,i⟩,hi,h⟩
    obtain ⟨_,lt,eq⟩ := List.mem_zipIdx hi
    simp only [Nat.zero_add,Nat.sub_zero] at lt eq
    dsimp only at h
    split at h
    next same =>
      rw [mem_colour lt (encode_lt ..),encode_at c E i lt,← eq] at h
      exact ⟨e,eq.symm ▸ List.getElem_mem lt,h.symm,h.trans same⟩
    next => simp at h
  · rintro ⟨e,he,l,r⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨(E[i],i),?_,?_⟩
    · have h : i < E.zipIdx.length := by simpa
      simpa only [List.getElem_zipIdx,Nat.zero_add] using List.getElem_mem h
    · dsimp only
      rw [if_pos (l.trans r),mem_colour hi (encode_lt ..),encode_at c E i hi,l]

def blocked (E : Table n) : Nat :=
  meet E.length (List.range (2^n)) (conflict E)

theorem mem_blocked (E : Table n) (c : Cell n → Bool)
    (hc : ∀ s, ∃ e ∈ E, readBit s e.1 = c e ∧ c e = readBit s e.2) :
    (blocked E).testBit (encode c E) = true :=
  (mem_meet (encode_lt c E)).mpr (fun s _ => (mem_conflict E c s).mpr (hc s))

/-- Every permitted ordering of the visible positions is checked. -/
def arrangements {α : Type} [DecidableEq α] (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => (arrangements pool k).flatMap fun xs =>
      ((pool.filter fun t => !(xs.contains t)).map fun t => t::xs)

theorem arrangement_mem {α : Type} [DecidableEq α] {pool L : List α}
    (nd : L.Nodup) (sub : L ⊆ pool) : L ∈ arrangements pool L.length := by
  induction L with
  | nil => simp [arrangements]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    exact List.mem_flatMap.mpr ⟨xs,ih rest (fun _ h => sub (List.mem_cons_of_mem _ h)),
      List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨sub (List.mem_cons_self ..),by simpa⟩,rfl⟩⟩

/-- A family is a list of visible patterns, each of which has some
legal extension to all the remaining spokes with the same exterior. -/
abbrev Family := List Nat

def writeBits (L : List (Fin n)) (x : Nat) :=
  join L.zipIdx fun (v,j) => if x.testBit j then 2^v.val else 0

/-- Guess only the invisible spokes, then check the resulting pattern
and its legality. No completeness of this generator is needed. -/
def legal (E : Table n) (L U : List (Fin n)) (z : Nat) :=
  join (List.range (2^U.length)) fun t =>
    let s := writeBits L z ||| writeBits U t
    if encode (readBit s) L = z then full E.length ^^^ conflict E s else 0

def responses (E : Table n) (L U : List (Fin n)) (F : List Family) :=
  join F fun f => meet E.length f (legal E L U)

theorem realise {E : Table n} {L U : List (Fin n)} {F : List Family}
    (cert : responses E L U F = full E.length) (c : Cell n → Bool) :
    ∃ f ∈ F, ∀ z ∈ f, ∃ s : Nat, encode (readBit s) L = z ∧
      ∀ e ∈ E, ¬(readBit s e.1 = c e ∧ c e = readBit s e.2) := by
  have bit : (full E.length).testBit (encode c E) = true := by
    simp [full,encode_lt]
  have key : (responses E L U F).testBit (encode c E) = true := by rw [cert]; exact bit
  obtain ⟨f,hf,h⟩ := mem_join.mp key
  refine ⟨f,hf,fun z hz => ?_⟩
  obtain ⟨t,_,ok⟩ := mem_join.mp (mem_meet (encode_lt c E) |>.mp h z hz)
  let s := writeBits L z ||| writeBits U t
  change (if encode (readBit s) L = z then full E.length ^^^ conflict E s else 0).testBit _ = true at ok
  split at ok
  next found =>
    refine ⟨s,found,fun e he bad => ?_⟩
    have clash := (mem_conflict E c s).mpr ⟨e,he,bad⟩
    simp [Nat.testBit_xor,bit,clash] at ok
  next => simp at ok

end Erdos151.Witness16
