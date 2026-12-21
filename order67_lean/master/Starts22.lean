import order67_lean.master.Start20

/-! Nine-link deletion with a mask of possible tens. In addition to a touching
light, a one-exception split of the remaining link can force the centre out of
a critical failure. A separate predicate handles any additional proved starts. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank
open private fast from order67_lean.pathrank.SeedSlack

abbrev Special := (g : Group) → Nat → Nat → Fin g.rows.length → Bool

def Sound (special : Special) {Q : Host} {x : V} {g : Group} {m : Nat}
    (a : Chart Q x g m) (t : Nat) : Prop :=
  ∀ i, special g m t i = true → ∀ H : Host, Sub H (minus Q (a.f i)) →
    Failure.Critical H (prescribed Q x (a.f i)) → ¬ support H x

def step (g : Group) (t z : Nat) (j : Fin g.rows.length) : Nat :=
  if z.testBit j.val then z else
    if 1 + (t.testBit j.val).toNat ≤ fast 9 (g.rows.get j &&& z)
    then z ||| (2 ^ j.val) else z

def close (g : Group) (t z : Nat) : Nat → Bool
  | 0 => z == 511
  | n+1 =>
    if z == 511 then true else
      let r := (List.finRange g.rows.length).foldl (step g t) z
      if r == z then false else close g t r n

def same (g : Group) (i j : Fin g.rows.length) (word : Nat) : Nat :=
  let side := if word.testBit j.val then word else (511 ^^^ word)
  (g.rows.get j &&& (511 ^^^ (2 ^ i.val))) &&& side

/-- Low nine bits give the bipartition. High bits name the exceptional edge
by its two endpoints. Zero denotes an absent witness. -/
def weak (g : Group) (i : Fin g.rows.length) (word : Nat) : Bool :=
  word != 0 && (List.finRange g.rows.length).all (fun j =>
    decide (j = i) || (let r := same g i j word
    r == 0 || (List.finRange g.rows.length).all (fun k =>
      !(r.testBit k.val) || ((2^j.val) ||| (2^k.val)) == (word >>> 9))))

/-- Suggested split words for the seven relevant nine-links. Each proposed
word is checked by `weak` before it can force a deletion. -/
def word (g : Group) (i : Fin g.rows.length) : Nat :=
  let words : List Nat :=
    if g.rows == [92, 224, 385, 161, 161, 282, 259, 30, 100] then
      [133344, 147548, 33505, 0, 0, 66652, 147486, 0, 33310] else
    if g.rows == [84, 224, 385, 160, 161, 282, 259, 30, 100] then
      [133344, 147548, 8928, 0, 67812, 66652, 147486, 8804, 33310] else
    if g.rows == [92, 224, 385, 33, 161, 282, 259, 22, 100] then
      [133344, 147548, 33505, 0, 0, 66652, 147486, 0, 33310] else
    if g.rows == [92, 224, 385, 33, 33, 282, 259, 6, 100] then
      [66660, 147548, 33505, 0, 0, 66652, 147486, 0, 33310] else
    if g.rows == [88, 448, 224, 385, 161, 276, 7, 30, 42] then
      [147486, 0, 0, 0, 0, 33310, 147486, 0, 33310] else
    if g.rows == [88, 320, 224, 385, 161, 276, 7, 28, 42] then
      [147486, 0, 135331, 34979, 0, 33310, 147486, 0, 33310] else
    if g.rows == [88, 320, 224, 385, 33, 276, 7, 12, 42] then
      [147486, 0, 4651, 18471, 0, 4623, 147486, 0, 33310] else
    []
  words[i.val]?.getD 0

def special : Special := fun g m t i =>
  m == 481 && !(t.testBit 7) && decide (1 ≤ i.val) && decide (i.val ≤ 4) &&
  g.rows == [88,448,224,385,161,276,7,30,42]

def start (g : Group) (m t : Nat) (i : Fin g.rows.length) : Bool :=
  let lights := 511 ^^^ m
  (decide (1 ≤ fast 9 (g.rows.get i &&& lights)) || weak g i (word g i) || special g m t i) &&
    close g t (lights ||| (2 ^ i.val)) 9

end Erdos151.Order67.Master.NineStart
