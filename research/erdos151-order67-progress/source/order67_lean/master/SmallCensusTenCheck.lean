import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import order67_lean.lowerdensity.Links

/-! Decision-tree checker for the ten-link catalogue. Adjacency bits
occupy a 10 by 10 square, ordered by the upper triangle. Relabellings
act on rows and columns by the same permutation. -/
namespace Erdos151.Order67.Master.TenTree
open LowerDensity.Ten (Case cases10)

abbrev I := Fin 10

def gather (f : I → Nat) : Nat :=
  (f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4) ||| (f 5 ||| f 6 ||| f 7 ||| f 8 ||| f 9)

def row : Nat := gather fun i => 2^(10*i.val)
def ones : Nat := 1023
def grid : Nat := 2^100-1
def loops := gather fun i => 2^(11*i.val)
def upper := gather fun i => ((ones ^^^ (2^(i.val+1)-1)) <<< (10*i.val))

def src (w : Nat) (i : I) : I := ⟨(w >>> (4*i.val)) % 16 % 10, Nat.mod_lt _ (by decide)⟩

def pack (c : Case) : Nat :=
  gather fun i => ((c.rows[i.val]?.getD 0 &&& ones) <<< (10*i.val))

noncomputable def atlas :=
  cases10.foldr (fun c n => pack c ||| (n <<< 100)) 0

def atRow (a k : Nat) := (a >>> (100*k)) &&& grid

def shuffle (x w : Nat) : Nat :=
  let a := gather fun i => ((x >>> (10*(src w i).val)) &&& ones) <<< (10*i.val)
  gather fun j => ((a >>> (src w j).val) &&& row) <<< j.val

def pair (x : Nat) (i j : I) := x.testBit (10*i.val+j.val)
def put (x : Nat) (i j : I) := x ||| 2^(10*i.val+j.val) ||| 2^(10*j.val+i.val)
def full (p : Nat) := gather (fun i => 2^(src p i).val) == ones
def cut (s : Nat) := gather fun i => (if s.testBit i.val then s else s ^^^ ones) <<< (10*i.val)

inductive Plan where
  | fork (i j : I) (left right : Plan)
  | reject (w : Nat)
  | triangle (i j k : I)
  | near (s : Nat) (a b : I)
  | tiny (i : I)
  | profile (p k : Nat)

def test (a y n : Nat) : Plan → Bool
  | .fork i j l r => test a (put y i j) n l && test a y (put n i j) r
  | .reject w =>
      full w && decide (((n &&& upper) ^^^ upper) < (shuffle y w &&& upper))
  | .triangle i j k => pair y i j && pair y i k && pair y j k
  | .near s i j => (put n i j &&& cut s) == cut s
  | .tiny i => decide (((List.finRange 10).filter fun j => !(pair n i j)).length < 2)
  | .profile p k => full p && decide (k < 882) &&
      ((y ||| n) &&& grid) == grid && shuffle y p == atRow a k

lemma compose {a y n : Nat} {i j : I} {l r : Plan}
    (x : test a (put y i j) n l = true) (z : test a y (put n i j) r = true) :
    test a y n (.fork i j l r) = true := by rw [test,x,z]; rfl

end Erdos151.Order67.Master.TenTree
