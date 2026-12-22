import order67_lean.master.LateSaturate
import order67_lean.master.LatePanel
import order67_lean.master.CensusTables

/-! A kernel-checkable certificate for the cap-seven saturated census.

The certificate for the step from order `n` to order `n+1` is a flat token
stream.  Each parent class carries a list of entries; an entry starts with the
neighbourhood mask `S` of the new vertex and continues with the preorder
encoding of the carve tree:

* `0` — the branch is legitimately skipped;
* `1 + 16*(i*16+j)` — a saturation failure at the non-edge `(i,j)`;
* `2 + 16*m` — a cap failure witnessed by the triangle-free eight-set `m`;
* `3 + 16*r`, `p0`, `p1`, `p2` — a leaf that embeds into child `r`;
* `4 + 16*(a*256+b*16+c)` — a branch on the triangle `(a,b,c)`.

All graph states are packed with sixteen bits per row and fourteen rows.
Tokens are packed twenty bits each, sixty-four tokens per chunk. -/

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

/-- Width of one packed matrix: fourteen rows of sixteen bits. -/
def W : Nat := 224

/-- Row `i` of a packed matrix. -/
def rw (g i : Nat) : Nat := (g >>> (16 * i)) &&& 65535

/-- Adjacency inside a packed matrix. -/
def ad (g i j : Nat) : Bool := ((g >>> (16 * i + j)) &&& 1) == 1

/-- Population count of the low fourteen bits. -/
def popOf (m : Nat) : Nat :=
  ((m >>> 0) &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) +
  ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1) +
  ((m >>> 9) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1) +
  ((m >>> 12) &&& 1) + ((m >>> 13) &&& 1)

/-- The `k`-th unit bit. -/
def bitOf (k : Nat) : Nat := 1 <<< k

/-- Row `i` of the child graph obtained from `g` by adding the new vertex `n`
with neighbourhood `S`. -/
def crow (n S bitn g i : Nat) : Nat :=
  if i = n then S else rw g i ||| (if ((S >>> i) &&& 1) == 1 then bitn else 0)

/-- Adjacency in the child graph. -/
def cadj (n S bitn g i j : Nat) : Bool :=
  if i = n then (if j = n then false else ((S >>> j) &&& 1) == 1)
  else if j = n then ((S >>> i) &&& 1) == 1
  else ad g i j

/-- Does the vertex set `m` of the child contain an edge? -/
def hasEdgeAux (n S bitn g m : Nat) : Nat → Bool
  | 0 => false
  | t + 1 =>
      if ((m >>> t) &&& 1) == 1 && (m &&& crow n S bitn g t) != 0 then true
      else hasEdgeAux n S bitn g m t

def hasEdgeC (n S bitn g m : Nat) : Bool := hasEdgeAux n S bitn g m (n + 1)

/-- Is the vertex set `m` triangle-free in the child graph? -/
def triFreeAux (n S bitn g m : Nat) : Nat → Bool
  | 0 => true
  | t + 1 =>
      if ((m >>> t) &&& 1) == 1 then
        if hasEdgeC n S bitn g (m &&& crow n S bitn g t) then false
        else triFreeAux n S bitn g m t
      else triFreeAux n S bitn g m t

def triFreeC (n S bitn g m : Nat) : Bool := triFreeAux n S bitn g m (n + 1)

/-- Is `S` triangle-free inside the packed graph `g`? -/
def triFreeG (n g S : Nat) : Bool := triFreeC n 0 (2 ^ n) g S

/-- Saturation failure witness. -/
def satCheck (n S bitn g i j : Nat) : Bool :=
  decide (i < j) && decide (j <= n) && !(cadj n S bitn g i j) &&
    !hasEdgeC n S bitn g (crow n S bitn g i &&& crow n S bitn g j)

/-- Cap failure witness. -/
def capCheck (n S bitn g m : Nat) : Bool :=
  decide (popOf m = 8) && decide (m < 2 ^ (n + 1)) && triFreeC n S bitn g m

/-- The triangle `(a,b,c)` lies inside `S` and inside `g`. -/
def triCheck (n S g a b c : Nat) : Bool :=
  decide (a < b) && decide (b < c) && decide (c < n) &&
  ((S >>> a) &&& 1) == 1 && ((S >>> b) &&& 1) == 1 && ((S >>> c) &&& 1) == 1 &&
  ad g a b && ad g b c && ad g c a

def delEdge (g u w : Nat) : Nat := g ^^^ ((2 ^ (16 * u + w)) ||| (2 ^ (16 * w + u)))
def addKeep (k u w : Nat) : Nat := k ||| ((2 ^ (16 * u + w)) ||| (2 ^ (16 * w + u)))
def keepHas (k u w : Nat) : Bool := ((k >>> (16 * u + w)) &&& 1) == 1

/-- Is it legitimate not to explore the branch deleting `(u,w)`?  The passed
graph already has `(u,w)` deleted and the decoder works on the old graph without
the new vertex, so the child degree is one more. -/
def skipOK (n d g keep u w : Nat) : Bool :=
  keepHas keep u w || decide (popOf (rw g u) + 2 <= d) ||
    decide (popOf (rw g w) + 2 <= d)

/-- Image of a mask under the permutation encoded by `perm`. -/
def imgAux (perm m : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if ((m >>> t) &&& 1) == 1 then bitOf ((perm >>> (4 * t)) &&& 15) ||| imgAux perm m t
             else imgAux perm m t

def img (perm m : Nat) : Nat := imgAux perm m 16

def embStep (im tr : Nat) : Bool := (im &&& (16383 ^^^ tr)) == 0

/-- Every row of the child embeds into the relabelled target. -/
def embAux (n S bitn t g perm : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
      embStep (img perm (crow n S bitn g i)) (rw t ((perm >>> (4 * i)) &&& 15)) &&
        embAux n S bitn t g perm i

/-- The permutation is a bijection of `0..n`. -/
def permAux (n perm : Nat) : Nat → Nat → Bool
  | 0, acc => acc == bitOf (n + 1) - 1
  | i + 1, acc => permAux n perm i (acc ||| bitOf ((perm >>> (4 * i)) &&& 15))

/-- Four-bit permutation value. -/
def permVal (perm i : Nat) : Nat := (perm >>> (4 * i)) &&& 15

/-- Explicit finite check that the packed nibbles form a permutation of `0..n`. -/
def permGood (n perm : Nat) : Bool :=
  let N := n + 1
  (List.range N).all (fun i =>
    let vi := permVal perm i
    decide (vi < N) &&
    (List.range N).all (fun j =>
      (vi == permVal perm j) == (i == j))) &&
  (List.range N).all (fun j =>
    (List.range N).any (fun i => permVal perm i == j))

/-- A leaf embedding the child into child number `r`. -/
def goodCheck (n S bitn : Nat) (children : List Nat) (g r p0 p1 p2 : Nat) : Bool :=
  let perm := p0 + p1 * 1048576 + p2 * 1099511627776
  decide (r < children.length) && triFreeG n g S &&
    embAux n S bitn (children.getD r 0) g perm (n + 1) &&
    permGood n perm

/-- Cursor into the chunked token stream. -/
structure Cursor where
  cur : Nat
  left : Nat
  rem : Nat
  chunks : List Nat

/-- Read one token and advance the cursor. -/
def nextTok (c : Cursor) : Nat × Cursor :=
  if c.left = 0 then
    match c.chunks with
    | chunk :: rest =>
        let l := if c.rem < 64 then c.rem else 64
        (chunk &&& 1048575,
          { cur := chunk >>> 20, left := l - 1, rem := c.rem - 1, chunks := rest })
    | [] => (0, c)
  else
    (c.cur &&& 1048575,
      { cur := c.cur >>> 20, left := c.left - 1, rem := c.rem - 1, chunks := c.chunks })

/-- Walk one tree in preorder.  `pe` is the pending edge that may be skipped. -/
def walk (n S bitn d : Nat) (children : List Nat) :
    Nat → Cursor → Nat → Nat → Nat → Bool × Cursor
  | 0, st, _, _, _ => (false, st)
  | fuel + 1, st, g, keep, pe =>
      let (t, st1) := nextTok st
      if t = 0 then
        if pe = 0 then (false, st1)
        else (skipOK n d g keep ((pe - 1) / 16) ((pe - 1) % 16), st1)
      else if t % 16 = 1 then
        (satCheck n S bitn g ((t / 16) / 16) ((t / 16) % 16), st1)
      else if t % 16 = 2 then
        (capCheck n S bitn g (t / 16), st1)
      else if t % 16 = 3 then
        let (p0, st2) := nextTok st1
        let (p1, st3) := nextTok st2
        let (p2, st4) := nextTok st3
        (goodCheck n S bitn children g (t / 16) p0 p1 p2, st4)
      else if t % 16 = 4 then
        let a := t / 4096
        let b := (t / 256) % 16
        let c := (t / 16) % 16
        if triCheck n S g a b c then
          let (b0, st0) := walk n S bitn d children fuel st1
            (delEdge g a b) keep (a * 16 + b + 1)
          if b0 then
            let (b1, st1') := walk n S bitn d children fuel st0
              (delEdge g b c) (addKeep keep a b) (b * 16 + c + 1)
            if b1 then
              walk n S bitn d children fuel st1'
                (delEdge g c a) (addKeep (addKeep keep a b) b c) (c * 16 + a + 1)
            else (false, st1')
          else (false, st0)
        else (false, st1)
      else (false, st1)

/-- Bitset over all masks `m < 2^14`. -/
def fullMask : Nat := 2 ^ 16384 - 1

/-- Does the edge `(a,b)` of `P` have both endpoints in `N_P(u)`? -/
def seeStep (P u a b : Nat) : Bool :=
  ad P a b && ((rw P u >>> a) &&& 1) == 1 && ((rw P u >>> b) &&& 1) == 1

/-- Bitset of masks containing both endpoints of an edge of `P` seen by `u`. -/
def seeAux (P u a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
      if seeStep P u a b then bitSet a &&& bitSet b ||| seeAux P u a b
      else seeAux P u a b

def seeAux2 (P u n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => seeAux P u a n ||| seeAux2 P u n a

/-- Masks `S` such that every vertex outside `S` sees an edge of `P[S]`. -/
def filtAux (n P : Nat) : Nat -> Nat
  | 0 => fullMask
  | u + 1 => filtAux n P u &&& (bitSet u ||| seeAux2 P u n n)

def filtBits (n P : Nat) : Nat := filtAux n P n

/-- Masks `S` such that every degree-seven vertex of `S` sees an edge of `P[S]`. -/
def filt3Aux (n P : Nat) : Nat -> Nat
  | 0 => fullMask
  | u + 1 =>
      if popOf (rw P u) >= 7 then filt3Aux n P u &&& ((fullMask ^^^ bitSet u) ||| seeAux2 P u n n)
      else filt3Aux n P u

def filt3Bits (n P : Nat) : Nat := filt3Aux n P n

/-- Minimum degree of the packed matrix `P`. -/
def deltaAux (n P : Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | u + 1, acc => deltaAux n P u (if popOf (rw P u) < acc then popOf (rw P u) else acc)

def deltaOf (n P : Nat) : Nat := deltaAux n P n 99

/-- Masks containing every minimum-degree vertex. -/
def bottomAux (n P delta : Nat) : Nat -> Nat
  | 0 => fullMask
  | u + 1 =>
      if popOf (rw P u) = delta then bottomAux n P delta u &&& bitSet u
      else bottomAux n P delta u

/-- The admissible neighbourhood masks for the parent `P`. -/
def needAux (n P delta : Nat) : Nat -> Nat
  | 0 => 0
  | d + 1 =>
      if decide (2 <= d + 1) && decide (d + 1 <= 7) && decide (d + 1 <= delta + 1) &&
         decide (2 * (n - (d + 1)) <= 5 * (d + 1)) then
        needAux n P delta d |||
          (candSet (d + 1) &&& filtBits n P &&& filt3Bits n P &&& (2 ^ (2 ^ n) - 1) &&&
            (if d + 1 = delta + 1 then bottomAux n P delta n else fullMask))
      else needAux n P delta d

def needBits (n P : Nat) : Nat := needAux n P (deltaOf n P) 8

/-- Walk every entry of one parent certificate, collecting the masks. -/
def entriesAux (n : Nat) (children : List Nat) (P : Nat) :
    Nat -> Cursor -> Nat -> Prod Bool (Prod Cursor Nat)
  | 0, st, acc => (false, st, acc)
  | fuel + 1, st, acc =>
      if st.rem = 0 then
        if acc = needBits n P then (true, st, acc) else (false, st, acc)
      else
        let (S, st1) := nextTok st
        let (b, st2) := walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0
        if b then entriesAux n children P fuel st2 (acc ||| (2 ^ S))
        else (false, st2, acc)

def entries (n : Nat) (children : List Nat) (chunks : List Nat) (cnt : Nat) (P : Nat) : Bool :=
  (entriesAux n children P 1000000 { cur := 0, left := 0, rem := cnt, chunks := chunks } 0).1

/-- Check the whole certificate of one level. -/
def checkLevelAux (n : Nat) (children : List Nat) :
    List Nat -> List (Prod (List Nat) Nat) -> Bool
  | [], [] => true
  | P :: ps, (chunks, cnt) :: cs =>
      entries n children chunks cnt P && checkLevelAux n children ps cs
  | _, _ => false

def checkLevel (n : Nat) (parents children : List Nat)
    (certs : List (Prod (List Nat) Nat)) : Bool :=
  checkLevelAux n children parents certs

end Erdos151.Order67.Master.Region14
