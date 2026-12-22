import order67_lean.r13survival.Light
import order67_lean.r13survival.Numbering

/-! The light-diamond test, adapted from Order67G11CoreDiamond.lean and
its Check, Bits, Mask, Ports, Frame, Assign and Colour modules at
1a9cb153674c52b2dcffd1f548fa3be8e15a7915. This version uses the Init-only
witness graph. The certificate is parametric.

The centre states use five bits and the leaf states use four bits.
The candidate sets are tested against every exterior colouring by
packing up to 512 colourings in one natural number. The graph side
fixes just one exterior colouring and selects compatible spoke choices.
The tests on those sets belong to Instance. The check of a chart
at each degree-eight vertex is the separate Coverage premise.
No generated table or enumeration is trusted. -/

namespace Erdos151.Order67.R13.Diamond
open Reduction Exterior41
open scoped Classical
set_option exponentiation.threshold 1024

def pairs (m : Nat) := (List.finRange m).flatMap fun j =>
  ((List.finRange m).filter (fun i => decide (i < j))).map fun i => (i,j)

def deg (A : Fin 8 → Fin 8 → Bool) (i : Fin 8) := ((List.finRange 8).filter (A i)).length

abbrev I := Fin 8
abbrev Rel := I → I → Bool
abbrev Pin := I × Nat
abbrev Edge := I × I

def anyBits {α : Type} (L : List α) (f : α → Nat) :=
  L.foldr (fun x a => f x ||| a) 0

def allBits {α : Type} (L : List α) (f : α → Nat) (full : Nat) :=
  L.foldr (fun x a => f x &&& a) full

def pack (L : List Nat) (f : Nat → Bool) :=
  anyBits L fun i => if f i then 2^i else 0

def full := 2^512-1

/-- Bit t of stripe i records the colour of exterior edge i in assignment t. -/
def bankOK (bank : List Nat) := (List.range 9).all fun i =>
  (List.range 512).all fun t => (bank[i]?.getD 0).testBit t == t.testBit i

def allowed (bank : List Nat) (E : List Edge) (s : Nat) :=
  allBits E.zipIdx (fun e =>
    let u := s.testBit e.1.1.val
    let v := s.testBit e.1.2.val
    let b := bank[e.2]?.getD 0
    if u != v then full else if u then full ^^^ b else b) full

def subword (P : List Pin) (s : Nat) :=
  anyBits P fun p => if s.testBit p.1.val then 2^p.2 else 0

def extEdges (A : Rel) (B : List I) :=
  (pairs 8).filter (fun p => !(B.contains p.1) && !(B.contains p.2) && A p.1 p.2)

def words (B : List I) := (List.range 256).filter (fun s => B.all fun i => !(s.testBit i.val))

def make (bank : List Nat) (E : List Edge) (B : List I) :=
  (words B).map (fun s => (s,allowed bank E s))

def available (input : List (Nat × Nat)) (P : List Pin) (r : Nat) :=
  let mask := anyBits P (fun p => 2^p.2)
  let data := input.map fun p => (subword P p.1,p.2)
  (List.range r).map fun a => anyBits data fun t =>
    if (a &&& mask) == t.1 then t.2 else 0

def covered (catalogue : List (List Nat)) (avail : List Nat) :=
  anyBits catalogue (fun row => allBits row (fun i => avail[i]?.getD 0) full) == full

def ports (A : Rel) (B : List I) (i : I) := (List.finRange 8).filter
  fun j => !(B.contains j) && A i j

def choices (L : List I) := if L.isEmpty then [0] else L

def pins (L : List I) (a : I) (k : Nat) :=
  L.map fun x => (x, if x == a then k else k+1)

def shape (bank : List Nat) (catalogue : List (List Nat)) (A : Rel)
    (B : List I) (P : List Pin) (x y : I) (k r : Nat) :=
  let E := extEdges A B
  let input := make bank E B
  let L := ports A B x
  let R := ports A B y
  decide (E.length ≤ 9) &&
    (choices L).all fun a => (choices R).all fun b =>
      covered catalogue (available input (P ++ pins L a k ++ pins R b (k+2)) r)

def entry (bank : List Nat) (X Z : List (List Nat)) (A : Rel) (i j : I) :=
  !(A i j) || decide (4 ≤ deg A i) || decide (4 ≤ deg A j) ||
    (shape bank Z A [i,j] [] i j 0 16 &&
    (List.finRange 8).all (fun k =>
      j == k || !(A i k) || decide (4 ≤ deg A k) ||
        shape bank X A [i,j,k] ((ports A [i,j,k] i).map (fun t => (t,0))) j k 1 32))

def localOK (bank : List Nat) (X Z : List (List Nat)) (A : Rel) :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => entry bank X Z A i j

def bit (a i : Nat) := a.testBit i
def ok (x y z : Bool) := x != y || y != z
def colors := [false,true]

/-- A leaf can choose colours p and q for the two edges to the centres. -/
def joins (t u v i j : Nat) (p q r : Bool) :=
  ok p q r &&
    ok p (bit t 0) (bit u i) && ok p (bit t 1) (bit u (i+1)) &&
    ok q (bit t 2) (bit v j) && ok q (bit t 3) (bit v (j+1))

def leafCode (a b k : Nat) (r : Bool) :=
  ((a >>> k) % 4) + 4*((b >>> k) % 4) + 16*r.toNat

def covers (row : List Nat) (mask : Nat) :=
  (List.range 4).all fun a => (List.range 4).all fun b => colors.all fun r =>
    mask.testBit (a + 4*b + 16*r.toNat) ||
      row.any (fun t => colors.any fun p => colors.any fun q => joins t a b 0 0 p q r)

def leafOK (Z : List (List Nat)) (F : List Nat) :=
  Z.all fun row => F.any (covers row)

def B (F : List Nat) (i : Nat) := F[i]?.getD 0

def wins (F : List Nat) (a b i j : Nat) (r : Bool) :=
  ok r (bit a 0) (bit b 0) && !((B F i).testBit (leafCode a b 1 r)) &&
    !((B F j).testBit (leafCode a b 3 r))

def row (F : List Nat) (a : Nat) :=
  pack (List.range 3200) fun z =>
    colors.any fun r => wins F a (z/100) (z%100/10) (z%10) r

def line (rows : List Nat) (X : List (List Nat)) (L : List Nat) :=
  let m := anyBits L (fun a => rows[a]?.getD 0)
  X.all fun R => (anyBits R (fun b => m >>> (100*b)) &&& (2^100-1)) == (2^100-1)

def centerOK (X : List (List Nat)) (F : List Nat) :=
  let rows := (List.range 32).map (row F)
  decide (F.length ≤ 10) &&
    (X.all fun L => L.all fun b => decide (b < 32)) &&
    (X.all fun L => line rows X L)

/- Negative checks on incomplete candidates and out-of-range words. -/
example : bankOK [] = false ∧ leafOK [[]] [0] = false ∧
    centerOK [[32]] [] = false := by decide +kernel

/-- Read a successful bit from a packed disjunction. -/
theorem at_any {α : Type} (L : List α) (f : α → Nat) (t : Nat) :
    (anyBits L f).testBit t = true ↔ ∃ x ∈ L, (f x).testBit t = true := by
  induction L with
  | nil => simp [anyBits]
  | cons x L ih =>
    change (f x ||| anyBits L f).testBit t = true ↔ _
    simp [Nat.testBit_or,ih]

theorem at_all {α : Type} (L : List α) (f : α → Nat) (t : Nat) (h : t < 512) :
    (allBits L f full).testBit t = true ↔ ∀ x ∈ L, (f x).testBit t = true := by
  induction L with
  | nil =>
    change (2^512-1 : Nat).testBit t = true ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp [h]
  | cons x L ih =>
    change (f x &&& allBits L f full).testBit t = true ↔ _
    simp [Nat.testBit_and,ih]

theorem at_pack (L : List Nat) (f : Nat → Bool) (t : Nat) :
    (pack L f).testBit t = true ↔ t ∈ L ∧ f t = true := by
  rw [pack,at_any]
  constructor
  · rintro ⟨x,hx,ok⟩
    split at ok
    next a =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at ok
      exact ok ▸ And.intro hx a
    next => simp at ok
  · rintro ⟨hx,u⟩
    exact ⟨t,hx,by simp [u]⟩

theorem unpack (K : List Nat) (f : Nat → Nat) (i t : Nat)
    (hit : ((K.map f)[i]?.getD 0).testBit t = true) : i < K.length ∧ (f (K[i]?.getD 0)).testBit t = true := by
  by_cases h : i < K.length
  · simpa [h,List.getElem?_eq_getElem h] using hit
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hit

theorem unpack_range (r : Nat) (f : Nat → Nat) (i t : Nat)
    (hit : (((List.range r).map f)[i]?.getD 0).testBit t = true) :
    i < r ∧ (f i).testBit t = true := by
  obtain ⟨h,y⟩ := unpack _ _ _ _ hit
  refine ⟨by simpa using h,?_⟩
  simpa [List.getElem?_eq_getElem h] using y

theorem at_center {X : List (List Nat)} {F A D : List Nat}
    (valid : centerOK X F = true) (a : A ∈ X) (d : D ∈ X)
    (i j : Nat) (hi : i < F.length) (hj : j < F.length) :
    ∃ u ∈ A, ∃ v ∈ D, ∃ r, wins F u v i j r = true := by
  simp only [centerOK,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small := valid.1.1
  have t := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp valid.2 A a) D d)
  let pos := 10*i+j
  have lt : pos < 100 := by unfold pos; omega
  have hit := congrArg (fun x : Nat => x.testBit pos) t
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,lt,decide_true,Bool.and_true] at hit
  obtain ⟨v,hv,w⟩ := (at_any _ _ _).mp hit
  rw [Nat.testBit_shiftRight] at w
  obtain ⟨u,hu,z⟩ := (at_any _ _ _).mp w
  obtain ⟨_,q⟩ := unpack_range 32 (row F) u _ z
  obtain ⟨_,q⟩ := (at_pack _ _ _).mp q
  obtain ⟨r,_,e⟩ := List.any_eq_true.mp q
  refine ⟨u,hu,v,hv,r,?_⟩
  rw [show (100*v+pos)/100 = v by omega,
      show (100*v+pos)%100/10 = i by unfold pos; omega,
      show (100*v+pos)%10 = j by unfold pos; omega] at e
  exact e

theorem at_leaf {Z : List (List Nat)} {F L : List Nat}
    (valid : leafOK Z F = true) (h : L ∈ Z) :
    ∃ i < F.length, ∀ u v k r, (B F i).testBit (leafCode u v k r) = false →
      ∃ t ∈ L, ∃ p q, joins t u v k k p q r = true := by
  obtain ⟨m,hm,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid L h)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,hi,?_⟩
  intro u v k r miss
  let x := (u >>> k) % 4
  let y := (v >>> k) % 4
  have hx := List.mem_range.mpr (show x < 4 from Nat.mod_lt _ (by decide))
  have hy := List.mem_range.mpr (show y < 4 from Nat.mod_lt _ (by decide))
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy)
    r (by cases r <;> simp [colors])
  change (B F i).testBit (x+4*y+16*r.toNat) = false at miss
  rw [B,List.getElem?_eq_getElem hi,Option.getD_some] at miss
  rw [miss,Bool.false_or] at e
  obtain ⟨t,ht,g⟩ := List.any_eq_true.mp e
  obtain ⟨p,_,g⟩ := List.any_eq_true.mp g
  obtain ⟨q,_,g⟩ := List.any_eq_true.mp g
  refine ⟨t,ht,p,q,?_⟩
  have take (a j : Nat) (small : j < 2) : bit ((a >>> k) % 4) j = bit a (k+j) := by
    change ((_ >>> _) % 2^2 : Nat).testBit j = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,Nat.testBit_shiftRight]
    rfl
  simpa only [joins,x,y,Nat.zero_add,take u 0 (by decide),take u 1 (by decide),
    take v 0 (by decide),take v 1 (by decide),Nat.add_zero] using g

theorem combine {X Z : List (List Nat)} {F A D L M : List Nat}
    (valid : centerOK X F = true) (leaf : leafOK Z F = true)
    (ha : A ∈ X) (hd : D ∈ X) (hl : L ∈ Z) (hm : M ∈ Z) :
    ∃ u ∈ A, ∃ v ∈ D, ∃ t ∈ L, ∃ s ∈ M, ∃ r p q a b, ok r (bit u 0) (bit v 0) = true ∧
      joins t u v 1 1 p q r = true ∧ joins s u v 3 3 a b r = true := by
  obtain ⟨i,hi,fi⟩ := at_leaf leaf hl
  obtain ⟨j,hj,fj⟩ := at_leaf leaf hm
  obtain ⟨u,hu,v,hv,r,e⟩ := at_center valid ha hd i j hi hj
  simp only [wins,Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨t,ht,p,q,g⟩ := fi u v 1 r e.1.2
  obtain ⟨s,hs,a,b,h⟩ := fj u v 3 r e.2
  exact ⟨u,hu,v,hv,t,ht,s,hs,r,p,q,a,b,e.1.1,g,h⟩

set_option maxHeartbeats 120000

theorem okSwap {a b c : Bool} (h : ok a b c = true) : ok b a c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

private theorem edge_ok {p q : Bool} {b t : Nat} (ht : full.testBit t = true)
    (hi : (if p != q then full else if p then full ^^^ b else b).testBit t = true) :
    ok p q (b.testBit t) = true := by
  cases p <;> cases q <;> cases e : b.testBit t <;>
    simp [ok,Nat.testBit_xor,ht,e] at hi ⊢

/-- Select the stripe position for one fixed colouring. -/
theorem exterior {bank : List Nat} (hbank : bankOK bank = true)
    (E : List Edge) (size : E.length ≤ 9) (c : I → I → Bool) :
    ∃ t < 512, ∀ s, (allowed bank E s).testBit t = true →
      ∀ i j, (i,j) ∈ E → ok (bit s i.val) (bit s j.val) (c i j) = true := by
  let c' (k : Nat) := match E[k]? with
    | some (i,j) => c i j
    | none => false
  let t := pack (List.range 9) c' &&& 511
  have ht : t < 512 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 511 < 512)
  refine ⟨t,ht,?_⟩
  intro s hs i j he
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp he
  have mem : ((i,j),k) ∈ E.zipIdx := by
    refine List.mem_iff_getElem.mpr ⟨k,by simpa using hk,?_⟩
    rw [List.getElem_zipIdx,eq,Nat.zero_add]
  have lk := Nat.lt_of_lt_of_le hk size
  have atT : t.testBit k = c i j := by
    apply Bool.eq_iff_iff.mpr
    unfold t
    change (_ &&& (2^9-1) : Nat).testBit k = true ↔ _
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lk,Bool.and_true,at_pack]
    simp [lk,c',List.getElem?_eq_getElem hk,eq]
  have flag := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hbank k (List.mem_range.mpr lk)) t (List.mem_range.mpr ht))
  unfold allowed at hs
  have good := (at_all _ _ t ht).mp hs ((i,j),k) mem
  have all : full.testBit t = true := by
    change (2^512-1 : Nat).testBit t = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true ht]
  change (if s.testBit i.val != s.testBit j.val then full else
    if s.testBit i.val then full ^^^ bank[k]?.getD 0 else bank[k]?.getD 0).testBit t = true at good
  rw [atT] at flag
  rw [← flag]
  exact edge_ok all good

def Unique (P : List Pin) := ∀ i j k, (i,k) ∈ P → (j,k) ∈ P → i = j

theorem realize {P : List Pin} (unique : Unique P) {s a : Nat}
    (eq : (a &&& anyBits P (fun p => 2^p.2)) = subword P s)
    (i k) (h : (i,k) ∈ P) : bit s i.val = bit a k := by
  have active : (anyBits P (fun p => 2^p.2)).testBit k = true :=
    (at_any _ _ k).mpr ⟨(i,k),h,by simp⟩
  have hit := congrArg (fun x : Nat => x.testBit k) eq
  rw [Nat.testBit_and,active,Bool.and_true] at hit
  apply Bool.eq_iff_iff.mpr
  unfold bit
  rw [hit,subword,at_any]
  constructor
  · intro u
    exact ⟨(i,k),h,by simp [u]⟩
  · rintro ⟨⟨j,l⟩,hj,w⟩
    change (if s.testBit j.val then 2^l else 0 : Nat).testBit k = true at w
    split at w
    next e =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
      subst l
      exact (unique i j k h hj).symm ▸ e
    next => simp at w

def Achieves (A : Rel) (B : List I) (P : List Pin) (c : I → I → Bool) (u : Nat) :=
  ∃ s : Nat, (∀ i j, i ∉ B → j ∉ B → A i j = true →
    ok (bit s i.val) (bit s j.val) (c i j) = true) ∧
    ∀ i k, (i,k) ∈ P → bit s i.val = bit u k

theorem at_covered {bank : List Nat} (hbank : bankOK bank = true)
    {A : Rel} {B : List I} {P : List Pin} (unique : Unique P)
    (c : I → I → Bool) (sym : ∀ i j, c i j = c j i)
    (irr : ∀ i, A i i = false) (comm : ∀ i j, A i j = A j i)
    {Z : List (List Nat)} {r : Nat} (size : (extEdges A B).length ≤ 9)
    (hc : covered Z (available (make bank (extEdges A B) B) P r) = true) :
    ∃ L ∈ Z, ∀ u ∈ L, Achieves A B P c u := by
  obtain ⟨t,ht,get⟩ := exterior hbank _ size c
  unfold covered at hc
  have hit := congrArg (fun x : Nat => x.testBit t) (beq_iff_eq.mp hc)
  have all : full.testBit t = true := by
    change (2^512-1 : Nat).testBit t = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true ht]
  rw [all] at hit
  obtain ⟨L,hL,z⟩ := (at_any _ _ _).mp hit
  refine ⟨L,hL,?_⟩
  intro u hu
  have p := (at_all _ _ t ht).mp z u hu
  unfold available at p
  obtain ⟨_,k⟩ := unpack_range r _ u t p
  obtain ⟨w,hw,k⟩ := (at_any _ _ _).mp k
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hd
  split at k
  next ok' =>
    refine ⟨s,?_,realize unique (beq_iff_eq.mp ok')⟩
    have ordered (i j : I) (hi : i ∉ B) (hj : j ∉ B) (e : A i j = true) (lt : i < j) :
        ok (bit s i.val) (bit s j.val) (c i j) = true := by
      apply get s k i j
      refine List.mem_filter.mpr ⟨?_,by simp [hi,hj,e]⟩
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
        List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true lt⟩,rfl⟩⟩
    intro i j hi hj e
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact ordered i j hi hj e lt
    · exact (Bool.false_ne_true ((irr j).symm.trans ((Fin.ext eq : i = j) ▸ e))).elim
    · have h := ordered j i hj hi ((comm j i).trans e) gt
      rw [sym i j]
      exact okSwap h
  next => simp at k

variable {Q : Host} {x y z w : V} {O : Set67}

/-- Common exterior positions. Both endpoints use the least one first. -/
def common (Q : Host) (O : Set67) (x y : V) : Set67 :=
  fun t => O t ∧ Q.adj x t ∧ Q.adj y t

theorem mem_common {i : V} (oi : O i) (xi : Q.adj x i) (yi : Q.adj y i) :
    common Q O x y i := ⟨oi,xi,yi⟩

theorem common_swap (Q : Host) (O : Set67) (x y : V) :
    common Q O x y = common Q O y x := by
  funext i
  simp [common,and_comm]

def first (S : Set67) (t : V) := ∀ u, S u → t ≤ u

noncomputable def slot (S : Set67) (t : V) : Nat := if first S t then 0 else 1

def Tracks (S : Set67) (f : V → Bool) (k a : Nat) :=
  ∀ t, S t → f t = bit a (k + slot S t)

def Fan (Q : Host) (O : Set67) (x : V) (c : Paint) (f : V → Bool) :=
  ∀ u v, O u → O v → Q.adj x u → Q.adj x v → Q.adj u v → ok (f u) (f v) (c u v) = true

structure Chart (Q : Host) (x : V) where
  f : I → V
  adj : ∀ i, Q.adj x (f i)
  onto : ∀ v, Q.adj x v → ∃ i, f i = v
  inj : ∀ {i j}, f i = f j → i = j
  R : Rel
  edges : ∀ {i j}, R i j = true ↔ Q.adj (f i) (f j)

/-- A bare link isomorphism already fixes all common degrees. -/
theorem Chart.degree_eq (ch : Chart Q x) (i : I) :
    deg ch.R i = count (fun z => Q.adj x z ∧ Q.adj (ch.f i) z) := by
  let L := (List.finRange 8).filter (ch.R i)
  let P := fun z => Q.adj x z ∧ Q.adj (ch.f i) z
  let T := (List.finRange 67).filter (fun z => decide (P z))
  have nd : L.Nodup := (List.nodup_finRange 8).sublist List.filter_sublist
  have nt : T.Nodup := (List.nodup_finRange 67).sublist List.filter_sublist
  have perm : (L.map ch.f).Perm T := by
    apply (List.perm_ext_iff_of_nodup (show (L.map ch.f).Nodup from
      nd.map ch.f (fun _ _ ne h => ne (ch.inj h))) nt).mpr
    intro z
    have t : z ∈ T ↔ P z := by simp [T,List.mem_finRange]
    rw [t,List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨ch.adj j,ch.edges.mp (List.mem_filter.mp hj).2⟩
    · rintro ⟨a,b⟩
      obtain ⟨j,rfl⟩ := ch.onto z a
      exact ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,ch.edges.mpr b⟩,rfl⟩
  have := perm.length_eq
  rw [List.length_map] at this
  change L.length = count P
  rw [this]
  unfold T count
  congr 2
  funext z
  simp

open Chart (R)

def Exterior (ch : Chart Q x) (D : List I) (O : Set67) :=
  ∀ i, i ∉ D ↔ O (ch.f i)

theorem at_R {ch : Chart Q x} {i j} : R ch i j = true ↔ Q.adj (ch.f i) (ch.f j) := ch.edges

theorem port_mem {A : Rel} {D : List I} {i j} :
    j ∈ ports A D i ↔ j ∉ D ∧ A i j = true := by
  simp [ports]

noncomputable def size (L : List I) := count (fun i => i ∈ L)

theorem port_count {A : Rel} {D : List I} {i j : I}
    (small : deg A i ≤ 3) (hj : j ∈ D) (ij : A i j = true) :
    size (ports A D i) ≤ 2 ∧
      ∀ k ∈ D, j ≠ k → A i k = true → size (ports A D i) ≤ 1 := by
  let S := fun t => t ∈ ports A D i
  let T := fun t => A i t = true
  have ct : count T = deg A i := by simp [count,deg,T]
  have sub (t) (ht : S t) : T t := (port_mem.mp ht).2
  have out (k) (hk : k ∈ D) : ¬ S k := fun h => (port_mem.mp h).1 hk
  have lt := count_lt sub (show T j from ij) (out j hj)
  change count S ≤ 2 ∧ ∀ k ∈ D, j ≠ k → A i k = true → count S ≤ 1
  refine ⟨by omega,?_⟩
  intro k hk ne e
  have both := count_disjoint_le (U := T) (S := S) (T := fun t => t = j ∨ t = k)
    sub (by rintro t (rfl|rfl) <;> assumption)
    (by rintro t h (rfl|rfl); exact out _ hj h; exact out _ hk h)
  have two := count_lt (S := fun t => t = j) (T := fun t => t = j ∨ t = k)
    (fun _ h => .inl h) (.inr rfl : k = j ∨ k = k) (Ne.symm ne)
  rw [count_singleton] at two
  omega

theorem port_image {ch : Chart Q x} {D : List I} (ext : Exterior ch D O) (i) (t : V) :
    common Q O x (ch.f i) t ↔ ∃ j ∈ ports (R ch) D i, ch.f j = t := by
  constructor
  · rintro ⟨u,v,w⟩
    obtain ⟨j,rfl⟩ := ch.onto t v
    exact ⟨j,port_mem.mpr ⟨(ext j).mpr u,ch.edges.mpr w⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨u,v⟩ := port_mem.mp hj
    exact ⟨(ext j).mp u,ch.adj j,ch.edges.mp v⟩

theorem pin_choice {ch : Chart Q x} {D : List I} (ext : Exterior ch D O) (i k) :
    let S := common Q O x (ch.f i)
    let L := ports (R ch) D i
    ∃ a ∈ choices L, ∀ j ∈ L, (j,k + slot S (ch.f j)) ∈ pins L a k := by
  intro S L
  by_cases h : L = []
  · simp [h,choices]
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil L h
  obtain ⟨a,ha,least⟩ := minimise (fun z => (ch.f z).val) (fun z => z ∈ L) j hj
  refine ⟨a,by simpa [choices,h] using ha,?_⟩
  intro l hl
  apply List.mem_map.mpr
  refine ⟨l,hl,?_⟩
  have first_iff : first S (ch.f l) ↔ l = a := by
    constructor
    · intro fst
      have le := fst _ ((port_image ext i _).mpr ⟨a,ha,rfl⟩)
      exact ch.inj (Fin.ext (Nat.le_antisymm le (Nat.le_of_not_gt (least l hl))))
    · rintro rfl t ht
      obtain ⟨b,hb,rfl⟩ := (port_image ext i t).mp ht
      exact Nat.le_of_not_gt (least b hb)
  simp only [slot,first_iff,beq_iff_eq]
  split <;> simp_all only [Nat.add_zero]

theorem pin_info {L : List I} {a i : I} {k u : Nat}
    (h : (i,u) ∈ pins L a k) : i ∈ L ∧ u = if i == a then k else k+1 := by
  obtain ⟨j,hj,e⟩ := List.mem_map.mp h
  cases e
  exact ⟨hj,rfl⟩

theorem pin_unique {L : List I} (le : size L ≤ 2) {a} (ha : a ∈ choices L)
    (k : Nat) : Unique (pins L a k) := by
  intro i j u hi hj
  obtain ⟨li,ei⟩ := pin_info hi
  obtain ⟨lj,ej⟩ := pin_info hj
  have aL : a ∈ L := by
    have ne : L ≠ [] := by intro h; simp [h] at li
    simpa [choices,ne] using ha

  apply Classical.byContradiction
  intro ne
  have ia : i ≠ a := by intro e; subst i; simp [Ne.symm ne] at ei ej; omega
  have ja : j ≠ a := by intro e; subst j; simp [ne] at ei ej; omega
  have one := count_lt (S := fun t => t = i) (T := fun t => t = i ∨ t = j)
    (fun _ h => .inl h) (.inr rfl : j = i ∨ j = j) (Ne.symm ne)
  rw [count_singleton] at one
  have sub : ∀ t, t = i ∨ t = j → t ∈ L := by rintro t (rfl|rfl) <;> assumption
  have extra := count_lt sub aL (fun h => h.elim (Ne.symm ia) (Ne.symm ja))
  change count (Membership.mem L) ≤ 2 at le
  omega

theorem pin_range {L : List I} {a i : I} {k u : Nat}
    (h : (i,u) ∈ pins L a k) : k ≤ u ∧ u < k+2 := by
  rw [(pin_info h).2]
  split <;> omega

theorem unique_join {P Q : List Pin} (p : Unique P) (q : Unique Q)
    (sep : ∀ i j k, (i,k) ∈ P → (j,k) ∈ Q → False) : Unique (P ++ Q) := by
  intro i j k hi hj
  rcases List.mem_append.mp hi with u|u <;> rcases List.mem_append.mp hj with v|v
  · exact p _ _ _ u v
  · exact (sep _ _ _ u v).elim
  · exact (sep _ _ _ v u).elim
  · exact q _ _ _ u v

theorem unique_zero {L : List I} (le : size L ≤ 1) :
    Unique (L.map (fun t => (t,0))) := by
  intro i j k hi hj
  obtain ⟨u,hu,h⟩ := List.mem_map.mp hi
  obtain ⟨v,hv,g⟩ := List.mem_map.mp hj
  cases h
  cases g

  apply Classical.byContradiction
  intro ne
  have lt := count_lt (S := fun t => t = i) (T := fun t => t ∈ L)
    (fun _ e => e.symm ▸ hu) hv (Ne.symm ne)
  rw [count_singleton] at lt
  unfold size at le
  omega

noncomputable def pick (ch : Chart Q x) (v : V) : I :=
  if h : Q.adj x v then Classical.choose (ch.onto v h) else 0

theorem chosen (ch : Chart Q x) (i : I) : pick ch (ch.f i) = i := by
  unfold pick
  rw [dif_pos (ch.adj i)]
  exact ch.inj (Classical.choose_spec (ch.onto _ (ch.adj i)))

/-- Obtain realizable states in an actual link. Pin positions in
the two distinct blocks are synchronized by exterior vertex order. -/
theorem actual_shape {bank : List Nat} (hbank : bankOK bank = true)
    {A : List (List Nat)} {D : List I} {P : List Pin} {i j : I} {k r : Nat}
    {ch : Chart Q x} (ext : Exterior ch D O)
    (pi : Unique P) (bound : ∀ u t, (u,t) ∈ P → t < k)
    (li : size (ports (R ch) D i) ≤ 2)
    (lj : size (ports (R ch) D j) ≤ 2)
    (c : V → V → Bool) (sym : ∀ u v, c u v = c v u)
    (good : shape bank A (R ch) D P i j k r = true) :
    ∃ L ∈ A, ∀ a ∈ L, ∃ f, Fan Q O x c f ∧
      (∀ t m, (t,m) ∈ P → f (ch.f t) = bit a m) ∧
      Tracks (common Q O x (ch.f i)) f k a ∧ Tracks (common Q O x (ch.f j)) f (k+2) a := by
  let I := ports (R ch) D i
  let J := ports (R ch) D j
  obtain ⟨s,hs,fs⟩ := pin_choice ext i k
  obtain ⟨t,ht,ft⟩ := pin_choice ext j (k+2)
  let U := P ++ pins I s k ++ pins J t (k+2)
  have uniq : Unique U := by
    apply unique_join (unique_join pi (pin_unique li hs k) ?_) (pin_unique lj ht (k+2))
    · intro u v m h g
      have e := pin_range g
      rcases List.mem_append.mp h with h|h
      · have := bound u m h; omega
      · have := pin_range h; omega
    · intro u v m h g
      have := bound u m h
      have := pin_range g
      omega
  have ok := Bool.and_eq_true_iff.mp good
  have recov := List.all_eq_true.mp (List.all_eq_true.mp ok.2 s hs) t ht
  have irr (i) : R ch i i = false := Bool.eq_false_iff.mpr
    (fun e => Q.loopless _ (ch.edges.mp e))
  have comm (i j) : R ch i j = R ch j i := Bool.eq_iff_iff.mpr
    ⟨fun e => ch.edges.mpr (Q.symm (ch.edges.mp e)),fun e => ch.edges.mpr (Q.symm (ch.edges.mp e))⟩
  obtain ⟨L,hL,get⟩ := at_covered (A := R ch) (B := D) (r := r) (Z := A)
    hbank uniq (fun u v => c (ch.f u) (ch.f v)) (fun _ _ => sym _ _) irr comm
    (of_decide_eq_true ok.1) recov
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨m,on,atPin⟩ := get a ha
  let f (v) := bit m (pick ch v).val
  have value (u) : f (ch.f u) = bit m u.val := by
    simp [f,chosen ch u]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro u v ou ov xu xv uv
    obtain ⟨b,rfl⟩ := ch.onto u xu
    obtain ⟨d,rfl⟩ := ch.onto v xv
    rw [value,value]
    exact on b d ((ext b).mpr ou) ((ext d).mpr ov) (ch.edges.mpr uv)
  · intro b u pin
    exact (value b).trans (atPin b u (List.mem_append_left _ (List.mem_append_left _ pin)))

  · intro v hv
    obtain ⟨b,hb,rfl⟩ := (port_image ext i v).mp hv
    exact (value b).trans (atPin _ _ (List.mem_append_left _ (List.mem_append_right _ (fs b hb))))
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := (port_image ext j v).mp hv
    exact (value b).trans (atPin _ _ (List.mem_append_right _ (ft b hb)))

private theorem adj_ne {i j : V} (e : Q.adj i j) : i ≠ j := fun h => Q.loopless _ (h ▸ e)

theorem okCycle {a b c : Bool} (h : ok a b c = true) : ok c a b = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem okTail {a b c : Bool} (h : ok a b c = true) : ok a c b = true := by
  exact okSwap (okCycle h)

def Partial (Q : Host) (O : V → Prop) (c : V → V → Bool) :=
  (∀ u v, c u v = c v u) ∧
  ∀ u v w, O u → O v → O w → Q.adj u v → Q.adj v w → Q.adj w u →
    ok (c u v) (c v w) (c w u) = true

def grow (x : V) (O : V → Prop) (v) := v = x ∨ O v

def add (x : V) (f : V → Bool) (c : V → V → Bool) (a b : V) :=
  if a = x then f b else if b = x then f a else c a b

def put (x : V) (p : Bool) (f : V → Bool) (u : V) :=
  if u = x then p else f u

def Pair (Q : Host) (O : V → Prop) (x y : V)
    (f g : V → Bool) (r : Bool) :=
  ∀ t, O t → Q.adj x t → Q.adj y t → ok r (f t) (g t) = true

variable {c : V → V → Bool} {f g : V → Bool} {p q r : Bool}

theorem growPartial (good : Partial Q O c) (fan : Fan Q O x c f) :
    Partial Q (grow x O) (add x f c) := by
  have sym (a b) : add x f c a b = add x f c b a := by
    by_cases e : a = x <;> by_cases d : b = x <;> simp [add,e,d,good.1 a b]
  refine ⟨sym,?_⟩
  have front {u v} (ou : grow x O u) (ov : grow x O v) (xu : Q.adj x u)
      (uv : Q.adj u v) (vx : Q.adj v x) :
      ok (add x f c x u) (add x f c u v) (add x f c v x) = true := by
    have h := fan u v (ou.resolve_left (adj_ne xu).symm) (ov.resolve_left (adj_ne vx)) xu (Q.symm vx) uv
    simpa [add,(adj_ne xu).symm,adj_ne vx] using okTail h
  intro u v w ou ov ow uv vw wu
  by_cases ux : u = x
  · subst u; exact front ov ow uv vw wu
  by_cases vx : v = x
  · subst v; exact okCycle (front ow ou vw wu uv)
  by_cases wx : w = x
  · subst w; exact okCycle (okCycle (front ou ov wu uv vw))
  simpa [add,ux,vx,wx] using good.2 u v w (ou.resolve_left ux) (ov.resolve_left vx)
    (ow.resolve_left wx) uv vw wu

theorem growFan (fan : Fan Q O y c g) (pair : Pair Q O x y f g r) :
    Fan Q (grow x O) y (add x f c) (put x r g) := by
  intro u v ou ov yu yv uv
  by_cases ux : u = x
  · subst u
    simpa [add,put,(adj_ne uv).symm] using okTail (pair v (ov.resolve_left (adj_ne uv).symm) uv yv)
  by_cases vx : v = x
  · subst v
    simpa [add,put,ux] using okSwap (okTail (pair u (ou.resolve_left ux) (Q.symm uv) yu))
  simpa [add,put,ux,vx] using fan u v (ou.resolve_left ux) (ov.resolve_left vx) yu yv uv

theorem growPair (pair : Pair Q O y z f g r) (triangle : ok r p q = true) :
    Pair Q (grow x O) y z (put x p f) (put x q g) r := by
  intro u ou yu zu
  by_cases ux : u = x
  · simp [put,ux,triangle]
  simpa [put,ux] using pair u (ou.resolve_left ux) yu zu

theorem skipFan (fan : Fan Q O w c g) (miss : ¬Q.adj z w) :
    Fan Q (grow z O) w (add z f c) g := by
  intro u v ou ov wu wv uv
  have uz : u ≠ z := fun e => miss (e ▸ (Q.symm wu))
  have vz : v ≠ z := fun e => miss (e ▸ (Q.symm wv))
  simpa [add,uz,vz] using fan u v (ou.resolve_left uz) (ov.resolve_left vz) wu wv uv

theorem applyPair {u v i j : Nat}
    (tt : Tracks (common Q O x y) g i u) (tx : Tracks (common Q O y x) f j v)
    (lo : ok p (bit u i) (bit v j) = true)
    (hi : ok p (bit u (i+1)) (bit v (j+1)) = true) : Pair Q O y x f g p := by
  intro t ot yt xt
  have a := tt t ⟨ot,xt,yt⟩
  have b := tx t ⟨ot,yt,xt⟩
  rw [common_swap Q O y x] at b
  rw [a,b]
  unfold slot
  split
  · exact okTail lo
  · exact okTail hi

/-- Add x and y first, then both nonadjacent leaves, using one
colouring throughout. -/
theorem assemble {h k : V → Bool} {a b : Bool}
    (good : Partial Q O c) (xf : Fan Q O x c f) (yg : Fan Q O y c g)
    (zh : Fan Q O z c h) (wk : Fan Q O w c k)
    (xy : Pair Q O x y f g r)
    (xz : Pair Q O x z f h p) (yz : Pair Q O y z g h q) (triz : ok p q r = true)
    (xw : Pair Q O x w f k a) (yw : Pair Q O y w g k b) (triw : ok a b r = true)
    (miss : ¬Q.adj z w) :
    ∃ co, Partial Q (grow w (grow z (grow y (grow x O)))) co := by
  have xy' := growPartial (growPartial good xf) (growFan yg xy)
  have z' := growFan (growFan zh xz) (growPair yz (okCycle (okCycle triz)))
  have w' := growFan (growFan wk xw) (growPair yw (okCycle (okCycle triw)))
  exact ⟨_,growPartial (growPartial xy' z') (skipFan w' miss)⟩

/-- Numeric tests are independent of the coverage by checked charts. -/
structure Instance where
  bank : List Nat
  X : List (List Nat)
  Z : List (List Nat)
  F : List Nat
  bankOK' : bankOK bank = true
  centerOK' : centerOK X F = true
  leafOK' : leafOK Z F = true

def Coverage (Q : Host) (d : Instance) : Prop :=
  ∀ x, degree Q x = 8 → ∃ ch : Chart Q x, localOK d.bank d.X d.Z ch.R = true

theorem small_degree (k : K4Free Q) (m : Minimal Q) (ch : Chart Q x)
    (dx : degree Q x = 8) (i : I) (di : degree Q (ch.f i) = 8) : deg ch.R i ≤ 3 :=
  (ch.degree_eq i).symm ▸ light_codegree k m (ch.adj i) dx di

theorem chart_eq (ch : Chart Q x) {i j} : ch.f i = ch.f j ↔ i = j := ⟨ch.inj,congrArg ch.f⟩

theorem checked (d : Instance) (ch : Chart Q x)
    (test : localOK d.bank d.X d.Z ch.R = true) (i j : I)
    (ij : Q.adj (ch.f i) (ch.f j)) (di : deg (R ch) i ≤ 3) (dj : deg (R ch) j ≤ 3) :
    shape d.bank d.Z (R ch) [i,j] [] i j 0 16 = true ∧
      ∀ k : I, j ≠ k → Q.adj (ch.f i) (ch.f k) → deg (R ch) k ≤ 3 →
        shape d.bank d.X (R ch) [i,j,k] ((ports (R ch) [i,j,k] i).map (fun t => (t,0)))
          j k 1 32 = true := by
  have good := test
  have q := List.all_eq_true.mp (List.all_eq_true.mp good i (List.mem_finRange _))
    j (List.mem_finRange _)
  have h := (at_R (ch:=ch)).mpr ij
  simp only [entry,h,Bool.not_true,decide_eq_false (show ¬4 ≤ deg (R ch) i by omega),
    decide_eq_false (show ¬4 ≤ deg (R ch) j by omega),Bool.false_or,Bool.and_eq_true] at q
  refine ⟨q.1,?_⟩
  intro k ne ik dk
  have h' := (at_R (ch:=ch)).mpr ik
  simpa only [show (j == k) = false from beq_eq_false_iff_ne.mpr ne,h',Bool.not_true,
    decide_eq_false (show ¬4 ≤ deg (R ch) k by omega),Bool.false_or] using
    List.all_eq_true.mp q.2 k (List.mem_finRange _)

def CenterRow (Q : Host) (O : V → Prop) (x y z w : V)
    (c : V → V → Bool) (a : Nat) :=
  ∃ f, Fan Q O x c f ∧ (∀ u, common Q O x y u → f u = bit a 0) ∧
    Tracks (common Q O x z) f 1 a ∧ Tracks (common Q O x w) f 3 a

def LeafRow (Q : Host) (O : V → Prop) (z x y : V)
    (c : V → V → Bool) (a : Nat) :=
  ∃ f, Fan Q O z c f ∧ Tracks (common Q O z x) f 0 a ∧ Tracks (common Q O z y) f 2 a

theorem get_center (inst : Instance) (cov : Coverage Q inst) (four : K4Free Q) (m : Minimal Q)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8) (dw : degree Q w = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (xw : Q.adj x w)
    (yz : Q.adj y z) (yw : Q.adj y w) (ne : z ≠ w)
    (ext : ∀ v, Q.adj x v → (O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w))
    (c : V → V → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ inst.X, ∀ a ∈ L, CenterRow Q O x y z w c a := by
  obtain ⟨ch,test⟩ := cov x dx
  obtain ⟨i,rfl⟩ := ch.onto y xy
  obtain ⟨j,rfl⟩ := ch.onto z xz
  obtain ⟨k,rfl⟩ := ch.onto w xw
  have outside : Exterior ch [i,j,k] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [chart_eq ch]
  have di := small_degree four m ch dx i dy
  have dj := small_degree four m ch dx j dz
  have dk := small_degree four m ch dx k dw
  have jk : j ≠ k := ne ∘ congrArg ch.f
  have top := (checked inst ch test i j yz di dj).2 k jk yw dk
  have pi := (port_count (D:=[i,j,k]) di (by simp : j ∈ [i,j,k])
    (ch.edges.mpr yz)).2 k (by simp) jk (ch.edges.mpr yw)
  have pj := (port_count (D:=[i,j,k]) dj (by simp : i ∈ [i,j,k]) (ch.edges.mpr (Q.symm yz))).1
  have pk := (port_count (D:=[i,j,k]) dk (by simp : i ∈ [i,j,k]) (ch.edges.mpr (Q.symm yw))).1
  obtain ⟨L,hL,u⟩ := actual_shape inst.bankOK' outside (unique_zero pi)
    (by intro a t h; obtain ⟨l,_,e⟩ := List.mem_map.mp h; cases e; decide)
    pj pk c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,p,q,r⟩ := u a ha
  refine ⟨f,hf,?_,q,r⟩
  intro v hv
  obtain ⟨l,hl,rfl⟩ := (port_image outside i v).mp hv
  exact p l 0 (List.mem_map.mpr ⟨l,hl,rfl⟩)

theorem get_leaf (inst : Instance) (cov : Coverage Q inst) (four : K4Free Q) (m : Minimal Q)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (yz : Q.adj y z)
    (ext : ∀ v, Q.adj z v → (O v ↔ v ≠ x ∧ v ≠ y))
    (c : V → V → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ inst.Z, ∀ a ∈ L, LeafRow Q O z x y c a := by
  obtain ⟨ch,test⟩ := cov z dz
  obtain ⟨i,rfl⟩ := ch.onto x (Q.symm xz)
  obtain ⟨j,rfl⟩ := ch.onto y (Q.symm yz)
  have outside : Exterior ch [i,j] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [chart_eq ch]
  have di := small_degree four m ch dz i dx
  have dj := small_degree four m ch dz j dy
  have top := (checked inst ch test i j xy di dj).1
  have pi := (port_count (D:=[i,j]) di (by simp : j ∈ [i,j]) (ch.edges.mpr xy)).1
  have pj := (port_count (D:=[i,j]) dj (by simp : i ∈ [i,j]) (ch.edges.mpr (Q.symm xy))).1
  obtain ⟨L,hL,u⟩ := actual_shape inst.bankOK' outside (P:=[]) (by simp [Unique])
    (by simp) pi pj c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,_,q,r⟩ := u a ha
  exact ⟨f,hf,q,r⟩

/-- Four compatible star choices contradict criticality, with the
same initial exterior colouring throughout. -/
theorem impossible (d : Instance) (cov : Coverage Q d) (four : K4Free Q) (m : Minimal Q)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8) (dw : degree Q w = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (xw : Q.adj x w)
    (yz : Q.adj y z) (yw : Q.adj y w) (ne : z ≠ w) : False := by
  let O (v : V) := v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ w
  obtain ⟨c,good⟩ := unrestricted m (Q.symm xy)
  have hc : Partial Q O c := by
    refine ⟨good.1,?_⟩
    intro i j l oi oj ol ij jl li
    have bad := good.2 i j l ⟨ij,oi.1,oj.1⟩ ⟨jl,oj.1,ol.1⟩ ⟨li,ol.1,oi.1⟩
    cases a : c i j <;> cases b : c j l <;> cases r : c l i <;> simp [a,b,r,ok] at bad ⊢
  have miss : ¬ Q.adj z w := fun zw => four x y z w xy xz xw ⟨yz,zw,Q.symm yw⟩
  have ox (v) (h : Q.adj x v) : O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w := by simp [O,(adj_ne h).symm]
  have oy (v) (h : Q.adj y v) : O v ↔ v ≠ x ∧ v ≠ z ∧ v ≠ w := by simp [O,(adj_ne h).symm]
  have oz (v) (h : Q.adj z v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vw : v ≠ w := fun e => miss (e ▸ h)
    simp [O,(adj_ne h).symm,vw]
  have ow (v) (h : Q.adj w v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vz : v ≠ z := fun e => miss (e ▸ Q.symm h)
    simp [O,(adj_ne h).symm,vz]
  obtain ⟨A,ha,fx⟩ := get_center d cov four m dx dy dz dw xy xz xw yz yw ne ox c hc.1
  obtain ⟨D,hd,fy⟩ := get_center d cov four m dy dx dz dw (Q.symm xy) yz yw xz xw ne oy c hc.1
  obtain ⟨L,hl,fz⟩ := get_leaf d cov four m dx dy dz xy xz yz oz c hc.1
  obtain ⟨M,hm,fw⟩ := get_leaf d cov four m dx dy dw xy xw yw ow c hc.1
  obtain ⟨u,hu,v,hv,t,ht,s,hs,r,p,q,a,b,central,zok,wok⟩ :=
    combine d.centerOK' d.leafOK' ha hd hl hm
  obtain ⟨f,xf,fc,f1,f3⟩ := fx u hu
  obtain ⟨g,yg,gc,g1,g3⟩ := fy v hv
  obtain ⟨h,zh,h0,h2⟩ := fz t ht
  obtain ⟨k,wk,k0,k2⟩ := fw s hs
  have pair : Pair Q O x y f g r := by
    intro i oi xi yi
    rw [fc i (mem_common oi xi yi),
      gc i (mem_common oi yi xi)]
    exact central
  simp only [joins,Bool.and_eq_true] at zok wok
  obtain ⟨⟨⟨⟨pz,zx⟩,zx'⟩,zy⟩,zy'⟩ := zok
  obtain ⟨⟨⟨⟨pw,wx⟩,wx'⟩,wy⟩,wy'⟩ := wok
  obtain ⟨co,hco⟩ := assemble hc xf yg zh wk pair (applyPair h0 f1 zx zx') (applyPair h2 g1 zy zy')
    pz (applyPair k0 f3 wx wx') (applyPair k2 g3 wy wy') pw miss

  have all (i) : grow w (grow z (grow y (grow x O))) i := by
    by_cases iw : i = w
    · exact .inl iw
    by_cases iz : i = z
    · exact .inr (.inl iz)
    by_cases iy : i = y
    · exact .inr (.inr (.inl iy))
    by_cases ix : i = x
    · exact .inr (.inr (.inr (.inl ix)))
    exact .inr (.inr (.inr (.inr ⟨ix,iy,iz,iw⟩)))
  apply m.1
  refine ⟨co,hco.1,?_⟩
  rintro i j l ij jl li ⟨u,v⟩
  have hit := hco.2 i j l (all _) (all _) (all _) ij jl li
  simp [ok,u,v] at hit

/-- At most one common neighbour on a light-light edge is light. -/
theorem light_common (d : Instance) (cov : Coverage Q d) (four : K4Free Q) (m : Minimal Q)
    (xy : Q.adj x y) (dx : degree Q x = 8) (dy : degree Q y = 8) :
    count (fun z => Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8) ≤ 1 := by
  let S := fun z => Q.adj x z ∧ Q.adj y z ∧ degree Q z = 8
  by_cases some : ∃ z, S z
  · obtain ⟨z,xz,yz,dz⟩ := some
    have sub : ∀ w, S w → w = z := fun w h => Classical.byContradiction fun ne =>
      impossible d cov four m dx dy h.2.2 dz xy h.1 xz h.2.1 yz ne
    exact Nat.le_trans (count_mono sub) (Nat.le_of_eq (count_singleton z))
  · exact Nat.le_trans (Nat.le_of_eq (count_empty (S := S) (fun z h => some ⟨z,h⟩))) (by decide)

/-- Only the unlabelled matrix is used in checking a diamond. -/
noncomputable def matrix (L : Link 8) : Rel := fun i j => decide (L.adj i j)

noncomputable def chart {L : Link 8} (a : Numbering Q x L) : Chart Q x where
  f := a.f
  inj := a.inj
  adj := a.adj
  onto := a.onto
  R := matrix L
  edges := fun {i j} => decide_eq_true_iff.trans (a.edge i j).symm

theorem Coverage.of_numberings {d : Instance}
    (h : ∀ x, degree Q x = 8 → ∃ L : Link 8, Nonempty (Numbering Q x L) ∧
      localOK d.bank d.X d.Z (matrix L) = true) : Coverage Q d := by
  intro x dx
  obtain ⟨_,⟨a⟩,test⟩ := h x dx
  exact ⟨chart a,test⟩

/-- Both light-light tests in the heavy-mask loop in Seeds.py. -/
theorem seed_light (d : Instance) (cov : Coverage Q d) (four : K4Free Q) (m : Minimal Q)
    {L : Link 8} (a : Numbering Q x L) (i : I) (light : L.w i = 0) :
    count (L.adj i) ≤ 3 ∧ count (fun j => L.adj i j ∧ L.w j = 0) ≤ 1 := by
  have dx := a.size
  have di : degree Q (a.f i) = 8 := by rw [a.label,light]
  have one : Image a (fun z => Q.adj x z ∧ Q.adj (a.f i) z) (L.adj i) :=
    ⟨fun _ h => h.1,fun j => ⟨fun h => (a.edge i j).mp h.2,
      fun h => ⟨a.adj j,(a.edge i j).mpr h⟩⟩⟩
  have two : Image a (fun z => Q.adj x z ∧ Q.adj (a.f i) z ∧ degree Q z = 8)
      (fun j => L.adj i j ∧ L.w j = 0) := by
    refine ⟨fun _ h => h.1,?_⟩
    intro j
    simp [a.adj j,a.edge i j,a.label]
  rw [← one.card,← two.card]
  exact ⟨light_codegree four m (a.adj i) dx di,light_common d cov four m (a.adj i) dx di⟩

end Erdos151.Order67.R13.Diamond
