import Std

/-!
Local facts for the six sites and abstract iteration. Graph realisation
of the rules and derivation of the scalar cut hypotheses are on paper.
-/
namespace Forest86

/-- A choice in one copy, in site order 0 through 5. -/
structure Pick where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def internal (u : Pick) : Bool :=
  !(u.a && (u.b || u.c || u.f) || u.b && (u.d || u.e) ||
    u.c && u.d || u.e && u.f)

def crossing (u v : Pick) : Bool :=
  !(u.a && v.d || u.b && v.c || u.c && v.a || u.d && v.b)

def size (u : Pick) : Nat :=
  u.a.toNat + u.b.toNat + u.c.toNat + u.d.toNat + u.e.toNat + u.f.toNat

def left (u : Pick) := u.a || u.b || u.e || u.f
def right (u : Pick) := u.c || u.d || u.e || u.f
def red (u : Pick) := u.a && u.d && u.e
def blue (u : Pick) := u.b && u.c && u.f

theorem requests (u : Pick) (h : internal u = true) :
    size u ≤ (left u).toNat + (right u).toNat + (red u || blue u).toNat ∧
    (size u = 3 ↔ (red u || blue u) = true) ∧ size u ≤ 3 := by
  have all : ∀ a b c d e f : Bool, let t : Pick := ⟨a,b,c,d,e,f⟩
      internal t = true →
        size t ≤ (left t).toNat + (right t).toNat + (red t || blue t).toNat ∧
        (size t = 3 ↔ (red t || blue t) = true) ∧ size t ≤ 3 := by decide
  exact all u.a u.b u.c u.d u.e u.f h

theorem only_one (u v : Pick) (h : crossing u v = true) :
    ¬ ((red u || blue u) = true ∧ (red v || blue v) = true) := by
  unfold crossing at h
  unfold red blue
  grind

/-- The other copy pays with its left endpoint and just the specified
right endpoint, as forced by the two missing sites. -/
theorem residual (v : Pick) (hv : internal v = true) :
    (v.b = false → v.d = false → size v ≤ (left v).toNat + (v.c || v.e).toNat) ∧
    (v.a = false → v.c = false → size v ≤ (left v).toNat + (v.d || v.f).toNat) := by
  have all : ∀ a b c d e f : Bool, let t : Pick := ⟨a,b,c,d,e,f⟩
      internal t = true →
        (b = false → d = false → size t ≤ (left t).toNat + (c || e).toNat) ∧
        (a = false → c = false → size t ≤ (left t).toNat + (d || f).toNat) := by decide
  exact all v.a v.b v.c v.d v.e v.f hv

theorem forced (u v : Pick) (hv : internal v = true) :
    (((crossing u v = true ∧ red u = true) ∨ (crossing v u = true ∧ blue u = true)) →
      size v ≤ (left v).toNat + (v.c || v.e).toNat) ∧
    (((crossing u v = true ∧ blue u = true) ∨ (crossing v u = true ∧ red u = true)) →
      size v ≤ (left v).toNat + (v.d || v.f).toNat) := by
  obtain ⟨hl, hd⟩ := residual v hv
  unfold crossing red blue
  constructor
  · intro hx
    apply hl <;> grind
  · intro hx
    apply hd <;> grind

/-- Disjoint right zones, including the special vertices in t0 and t1. -/
inductive Zone | l | d | h | k | t0 | t1 | r | s | u | v | other
  deriving DecidableEq, BEq

open Zone

def L (i : Bool) (z : Zone) : Bool :=
  z == l || if i then z == h || z == t1 else z == t0 || z == u
def D (i : Bool) (z : Zone) : Bool :=
  z == d || if i then z == k || z == t0 else z == t1 || z == v
def R (i : Bool) (z : Zone) : Bool := z == r || (!i && z == h)
def S (i : Bool) (z : Zone) : Bool := z == s || (!i && z == k)

theorem compatibility (z : Zone) (i : Bool) :
    (L i z).toNat + (D i z).toNat + (R i z).toNat + (S i z).toNat ≤ 1 ∧
    (R i z && D (!i) z) = false ∧ (S i z && L (!i) z) = false ∧
    ((L false z || D false z || L true z || D true z) = false →
       R i z = R (!i) z ∧ S i z = S (!i) z) := by
  cases z <;> cases i <;> decide

/-- The triple itself pays for the special vertex and the endpoint in
its own pair. The opposite endpoint uses the separate forced row. -/
theorem restore (z : Zone) (i : Bool) :
    ((R false z || (if i then L true z else D false z) || z == t0 || z == t1) = true →
      (R i z || D i z || L i z) = true) ∧
    ((S false z || (if i then D true z else L false z) || z == t0 || z == t1) = true →
      (S i z || L i z || D i z) = true) := by
  cases z <;> cases i <;> decide

/-- F c n denotes availability of a reusable graph at budget c and order n. -/
structure Rules (M : Nat → Nat) (F : Nat → Nat → Prop) : Prop where
  bound : ∀ {p n}, F p n → n ≤ M p
  single : ∀ p q, 3 ≤ p → 3 ≤ q →
    F (p+q) (M p + M q + min p q + 1)
  double : ∀ {p q u v}, F p u → F q v →
    F (p+q) (u + v + min p q + 2)
  promote : ∀ p, 3 ≤ p → F (p+1) (M p + 4)

inductive Tree
  | leaf (rank : Nat)
  | node (a b : Tree)

namespace Tree

def cap : Tree → Nat
  | leaf n => n
  | node a b => a.cap + b.cap

def valid : Tree → Prop
  | leaf n => 3 ≤ n
  | node a b => a.valid ∧ b.valid

def tag : Tree → Nat
  | leaf _ => 0
  | node _ _ => 1

def leaves : Tree → Nat
  | leaf _ => 1
  | node a b => a.leaves + b.leaves

def pairs : Tree → Nat
  | leaf _ => 0
  | node a b => a.pairs + b.pairs + (1 - (a.tag + b.tag))

def extra : Tree → Nat
  | leaf _ => 0
  | node a b => a.extra + b.extra + min a.tag b.tag

def raw (M : Nat → Nat) : Tree → Nat
  | leaf n => M n
  | node a b => a.raw M + b.raw M + min a.cap b.cap + 1

theorem count (t : Tree) : t.extra + t.tag = t.pairs := by
  induction t with
  | leaf => rfl
  | node a b ia ib =>
    rw [extra, tag, pairs, ← ia, ← ib]
    cases a <;> cases b <;> simp [tag] <;> omega

theorem cap_ge (t : Tree) (h : t.valid) : 3 ≤ t.cap := by
  induction t with
  | leaf => exact h
  | node a b ia _ =>
    rw [cap]
    exact Nat.le_trans (ia h.1) (Nat.le_add_right _ _)

theorem tag_le (t : Tree) : t.tag ≤ 1 := by cases t <;> simp [tag]

/-- A single merge may use fresh maxima, a double uses actual outputs. -/
theorem iterate {M F} (rules : Rules M F) (t : Tree) (h : t.valid) :
    t.raw M + t.extra ≤ M t.cap ∧
    (t.tag = 1 → ∃ n, F t.cap n ∧ t.raw M + t.extra ≤ n) := by
  induction t with
  | leaf n => simp [tag, raw, extra, cap]
  | node a b ia ib =>
    obtain ⟨ua, ea⟩ := ia h.1
    obtain ⟨ub, eb⟩ := ib h.2
    rw [cap, raw, extra, tag]
    suffices ∃ n, F (a.cap + b.cap) n ∧
        a.raw M + b.raw M + min a.cap b.cap + 1 +
          (a.extra + b.extra + min a.tag b.tag) ≤ n by
      obtain ⟨n, hn, le⟩ := this
      exact ⟨Nat.le_trans le (rules.bound hn), fun _ => ⟨n, hn, le⟩⟩
    by_cases c : min a.tag b.tag = 0
    · exact ⟨_, rules.single _ _ (a.cap_ge h.1) (b.cap_ge h.2), by omega⟩
    have ta := tag_le a
    have tb := tag_le b
    obtain ⟨u, fu, lu⟩ := ea (by omega)
    obtain ⟨v, fv, lv⟩ := eb (by omega)
    exact ⟨_, rules.double fu fv, by omega⟩

theorem paired {M F} (rules : Rules M F) (t : Tree) (h : t.valid)
    (hp : t.pairs = t.leaves / 2) :
    t.raw M + (t.leaves / 2 - 1) ≤ M t.cap := by
  have hu := (iterate rules t h).1
  have ht := tag_le t
  have hc := count t
  omega

end Tree

theorem coupled {M F} (rules : Rules M F) (p q : Nat)
    (hp : 3 ≤ p) (hq : p ≤ q) :
    M p + M q + p + 11 ≤ M (p+q+2) := by
  have h := rules.bound (rules.double (rules.promote p hp) (rules.promote q (by omega)))
  rw [show p+1+(q+1) = p+q+2 by omega] at h
  omega

/-- Scalar end of the regrouping argument. -/
theorem regroup (x base k a tail last : Nat)
    (big : 5 ≤ k) (weak : base ≤ x)
    (one : x = base → x ≤ a + tail ∧ tail ≤ 11*(k-1) ∧
      base + min a tail ≤ x + last + 1)
    (tailBig : last + 1 < tail)
    (pre : k + 1 + 11*(k-1) + last ≤ base) :
    base + 1 ≤ x := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨u,v,w⟩ := one (by omega)
  omega

/-- Balanced excess two, p = a - 1. The top costs are c,d and the
near costs h,j. -/
theorem near_pair (p s m c d h j u v mp mm mc : Nat)
    (ut : u ≤ mp + c) (vt : v ≤ mp + d)
    (un : u ≤ mm + h) (vn : v ≤ mm + j)
    (ha : h + d ≤ m + 1) (hb : j + c ≤ m + 1)
    (merge : 2*mp + p + 1 ≤ mc) (two : 2*mm + p + 10 ≤ mc)
    (order : s + u + v > mc) :
    p + 6 ≤ s + m ∧
    (s + m = p + 6 →
      (mp = mm + 4 ∨ mp = mm + 5) ∧
      u = mp + c ∧ v = mp + d ∧ h = c + (mp-mm) ∧ j = d + (mp-mm)) := by
  omega

end Forest86
