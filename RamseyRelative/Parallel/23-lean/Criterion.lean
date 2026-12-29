import Join
import Rank
import Masks

/-!
Exact tests with the two prescribed empty rows. Every predicate on exterior
vertices refers to one and the same enumeration, region P and relation J.
-/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff
open Site

variable {α : Type}

structure Exterior (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) : Prop where
  symm : ∀ i j, P i → P j → J i j → J j i
  irr : ∀ i, P i → ¬ J i i
  tf : TriangleFreeOn J P
  cap : Capped J d.card (C - 1) P
  ge : 4 ≤ C

/-- Candidate includes containment, independence and an exact-rank hit. -/
structure Anchors (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' : α → Prop) : Prop where
  left : Candidate J d.card (C - 1) P X
  right : Candidate J d.card (C - 1) P X'
  near : Hits J d.card (C - 2) P (BothRows X X')

def rows (X X' U V W : α → Prop) : Rows α
  | x => X
  | z => X'
  | u => U
  | v => V
  | w => W
  | y | t => fun _ => False

def Works (e : Bool) (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (R : Rows α) : Prop :=
  (∀ s, Inside (R s) P) ∧
  TriangleFreeOn (graph (Link e) J R) (region P) ∧
  Capped (graph (Link e) J R) (sites.sum d).card C (region P)

/-- The common requirements on the three variable rows. -/
structure Tests (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' U V W : α → Prop) : Prop where
  topU : Candidate J d.card (C - 1) P U
  topV : Candidate J d.card (C - 1) P V
  topW : Candidate J d.card (C - 1) P W
  off : Apart V (BothRows X' (BothRows U W))
  nearXV : Hits J d.card (C - 2) P (BothRows X V)
  nearUW : Hits J d.card (C - 2) P (BothRows U W)

variable {d : Enumeration α} {J : α → α → Prop} {P X X' U V W : α → Prop}
    {C : Nat} {e : Bool} {R : Rows α}

theorem simple_on (h : Exterior d J P C) (e : Bool) (R : Rows α) :
    (∀ a b, region P a → region P b → graph (Link e) J R a b → graph (Link e) J R b a) ∧
    (∀ a, region P a → ¬ graph (Link e) J R a a) :=
  ⟨graph_symm (link_symm e) h.symm, graph_irr (link_irr e) h.irr⟩

/-- A missed independent trace on Q extends by all of S.
Only contacts in Q must be covered by the proposed transversal A. -/
theorem forced_hit {B : Site → Site → Prop} {Q A : α → Prop} {k : Nat}
    (occ : Occupation B d J P C R) (sub : Inside Q P)
    (S : Site → Prop) (ind : Independent B S) (large : C < sites.card S + k)
    (cover : ∀ s, S s → ∀ i, Q i → R s i → A i) :
    Hits J d.card k Q A := by
  intro I iq ii sz
  apply Classical.byContradiction
  intro miss
  have bound := occ S I ind (fun i hi => sub i (iq i hi)) ii
    (fun s hs i hi ri => miss ⟨i, hi, cover s hs i (iq i hi) ri⟩)
  omega

private theorem necessary (ok : Works e d J P C (rows X X' U V W)) :
    Tests d J P C X X' U V W := by
  obtain ⟨sub, tf, cap⟩ := ok
  have law := ((triangle_iff (link_triangle e) sub).mp tf).2
  have occ := cap_iff.mp cap
  have pair (s : Site) (hs : s = u ∨ s = v ∨ s = w) :
      Candidate J d.card (C - 1) P (rows X X' U V W s) := by
    refine ⟨sub s, law.free s, forced_hit occ (fun _ h => h)
      (fun a => a = y ∨ a = s) ?_ ?_ ?_⟩
    · rintro a b (rfl | rfl) (rfl | rfl) <;>
        rcases hs with rfl | rfl | rfl <;> cases e <;> decide
    · rcases hs with rfl | rfl | rfl <;> simp [sites, Enumeration.card] <;> omega
    · rintro a (rfl | rfl) i _ ri
      · exact False.elim ri
      · exact ri
  refine ⟨pair u (.inl rfl), pair v (.inr (.inl rfl)), pair w (.inr (.inr rfl)), ?_, ?_, ?_⟩
  · rintro i vi (zi | ui | wi)
    · exact law.sep v z rfl i vi zi
    · exact law.sep v u rfl i vi ui
    · exact law.sep v w rfl i vi wi
  · refine forced_hit occ (fun _ h => h) (fun a => a = x ∨ a = v ∨ a = t) ?_ ?_ ?_
    · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> cases e <;> decide
    · simp [sites, Enumeration.card]
      omega
    · rintro a (rfl | rfl | rfl) i _ ri
      · exact .inl ri
      · exact .inr ri
      · exact False.elim ri
  · refine forced_hit occ (fun _ h => h) (fun a => a = y ∨ a = u ∨ a = w) ?_ ?_ ?_
    · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> cases e <;> decide
    · simp [sites, Enumeration.card]
      omega
    · rintro a (rfl | rfl | rfl) i _ ri
      · exact False.elim ri
      · exact .inl ri
      · exact .inr ri

private theorem necessary_lower (ok : Works false d J P C (rows X X' U V W)) :
    Hits J d.card (C - 3) (outside P X X') (BothRows U W) := by
  refine forced_hit (cap_iff.mp ok.2.2) (fun _ h => h.1)
    (fun a => a = x ∨ a = z ∨ a = u ∨ a = w) ?_ ?_ ?_
  · rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  · simp [sites, Enumeration.card]
    omega
  · rintro a (rfl | rfl | rfl | rfl) i hi ri
    · exact False.elim (hi.2.1 ri)
    · exact False.elim (hi.2.2 ri)
    · exact .inl ri
    · exact .inr ri

private theorem row_laws (anc : Anchors d J P C X X') (tests : Tests d J P C X X' U V W)
    (xu : e = true → Apart X U) :
    (∀ s, Inside (rows X X' U V W s) P) ∧ Legal (Link e) J (rows X X' U V W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    cases s with
    | x => exact anc.left.1
    | z => exact anc.right.1
    | u => exact tests.topU.1
    | v => exact tests.topV.1
    | w => exact tests.topW.1
    | y | t => exact fun _ h => False.elim h
  · intro s
    cases s with
    | x => exact anc.left.2.1
    | z => exact anc.right.2.1
    | u => exact tests.topU.2.1
    | v => exact tests.topV.2.1
    | w => exact tests.topW.2.1
    | y | t => exact fun _ _ h => False.elim h
  · intro a b ab i ai bi
    cases a <;> cases b <;> simp [Link, edited, rows] at ab ai bi
    · exact xu ab i ai bi
    · exact tests.off i bi (.inl ai)
    · exact xu ab i bi ai
    · exact tests.off i bi (.inr (.inl ai))
    · exact tests.off i ai (.inl bi)
    · exact tests.off i ai (.inr (.inl bi))
    · exact tests.off i ai (.inr (.inr bi))
    · exact tests.off i bi (.inr (.inr ai))

/-- The cap follows for every independent mask, including the empty one.
The rank bound uses extraction even if the surviving trace is oversized. -/
private theorem sufficient (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (tests : Tests d J P C X X' U V W)
    (lower : e = false → Hits J d.card (C - 3) (outside P X X') (BothRows U W))
    (xu : e = true → Apart X U) :
    Works e d J P C (rows X X' U V W) := by
  obtain ⟨sub, law⟩ := row_laws anc tests xu
  refine ⟨sub, (triangle_iff (link_triangle e) sub).mpr ⟨ext.tf, law⟩, cap_iff.mpr ?_⟩
  intro S I ss ip ii away
  have ge := ext.ge
  rcases masks ss with single | ⟨two, pair⟩ | ⟨three, triple⟩ | ⟨four, del, sx, sz, su, sw⟩
  · have bound := ext.cap I ip ii
    omega
  · have bound : d.card I < C - 1 := by
      rcases pair with sx | sz | su | sv | sw
      · exact hits_iff.mp anc.left.2.2 I ip ii (away x sx)
      · exact hits_iff.mp anc.right.2.2 I ip ii (away z sz)
      · exact hits_iff.mp tests.topU.2.2 I ip ii (away u su)
      · exact hits_iff.mp tests.topV.2.2 I ip ii (away v sv)
      · exact hits_iff.mp tests.topW.2.2 I ip ii (away w sw)
    omega
  · have bound : d.card I < C - 2 := by
      rcases triple with ⟨sx, sz⟩ | ⟨sx, sv⟩ | ⟨su, sw⟩
      · exact hits_iff.mp anc.near I ip ii
          (fun i hi h => h.elim (away x sx i hi) (away z sz i hi))
      · exact hits_iff.mp tests.nearXV I ip ii
          (fun i hi h => h.elim (away x sx i hi) (away v sv i hi))
      · exact hits_iff.mp tests.nearUW I ip ii
          (fun i hi h => h.elim (away u su i hi) (away w sw i hi))
    omega
  · have iz : Inside I (outside P X X') :=
      fun i hi => ⟨ip i hi, away x sx i hi, away z sz i hi⟩
    have bound := hits_iff.mp (lower del) I iz ii
      (fun i hi h => h.elim (away u su i hi) (away w sw i hi))
    omega

/-- Pointwise equivalence. The row domains are included on both sides.
U and W need not coincide and need not be disjoint. -/
theorem deleted_xv_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (U V W : α → Prop) :
    Works false d J P C (rows X X' U V W) ↔
      Tests d J P C X X' U V W ∧
      Hits J d.card (C - 3) (outside P X X') (BothRows U W) := by
  constructor
  · exact fun ok => ⟨necessary ok, necessary_lower ok⟩
  · rintro ⟨tests, lower⟩
    exact sufficient ext anc tests (fun _ => lower) (fun h => by cases h)

/-- Inserting xu removes exactly the lower obligation and makes X,U disjoint. -/
theorem inserted_xu_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (U V W : α → Prop) :
    Works true d J P C (rows X X' U V W) ↔
      Tests d J P C X X' U V W ∧ Apart X U := by
  constructor
  · intro ok
    have law := ((triangle_iff (link_triangle true) ok.1).mp ok.2.1).2
    exact ⟨necessary ok, law.sep x u rfl⟩
  · rintro ⟨tests, xu⟩
    exact sufficient ext anc tests (fun h => by cases h) (fun _ => xu)

/-- Existence formulated with an arbitrary row function and the four fixed rows. -/
def Realizable (e : Bool) (d : Enumeration α) (J : α → α → Prop)
    (P : α → Prop) (C : Nat) (X X' : α → Prop) : Prop :=
  ∃ R : Rows α, R x = X ∧ R z = X' ∧ R y = (fun _ => False) ∧ R t = (fun _ => False) ∧
    Works e d J P C R

theorem realizable_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X') (e : Bool) :
    Realizable e d J P C X X' ↔
      ∃ U V W, Tests d J P C X X' U V W ∧
        (if e then Apart X U else Hits J d.card (C - 3) (outside P X X') (BothRows U W)) := by
  have point (U V W : α → Prop) :
      Works e d J P C (rows X X' U V W) ↔ Tests d J P C X X' U V W ∧
        (if e then Apart X U else Hits J d.card (C - 3) (outside P X X') (BothRows U W)) := by
    cases e
    · exact deleted_xv_iff ext anc U V W
    · exact inserted_xu_iff ext anc U V W
  constructor
  · rintro ⟨R, hx, hz, hy, ht, ok⟩
    refine ⟨R u, R v, R w, (point _ _ _).mp ?_⟩
    have eq : rows X X' (R u) (R v) (R w) = R := by
      funext s
      cases s <;> simp [rows, hx, hz, hy, ht]
    rw [eq]
    exact ok
  · rintro ⟨U, V, W, tests⟩
    exact ⟨rows X X' U V W, rfl, rfl, rfl, rfl, (point U V W).mpr tests⟩

end Erdos151.RamseyRelative.Repair
