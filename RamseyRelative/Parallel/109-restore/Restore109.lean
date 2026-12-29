import SiteBase109
import Trim109

/-! Full rows on an induced domain. Marking witnesses in the restored set
may range over R. Witnesses in the new graph must actually survive there. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.DegreeThree (Independent)
open Erdos151.RamseyRelative.Components (BothRows)
open Erdos151.RamseyRelative.Triple (allV graph)
open Erdos151.RamseyRelative.Gap

variable {V I S : Type} {G : Graph V} {R : V → Prop}

def CapIn (G : Graph V) (d : Enumeration V) (R : V → Prop) (q : Nat) : Prop :=
  ∀ A, SafeIn G R A → d.card A ≤ q

structure Rows (G : Graph V) (R : V → Prop) (I : Type) where
  T : V → Prop
  keep : ∀ x, T x → R x
  root : I → V
  inj : Function.Injective root
  out : ∀ i, ¬ T (root i)
  safe : SafeIn G R (image root allV)
  unique : ∀ i j x, T x → G.adj (root i) x → G.adj (root j) x → i = j

namespace Rows
variable (D : Rows G R I) (F : Sites I S)

abbrev Old := Subtype D.T
abbrev Output (S : Type) := Sum D.Old S

def X (x : V) := R x ∧ ¬ (D.T x ∨ image D.root allV x)

def contact (s : S) (x : D.Old) : Prop :=
  ∃ i, F.owner s = some i ∧ G.adj (D.root i) x.val

def J : Graph (D.Output S) where
  adj := graph (fun x y => G.adj x.val y.val) F.net.adj (D.contact F)
  symm := by
    rintro (x|s) (y|t) h
    · exact G.symm h
    · exact h
    · exact h
    · exact F.net.symm h
  loopless := by
    rintro (x|s)
    · exact G.loopless x.val
    · exact F.net.loopless s

noncomputable def enum (d : Enumeration V) (f : Enumeration S) :=
  (select d D.T).sum f

def oldPart (A : D.Output S → Prop) :=
  image (@Subtype.val V D.T) (fun x => A (.inl x))

def usedRoots (A : D.Output S → Prop) :=
  image D.root (used F (fun s => A (.inr s)))

theorem root_mem (i : I) : R (D.root i) :=
  D.safe.1 _ ⟨i, trivial, rfl⟩

private theorem row_disjoint {s t : S} (st : F.net.adj s t) (x : D.Old)
    (a : D.contact F s x) (b : D.contact F t x) : False := by
  obtain ⟨i, si, ix⟩ := a
  obtain ⟨j, tj, jx⟩ := b
  obtain rfl := D.unique i j _ x.property ix jx
  exact F.mates s t i si tj st

theorem site_bare (s t : S) :
    ¬ MarkedIn (D.J F) allV (.inr s) (.inr t) := by
  rintro ⟨st, x|u, _, sx, tx⟩
  · exact D.row_disjoint F st x sx tx
  · exact F.free s t u ⟨st, sx, tx⟩

/-- A site witnessing an old edge can be replaced by its original root. -/
theorem old_mark (x y : D.Old)
    (m : MarkedIn (D.J F) allV (.inl x) (.inl y)) :
    MarkedIn G R x.val y.val := by
  rcases m with ⟨xy, z|s, _, xz, yz⟩
  · exact ⟨xy, z.val, D.keep _ z.property, xz, yz⟩
  · obtain ⟨i, si, ix⟩ := (show D.contact F s x from xz)
    obtain ⟨j, sj, jy⟩ := (show D.contact F s y from yz)
    obtain rfl := Option.some.inj (si.symm.trans sj)
    exact ⟨xy, D.root i, D.root_mem i, G.symm ix, G.symm jy⟩

def active (i : I) (x : D.Old) : Prop :=
  G.adj (D.root i) x.val ∧ ∃ y : D.Old, G.adj (D.root i) y.val ∧ G.adj x.val y.val

/-- The exact new marking rule for a spoke. -/
theorem spoke_iff (s : S) (x : D.Old) :
    MarkedIn (D.J F) allV (.inr s) (.inl x) ↔
      ∃ i, F.owner s = some i ∧ D.active i x := by
  constructor
  · rintro ⟨sx, y|t, _, sy, xy⟩
    · obtain ⟨i, si, ix⟩ := (show D.contact F s x from sx)
      obtain ⟨j, sj, jy⟩ := (show D.contact F s y from sy)
      obtain rfl := Option.some.inj (si.symm.trans sj)
      exact ⟨i, si, ix, y, jy, xy⟩
    · exact False.elim (D.row_disjoint F sy x sx xy)
  · rintro ⟨i, si, ix, y, iy, xy⟩
    exact ⟨⟨i, si, ix⟩, .inl y, trivial, ⟨i, si, iy⟩, xy⟩

theorem active_mark (i : I) (x : D.Old) (a : D.active i x) :
    MarkedIn G R (D.root i) x.val := by
  obtain ⟨ix, y, iy, xy⟩ := a
  exact ⟨ix, y.val, D.keep _ y.property, iy, xy⟩

private theorem one_site (k : K4Free G) (s : S) (x y z : D.Old)
    (a : D.contact F s x) (b : D.contact F s y) (c : D.contact F s z)
    (tri : Triangle G x.val y.val z.val) : False := by
  obtain ⟨i, si, ix⟩ := a
  obtain ⟨j, sj, jy⟩ := b
  obtain ⟨l, sl, lz⟩ := c
  obtain rfl := Option.some.inj (si.symm.trans sj)
  obtain rfl := Option.some.inj (si.symm.trans sl)
  exact k _ _ _ _ ix jy lz tri

theorem k4 (k : K4Free G) : K4Free (D.J F) := by
  rintro (a|s) (b|t) (c|u) (d|v) ab ac ad ⟨bc, bd, cd⟩
  · exact k _ _ _ _ ab ac ad ⟨bc, bd, cd⟩
  · exact D.one_site F k v a b c ad bd cd ⟨ab, ac, bc⟩
  · exact D.one_site F k u a b d ac bc cd ⟨ab, ad, bd⟩
  · exact D.row_disjoint F cd a ac ad
  · exact D.one_site F k t a c d ab bc bd ⟨ac, ad, cd⟩
  · exact D.row_disjoint F bd a ab ad
  · exact D.row_disjoint F bc a ab ac
  · exact F.free t u v ⟨bc, bd, cd⟩
  · exact D.one_site F k s b c d ab ac ad ⟨bc, bd, cd⟩
  · exact D.row_disjoint F ad b ab bd
  · exact D.row_disjoint F ac b ab bc
  · exact F.free s u v ⟨ac, ad, cd⟩
  · exact D.row_disjoint F ab c ac bc
  · exact F.free s t v ⟨ab, ad, bd⟩
  · exact F.free s t u ⟨ab, ac, bc⟩
  · exact F.free s t u ⟨ab, ac, bc⟩

variable {D F}
private theorem swap {x y : V} (m : MarkedIn G R x y) : MarkedIn G R y x := by
  obtain ⟨xy, z, hz, xz, yz⟩ := m
  exact ⟨G.symm xy, z, hz, yz, xz⟩

private theorem rotate {x y z : V} (h : Triangle G x y z) : Triangle G y z x :=
  ⟨h.2.2, G.symm h.1, G.symm h.2.1⟩

variable {A : D.Output S → Prop}

/-- Restore all selected groups together. No cap, finiteness, or clique
hypothesis is needed for this step. -/
theorem restore_groups (ha : Safe (D.J F) A) :
    SafeIn G R (BothRows (D.oldPart A) (D.usedRoots F A)) := by
  have root {a} (h : D.usedRoots F A a) : image D.root allV a := by
    obtain ⟨i, _, rfl⟩ := h
    exact ⟨i, trivial, rfl⟩
  have spoke : ∀ a x, D.usedRoots F A a → D.oldPart A x → G.adj a x →
      MarkedIn G R a x := by
    rintro _ _ ⟨i, ⟨s, hs, si⟩, rfl⟩ ⟨x, hx, rfl⟩ ix
    have m := ha.2.1 (.inr s) (.inl x) hs hx ⟨i, si, ix⟩
    obtain ⟨j, sj, act⟩ := (D.spoke_iff F s x).mp m
    obtain rfl := Option.some.inj (si.symm.trans sj)
    exact D.active_mark i x act
  have two : ∀ a b x, D.usedRoots F A a → D.usedRoots F A b → D.oldPart A x →
      ¬ Triangle G a b x := by
    rintro _ _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩ ⟨x, _, rfl⟩ ⟨ij, ix, jx⟩
    obtain rfl := D.unique i j _ x.property ix jx
    exact G.loopless _ ij
  have one : ∀ a x y, D.usedRoots F A a → D.oldPart A x → D.oldPart A y →
      ¬ Triangle G a x y := by
    rintro _ _ _ ⟨i, ⟨s, hs, si⟩, rfl⟩ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨ix, iy, xy⟩
    exact ha.2.2 (.inr s) (.inl x) (.inl y) hs hx hy ⟨⟨i, si, ix⟩, ⟨i, si, iy⟩, xy⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨y, _, rfl⟩|rx)
    · exact D.keep _ y.property
    · exact D.safe.1 _ (root rx)
  · rintro x y (hx|hx) (hy|hy) xy
    · obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact D.old_mark F u v (ha.2.1 (.inl u) (.inl v) hu hv xy)
    · exact swap (spoke _ _ hy hx (G.symm xy))
    · exact spoke _ _ hx hy xy
    · exact D.safe.2.1 _ _ (root hx) (root hy) xy
  · rintro x y z (hx|hx) (hy|hy) (hz|hz) tr
    · obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hz
      exact ha.2.2 (.inl u) (.inl v) (.inl w) hu hv hw tr
    · exact one z x y hz hx hy (rotate (rotate tr))
    · exact one y z x hy hz hx (rotate tr)
    · exact two y z x hy hz hx (rotate tr)
    · exact one x y z hx hy hz tr
    · exact two z x y hz hx hy (rotate (rotate tr))
    · exact two x y z hx hy hz tr
    · exact D.safe.2.2 _ _ _ (root hx) (root hy) (root hz) tr

variable {d : Enumeration V} {e : Enumeration I} {f : Enumeration S} {q h g : Nat}

theorem cap (D : Rows G R I) (p : Profile F e f h g) (c : CapIn G d R q) :
    Cap (D.J F) (D.enum d f) (q+h) := by
  intro A ha
  have ind : Independent F.net.adj (fun s => A (.inr s)) :=
    fun s t hs ht st => D.site_bare F s t (ha.2.1 _ _ hs ht st)
  have old := c _ (restore_groups ha)
  rw [card_union d (A := D.oldPart A) (B := D.usedRoots F A) (by
    rintro _ ⟨x, _, rfl⟩ ⟨i, _, eq⟩
    exact D.out i (eq.symm ▸ x.property))] at old
  unfold oldPart usedRoots at old
  rw [card_image d (select d D.T) (fun _ _ => Subtype.ext), card_image d e D.inj] at old
  have sites := p.bound _ ind
  unfold enum
  rw [Enumeration.card_sum]
  omega

theorem order (D : Rows G R I) (d : Enumeration V) (p : Profile F e f h g) :
    (D.enum d f).card allV + d.card D.X = d.card R + g := by
  let B := BothRows D.T (image D.root allV)
  have eq : R = BothRows B D.X := by
    funext x
    apply propext
    constructor
    · intro rx
      by_cases b : B x
      · exact .inl b
      · exact .inr ⟨rx, b⟩
    · rintro ((tx|⟨i, _, rfl⟩)|hX)
      · exact D.keep _ tx
      · exact D.root_mem i
      · exact hX.1
  have count : d.card R = d.card B + d.card D.X :=
    (congrArg d.card eq).trans (card_union d (fun _ b x => x.2 b))
  unfold B at count
  rw [card_union d (A := D.T) (B := image D.root allV)
    (by rintro _ t ⟨i, _, rfl⟩; exact D.out i t), card_image d e D.inj] at count
  unfold enum
  rw [Enumeration.card_sum]
  change (select d D.T).card allV + f.card allV + _ = _
  rw [select_card, p.size]
  omega

#check root_mem
#print axioms root_mem
#check site_bare
#print axioms site_bare
#check old_mark
#print axioms old_mark
#check spoke_iff
#print axioms spoke_iff
#check active_mark
#print axioms active_mark
#check k4
#print axioms k4
#check restore_groups
#print axioms restore_groups
#check cap
#print axioms cap
#check order
#print axioms order
end Rows
end Erdos151.Restore109
