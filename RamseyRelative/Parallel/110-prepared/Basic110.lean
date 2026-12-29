import Balanced
import Forest86

/-! A normal form for the two exposed edges and the actual merge graph. -/
namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86

abbrev EndV := Sum Bool Bool
def endEnum : Enumeration EndV := ends.sum ends
def endEdge : EndV → EndV → Prop := graph pair pair (fun _ _ => False)

def endRow {α : Type} (z : α → Zone) (i b : Bool) (a : α) : Prop :=
  if b then D i (z a) = true else L i (z a) = true

def endRows {α : Type} (z : α → Zone) : EndV → α → Prop :=
  Sum.elim (endRow z false) (endRow z true)

/-- The ten sets are fibres of z. The eleventh fibre is unused. -/
structure Frame (q n : Nat) where
  lower : 2 ≤ q
  V : Type
  d : Enumeration V
  K : V → V → Prop
  z : V → Zone
  good : Good (d.sum endEnum) q (graph K endEdge (endRows z))
  order : (d.sum endEnum).card allV = n
  r : V
  s : V
  zr : z r = .t0
  zs : z s = .t1
  rowR : ∀ a, K r a ↔ a = s ∨ R false (z a) = true
  rowS : ∀ a, K s a ↔ a = r ∨ S false (z a) = true
  x : Fin (q-2) → V
  inj : Function.Injective x
  ind : ∀ i j, ¬ K (x i) (x j)
  free : ∀ j i b, ¬ endRow z i b (x j)

def Prepared (q n : Nat) : Prop := Nonempty (Frame q n)

variable {p q u v : Nat} (A : Frame p u) (B : Frame q v) (le : p ≤ q)

def mate (j : Fin (p-2)) : B.V :=
  B.x (Fin.castLE (Nat.sub_le_sub_right le 2) j)

abbrev BaseV := Sum (Sum A.V B.V) (Fin (p-2))
def baseEnum : Enumeration (BaseV A B) := (A.d.sum B.d).sum (indices (p-2))
def baseEdge := field A.K B.K A.x (mate B le)

def shift (test : Zone → Bool) (a : A.V) : Prop :=
  ∃ j, A.x j = a ∧ test (B.z (mate B le j)) = true

def leftAt (i : Bool) : Port → A.V → Prop
  | .a | .e => endRow A.z i false
  | .b | .f => endRow A.z i true
  | .c => shift A B le (S true)
  | .d => shift A B le (R true)

def rightAt (i : Bool) : Port → B.V → Prop
  | .a => fun a => R i (B.z a) = true
  | .b => fun a => S i (B.z a) = true
  | .c | .e => endRow B.z i false
  | .d | .f => endRow B.z i true

def rowAt (i : Bool) (t : Port) : BaseV A B → Prop :=
  Sum.elim (Sum.elim (leftAt A B le i t) (rightAt B i t)) (fun _ => False)

abbrev SiteV := Sum Port Port
def siteEnum : Enumeration SiteV := sites.sum sites

/-- The second-copy port is the first argument of the incidence relation. -/
def across : Port → Port → Prop
  | .d, .a | .c, .b | .a, .c | .b, .d => True
  | _, _ => False

def siteEdge : SiteV → SiteV → Prop := graph link link across
def siteRows : SiteV → BaseV A B → Prop :=
  Sum.elim (rowAt A B le false) (rowAt A B le true)

def joined := graph (baseEdge A B le) siteEdge (siteRows A B le)

theorem Frame.host : Host A.K := (graph_host_iff.mp A.good.1).1

theorem Frame.tf : TriangleFreeOn A.K allV := (triangle_iff.mp A.good.2.1).1

theorem Frame.entry (i b : Bool) : Independent A.K (endRow A.z i b) := by
  have h := (triangle_iff.mp A.good.2.1).2.2.1
  cases i
  · exact h (.inl b)
  · exact h (.inr b)

theorem Frame.outerR (i : Bool) : Independent A.K (fun a => R i (A.z a) = true) := by
  have sub : ∀ z : Zone, R i z = true → R false z = true := by
    cases i <;> intro z <;> cases z <;> decide
  intro a b ha hb h
  exact A.tf A.r a b trivial trivial trivial ((A.rowR a).mpr (.inr (sub _ ha))) h
    (A.host.symm _ _ ((A.rowR b).mpr (.inr (sub _ hb))))

theorem Frame.outerS (i : Bool) : Independent A.K (fun a => S i (A.z a) = true) := by
  have sub : ∀ z : Zone, S i z = true → S false z = true := by
    cases i <;> intro z <;> cases z <;> decide
  intro a b ha hb h
  exact A.tf A.s a b trivial trivial trivial ((A.rowS a).mpr (.inr (sub _ ha))) h
    (A.host.symm _ _ ((A.rowS b).mpr (.inr (sub _ hb))))

theorem mate_inj : Function.Injective (mate B le) := by
  intro j k h
  exact Fin.ext (congrArg (@Fin.val (q-2)) (B.inj h))

theorem mate_ind : ∀ i j, ¬ B.K (mate B le i) (mate B le j) :=
  fun _ _ => B.ind _ _

theorem mate_free : ∀ j i b, ¬ endRow B.z i b (mate B le j) :=
  fun _ _ _ => B.free _ _ _

theorem Frame.cap (I : Sum A.V EndV → Prop)
    (hi : Independent (graph A.K endEdge (endRows A.z)) I) :
    (A.d.sum endEnum).card I ≤ p :=
  A.good.2.2 _ (fun _ _ => trivial) hi

theorem Frame.exterior_order : A.d.card allV + 4 = u := by
  have h := A.order
  rw [Enumeration.card_sum] at h
  change A.d.card allV + endEnum.card allV = u at h
  rw [card_labels endEnum] at h
  exact h

theorem prepared_bound (h : Prepared p u) : u ≤ M p := by
  obtain ⟨F⟩ := h
  exact realized_iff.mp ⟨_, _, _, F.good, F.order⟩

end Prepared110
