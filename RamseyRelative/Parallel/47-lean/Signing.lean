import Edits

/-! The pair premise and the two separate, complete sign tests. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Repair (hits_iff)

variable {α : Type} {H : α → α → Prop} {d : Enumeration α} {C : Nat}

def pairSites : Enumeration Bool where
  labels := [false,true]
  nodup := by decide
  covers := by intro i; cases i <;> decide

structure PairTest (d : Enumeration α) (H : α → α → Prop) (C : Nat)
    (R : Bool → α → Prop) : Prop where
  old : Good d C H
  free : ∀ i, Independent H (R i)
  single : ∀ i, Hits H d.card C allV (R i)
  together : Apart (R false) (R true) ∨
    Hits H d.card (C - 1) allV (fun x => R false x ∨ R true x)

theorem pair_internal_iff {R : Bool → α → Prop} :
    (∃ L, Good (d.sum pairSites) C (graph H L R)) ↔ PairTest d H C R := by
  have size : pairSites.card allV = 2 := by simp [pairSites, Enumeration.card, allV]
  constructor
  · rintro ⟨L, simple, tf, cap⟩
    obtain ⟨h,l⟩ := graph_host_iff.mp simple
    obtain ⟨old, _, free, sep⟩ := triangle_iff.mp tf
    refine ⟨⟨h, old, ?_⟩, free, ?_, ?_⟩
    · intro I _ ind
      have b := cap_iff.mp cap (fun _ => False) I (fun _ _ e => e.elim)
        ind (fun _ e => e.elim)
      exact Nat.le_trans (Nat.le_add_right _ _) b
    · intro i
      have hit := cap_rank_iff.mp cap (fun j => j = i) (by rintro _ _ rfl rfl; exact l.irr _)
      have sz : pairSites.card (fun j => j = i) = 1 := by
        cases i <;> simp [pairSites, Enumeration.card]
      have eq : covered R (fun j => j = i) = R i := by funext x; simp [covered]
      rwa [sz, Nat.add_sub_cancel, eq] at hit
    · by_cases e : L false true
      · exact .inl (sep _ _ e)
      have both : Independent L allV := by
        intro i j _ _
        cases i <;> cases j
        · exact l.irr _
        · exact e
        · exact fun rev => e (l.symm _ _ rev)
        · exact l.irr _
      have hit := cap_rank_iff.mp cap allV both
      rw [size, show C + 1 - 2 = C - 1 by omega] at hit
      right
      intro I ip ii sz
      obtain ⟨x, ix, i, _, rx⟩ := hit I ip ii sz
      exact ⟨x, ix, by cases i; exact .inl rx; exact .inr rx⟩
  · intro t
    let L := fun i j => i ≠ j ∧ Apart (R i) (R j)
    have l : Host L := ⟨fun _ _ e => ⟨e.1.symm, fun x a b => e.2 x b a⟩, fun _ e => e.1 rfl⟩
    have tf : TriangleFreeOn L allV := by
      intro i j k _ _ _ a b c
      have ne := a.1
      have ne' := b.1
      have ne'' := c.1
      cases i <;> cases j <;> cases k <;> contradiction
    refine ⟨L, graph_host t.old.1 l, triangle_iff.mpr ⟨t.old.2.1, tf, t.free,
      fun _ _ e => e.2⟩, cap_iff.mpr ?_⟩
    intro S I ss ii away
    have sub : Inside I allV := fun _ _ => trivial
    have one (i : Bool) (hi : S i) := hits_iff.mp (t.single i) I sub ii (away i hi)
    by_cases f : S false <;> by_cases g : S true
    · have hit := t.together.resolve_left (fun dis => ss false true f g ⟨by decide, dis⟩)
      have b := hits_iff.mp hit I sub ii (fun x ix u => u.elim (away false f x ix) (away true g x ix))
      have sz : pairSites.card S = 2 := by simp [pairSites, Enumeration.card, f, g]
      omega
    · have sz : pairSites.card S = 1 := by simp [pairSites, Enumeration.card, f, g]
      rw [sz]; exact one _ f
    · have sz : pairSites.card S = 1 := by simp [pairSites, Enumeration.card, f, g]
      rw [sz]; exact one _ g
    · have sz : pairSites.card S = 0 := by simp [pairSites, Enumeration.card, f, g]
      rw [sz, Nat.add_zero]; exact t.old.2.2 I sub ii

/-- An arbitrary two-vertex comparison preserving every old pair. -/
def PairGain (d : Enumeration α) (H : α → α → Prop) (C : Nat) : Prop :=
  ∃ A, Good (d.sum pairSites) C A ∧ ∀ x y, A (.inl x) (.inl y) ↔ H x y

theorem pair_gain_iff : PairGain d H C ↔ ∃ R, PairTest d H C R := by
  constructor
  · rintro ⟨A, ok, fixed⟩
    have eq : (fun x y => A (.inl x) (.inl y)) = H :=
      funext fun x => funext fun y => propext (fixed x y)
    refine ⟨fun i x => A (.inr i) (.inl x), pair_internal_iff.mp
      ⟨fun i j => A (.inr i) (.inr j), ?_⟩⟩
    rwa [← eq, decompose ok.1]
  · rintro ⟨R, pass⟩
    obtain ⟨L, ok⟩ := pair_internal_iff.mpr pass
    exact ⟨_, ok, fun _ _ => Iff.rfl⟩

/-- A negative instance at the comparison level of one supplied signing.
    The host, route and link assumptions must be certified separately. -/
theorem obstruction_iff (sides : Bool → α → α → Prop) :
    ((∃ s, PairGain d (sides s) C) ∧ ¬ ∃ s, Gain d (sides s) C 2) ↔
    ((∃ s R, PairTest d (sides s) C R) ∧
      ∀ s K, distance d (sides s) K ≤ 2 → ∀ R, ¬ Test d K C R) :=
  and_congr (exists_congr fun _ => pair_gain_iff) (neither_side_iff sides)

end Erdos151.RamseyRelative.Triple
