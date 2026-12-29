import Block
import Critical

/-! Pick matching anchors and auxiliary vertices on the same exposed edges.
The criticality argument applies to every edge of the chosen extremizers. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {α : Type} {d : Enumeration α} {K : α → α → Prop} {p q k : Nat}

/-- A chosen edge gives all required anchors, indexed without repetition. -/
private theorem choose_anchors (crit : Critical d p K) (le : k ≤ p-1)
    {a b : α} (ab : K a b) :
    ∃ x : Fin k → Rest a b, Function.Injective x ∧
      (∀ i j, ¬ exterior K a b (x i) (x j)) ∧
      (∀ i t, ¬ incidence K a b t (x i)) := by
  obtain ⟨S, ind, size, clear⟩ := crit a b ab
  obtain ⟨f, inj, mem⟩ := index_set (Nat.le_trans le size)
  have free (i : Fin k) := clear _ (mem i)
  refine ⟨fun i => ⟨f i, (free i).1⟩, fun _ _ eq => inj (congrArg Subtype.val eq),
    fun i j => ind _ _ (mem i) (mem j), ?_⟩
  intro i t
  cases t
  · exact (free i).2.1
  · exact (free i).2.2

theorem first_block (hp : 1 ≤ p) (le : k ≤ p-1) :
    Nonempty (Block p (M p) k) := by
  obtain ⟨α, d, K, g, size, crit⟩ := critical_maximum (p := p)
  have edge : ∃ a b, K a b := by
    apply Classical.byContradiction
    intro none
    have ub := g.2.2 allV (fun _ h => h) (fun x y _ _ e => none ⟨x, y, e⟩)
    have lb := double_lower p
    omega
  obtain ⟨a, b, ab⟩ := edge
  obtain ⟨old, eq⟩ := expose g ab
  obtain ⟨x, inj, ind, free⟩ := choose_anchors crit le ab
  exact ⟨⟨Rest a b, select d (off a b), exterior K a b, incidence K a b,
    old, eq.trans size, x, inj, ind, free⟩⟩

private theorem find_edge (g : Good d q K) (size : d.card allV = M q) (hq : 3 ≤ q) :
    ∃ a b, K a b ∧ ∃ z w : Rest a b,
      (∃ i, incidence K a b i z) ∧ (∃ i, incidence K a b i w) ∧
      Apart (outer (exterior K a b) (incidence K a b) z)
        (outer (exterior K a b) (incidence K a b) w) := by
  by_cases sq : Square K
  · obtain ⟨a, b, z, w, ab, az, bw, zw, aw, bz⟩ := sq
    have za : z ≠ a := by rintro rfl; exact g.1.irr _ az
    have wb : w ≠ b := by rintro rfl; exact g.1.irr _ bw
    refine ⟨a, b, ab, ⟨z, za, Ne.symm bz⟩, ⟨w, Ne.symm aw, wb⟩,
      ⟨false, az⟩, ⟨true, bw⟩, ?_⟩
    intro y zy wy
    exact g.2.1 z w y.val trivial trivial trivial zw wy.1 (g.1.symm _ _ zy.1)
  have big : ∃ a, 3 ≤ d.card (K a) := by
    apply Classical.byContradiction
    intro none
    have ub := low_bound g (fun a => Nat.le_of_not_gt (fun h => none ⟨a, h⟩))
    have lb := linear_lower hq
    omega
  obtain ⟨a, large⟩ := big
  obtain ⟨v, inj, mem⟩ := index_set large
  have ne (i : Fin 3) : v i ≠ a := by
    intro eq
    exact g.1.irr a (eq ▸ mem i)
  have zb : v 1 ≠ v 0 := fun e => (show (1 : Fin 3) ≠ 0 by decide) (inj e)
  have wb : v 2 ≠ v 0 := fun e => (show (2 : Fin 3) ≠ 0 by decide) (inj e)
  have zw : v 1 ≠ v 2 := fun e => (show (1 : Fin 3) ≠ 2 by decide) (inj e)
  refine ⟨a, v 0, mem 0, ⟨v 1, ne 1, zb⟩, ⟨v 2, ne 2, wb⟩,
    ⟨false, mem 1⟩, ⟨false, mem 2⟩, ?_⟩
  intro y zy wy
  exact sq ⟨a, v 1, v 2, y.val, mem 1, mem 2, zy.1, wy.1, Ne.symm y.property.1, zw⟩

theorem second_block (hq : 3 ≤ q) (le : k ≤ q-1) :
    ∃ B : Block q (M q) k, Nonempty (Witness B) := by
  obtain ⟨α, d, Q, g, size, crit⟩ := critical_maximum (p := q)
  obtain ⟨a, b, ab, z, w, hz, hw, sep⟩ := find_edge g size hq
  obtain ⟨old, eq⟩ := expose g ab
  obtain ⟨x, inj, ind, free⟩ := choose_anchors crit le ab
  exact ⟨⟨Rest a b, select d (off a b), exterior Q a b, incidence Q a b,
    old, eq.trans size, x, inj, ind, free⟩, ⟨⟨z, w, hz, hw, sep⟩⟩⟩

end Erdos151.RamseyRelative.Gap
