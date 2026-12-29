import Bridge

/-! The use of a genuine host is confined to this application. Marked and
Safe refer to the ambient graph G, even when F omits a label. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {G H : α → α → Prop}
  {F T : α → Prop} {q : Nat}

/-- A side need only be triangle-free on F. Mask off all other edges
before converting a restricted cap to an enumerated graph. -/
theorem side_realized (g : Host G) (s : Side G H F) (sub : Inside T F)
    (cap : Capped H d.card q T) : Realized q (d.card T) := by
  let K := fun x y => F x ∧ F y ∧ H x y
  have hk : Host K :=
    ⟨fun x y e => ⟨e.2.1, e.1, s.symm x y e.2.2⟩,
     fun x e => g.irr x (s.sub x x e.1 e.2.1 e.2.2)⟩
  have tf : TriangleFreeOn K allV := fun x y z _ _ _ xy yz zx =>
    s.tf x y z xy.1 yz.1 zx.1 xy.2.2 yz.2.2 zx.2.2
  apply realized_subset hk tf
  intro I inc ind
  exact cap I inc (fun x y ix iy xy => ind x y ix iy ⟨sub x (inc x ix), sub y (inc y iy), xy⟩)

/-- Failure to gain one unrestricted vertex forces the exact side order. -/
theorem side_extreme (g : Host G) (s : Side G H F)
    (cap : ∀ I, Safe G I → d.card I ≤ q) (fail : ¬ Realized q (d.card F + 1)) :
    d.card F = M q := by
  have upper := realized_iff.mp (side_realized (d := d) (q := q) g s (fun _ h => h)
    (fun _ sub ind => cap _ (side_safe s sub ind)))
  have lower : ¬ d.card F + 1 ≤ M q := fun le => fail (realized_iff.mpr le)
  omega

def neighbours (H : α → α → Prop) (F : α → Prop) (x z : α) := F z ∧ H x z

def centres (G H : α → α → Prop) (F : α → Prop) (x y z : α) :=
  F z ∧ G x z ∧ G y z ∧ ¬ H x z ∧ ¬ H y z

def pairCost (G H : α → α → Prop) (F : α → Prop) (x y : α) :=
  BothRows (BothRows (neighbours H F x) (neighbours H F y)) (centres G H F x y)

def remainder (G H : α → α → Prop) (F : α → Prop) (x y z : α) :=
  F z ∧ ¬ pairCost G H F x y z

/-- A retained marked edge can be restored as a *safe* pair, even though
it is not independent in the side. The marking witness may lie outside F. -/
theorem pair_cap (g : Host G) (s : Side G H F)
    (cap : ∀ I, Safe G I → d.card I ≤ q) {x y : α} (fx : F x) (fy : F y)
    (xy : H x y) (mark : Marked G x y) :
    Capped H d.card (q-2) (remainder G H F x y) := by
  intro I sub ind
  have mem : Inside I F := fun z iz => (sub z iz).1
  have ax : ∀ z, I z → ¬ H x z := fun z iz xz =>
    (sub z iz).2 (.inl (.inl ⟨mem z iz, xz⟩))
  have ay : ∀ z, I z → ¬ H y z := fun z iz yz =>
    (sub z iz).2 (.inl (.inr ⟨mem z iz, yz⟩))
  have add (v : α) (fv : F v) (av : ∀ z, I z → ¬ H v z) :
      Safe G (DegreeThree.Insert v I) := by
    apply side_safe s
    · rintro z (rfl|iz)
      · exact fv
      · exact mem z iz
    · exact ind_insert s.symm v (fun vv => g.irr v (s.sub v v fv fv vv)) ind av
  have sx := add x fx ax
  have sy := add y fy ay
  have both : Safe G (DegreeThree.Insert x (DegreeThree.Insert y I)) := by
    refine safe_pair g x y (side_safe s mem ind) (fun _ => mark)
      (fun z iz => sx.1 x z (.inl rfl) (.inr iz))
      (fun z iz => sy.1 y z (.inl rfl) (.inr iz)) ?_ ?_ ?_
    · exact fun u v iu iv xu xv uv =>
        sx.2 x u v (.inl rfl) (.inr iu) (.inr iv) xu uv (g.symm _ _ xv)
    · exact fun u v iu iv yu yv uv =>
        sy.2 y u v (.inl rfl) (.inr iu) (.inr iv) yu uv (g.symm _ _ yv)
    · exact fun z iz _ xz yz =>
        (sub z iz).2 (.inr ⟨mem z iz, xz, yz, ax z iz, ay z iz⟩)
  have ne : x ≠ y := by rintro rfl; exact g.irr _ mark.1
  have nx : ¬ I x := fun ix => ay x ix (s.symm _ _ xy)
  have ny : ¬ I y := fun iy => ax y iy xy
  have bound := cap _ both
  rw [d.counts x _ (fun a => a.elim ne nx), d.counts y _ ny] at bound
  omega

/-- The neighbourhoods already contain both endpoints. They are disjoint
by triangle freedom, and neither meets a private centre. -/
theorem pair_count (d : Enumeration α) (s : Side G H F)
    {x y : α} (fx : F x) (fy : F y) (xy : H x y) :
    d.card F = d.card (remainder G H F x y) +
      (d.card (neighbours H F x) + d.card (neighbours H F y) + d.card (centres G H F x y)) := by
  have sep : Apart (neighbours H F x) (neighbours H F y) := fun z a b =>
    s.tf x y z fx fy a.1 xy b.2 (s.symm _ _ a.2)
  have privateSep : Apart (BothRows (neighbours H F x) (neighbours H F y))
      (centres G H F x y) := by
    rintro z (a|b) c
    · exact c.2.2.2.1 a.2
    · exact c.2.2.2.2 b.2
  have partition : F = BothRows (remainder G H F x y) (pairCost G H F x y) := by
    funext z
    apply propext
    constructor
    · intro fz
      by_cases p : pairCost G H F x y z
      · exact .inr p
      · exact .inl ⟨fz, p⟩
    · rintro (r|((a|b)|c))
      · exact r.1
      · exact a.1
      · exact b.1
      · exact c.1
  have sepAll : Apart (remainder G H F x y) (pairCost G H F x y) := fun _ r => r.2
  exact (congrArg d.card partition).trans (by
    rw [card_union d sepAll, pairCost, card_union d privateSep, card_union d sep])

/-- Bridge §3, inequality (2) including its equality case. -/
theorem signed_pair (g : Host G) (s : Side G H F)
    (cap : ∀ I, Safe G I → d.card I ≤ q) (ext : d.card F = M q) (hq : 5 ≤ q)
    {x y : α} (fx : F x) (fy : F y) (xy : H x y) (mark : Marked G x y) :
    let cost := d.card (neighbours H F x) + d.card (neighbours H F y) +
      d.card (centres G H F x y)
    8 ≤ cost ∧ (cost = 8 → M q = M (q-2) + 8 ∧
      d.card (remainder G H F x y) = M (q-2)) := by
  have bound := realized_iff.mp (side_realized g s (fun _ h => h.1)
    (pair_cap g s cap fx fy xy mark))
  have gap := iterated_gap (q := q-2) (by omega) 2
  rw [show q-2+2 = q by omega] at gap
  have size := pair_count d s fx fy xy (G := G)
  dsimp only
  omega

end Erdos151.RamseyRelative.Gap
