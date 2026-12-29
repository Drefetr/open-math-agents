import RootWalk
import GroupDamage

/-!
A local consequence of a family of signal senders. The input describes
the copies as subgraphs of the same unsigned graph. Extra edges or triangles
in the union are allowed. Only disjointness and nonadjacency of the two
signal edges inside each copy are needed here from the distance condition.
-/

namespace Price58
open Finset

variable {U : Type}

/-- The other signal is ab. Its required relation with xy is equality
when same is true and inequality otherwise. Distinct copies can share
incident vertices only at their signals. -/
structure Senders (H : Graph U) (x y : U) (h : ℕ) where
  a : U
  b : U
  same : Bool
  edge : H.adj x y
  copy : Fin h → Graph U
  sub : ∀ i, Walk.Sub (copy i) H
  first : ∀ i, (copy i).adj x y
  second : ∀ i, (copy i).adj a b
  separation : ∀ i u v, (u = x ∨ u = y) → (v = a ∨ v = b) →
    u ≠ v ∧ ¬ (copy i).adj u v
  apart : ∀ i j, i ≠ j → ∀ u v w, (copy i).adj u v → (copy j).adj u w →
    u = x ∨ u = y ∨ u = a ∨ u = b
  forces : ∀ i (d : U → U → Bool), (∀ u v, d u v = d v u) →
    (∀ u v w, (copy i).adj u v → (copy i).adj v w → (copy i).adj w u →
      ¬ (d u v = d v w ∧ d v w = d w u)) →
    (d x y = d a b ↔ same = true)

namespace Senders

variable {H : Graph U} {x y : U} {h : ℕ} (S : Senders H x y h)
    (c : U → U → Bool) (sym : ∀ x y, c x y = c y x)
    (good : ∀ x y z, H.adj x y → H.adj y z → H.adj z x →
      ¬ (c x y = c y z ∧ c y z = c z x))

include S sym good in
/-- Flipping only xy must destroy the signing on this copy. The
monochromatic triangle after the flip supplies the required centre. -/
private theorem one (i : Fin h) :
    ∃ z, (S.copy i).adj x z ∧ (S.copy i).adj y z ∧
      c x z ≠ c x y ∧ c y z ≠ c x y := by
  classical
  let J := S.copy i
  let signal (u v : U) := (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  let d (u v : U) := if signal u v then !(c x y) else c u v
  have ds (u v : U) : d u v = d v u := by
    have e : signal u v ↔ signal v u := by
      unfold signal
      exact ⟨fun h => h.elim (fun a => .inr a.symm) (fun a => .inl a.symm),
        fun h => h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)⟩
    simp only [d, e, sym u v]
  have dc : d x y = !(c x y) := by simp [d,signal]
  have da : d S.a S.b = c S.a S.b := by
    have ax := (S.separation i x S.a (.inl rfl) (.inl rfl)).1.symm
    have ay := (S.separation i y S.a (.inr rfl) (.inl rfl)).1.symm
    simp [d,signal,ax,ay]
  have original := S.forces i c sym fun u v w a b e =>
    good u v w (S.sub i a) (S.sub i b) (S.sub i e)
  by_contra none
  have block (z : U) (xz : J.adj x z) (yz : J.adj y z)
      (p : d x y = d x z) (q : d x y = d y z) : False := by
    have zx : z ≠ x := fun e => J.loop x (e ▸ xz)
    have zy : z ≠ y := fun e => J.loop y (e ▸ yz)
    have ne : (!(c x y)) ≠ c x y := by cases c x y <;> decide
    simp only [dc, show d x z = c x z by simp [d,signal,zx,zy]] at p
    simp only [dc, show d y z = c y z by simp [d,signal,zx,zy]] at q
    exact none ⟨z,xz,yz,ne_of_eq_of_ne p.symm ne,ne_of_eq_of_ne q.symm ne⟩
  have fails (u v w : U) (vw : J.adj v w) (wu : J.adj w u)
      (p : d u v = d v w) (q : d v w = d w u) : ¬ signal u v := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact block w (J.symm wu) vw ((p.trans q).trans (ds _ _)) p
    · exact block w vw (J.symm wu) ((ds _ _).trans p)
        ((ds _ _).trans ((p.trans q).trans (ds _ _)))
  have flipped := S.forces i d ds (by
    rintro u v w uv vw wu ⟨p,q⟩
    have a := fails u v w vw wu p q
    have b := fails v w u wu uv q (p.trans q).symm
    have e := fails w u v uv vw (p.trans q).symm p
    apply good u v w (S.sub i uv) (S.sub i vw) (S.sub i wu)
    simpa only [d, if_neg a, if_neg b, if_neg e] using And.intro p q)
  rw [dc,da] at flipped
  have impossible := flipped.trans original.symm
  generalize c x y = p, c S.a S.b = q at impossible
  cases p <;> cases q <;> simp at impossible

include S sym good in
/-- Every splitting signing has at least h distinct opposite centres. -/
theorem centres :
    ∃ Z : Finset U, h ≤ Z.card ∧
      ∀ z ∈ Z, H.adj x z ∧ H.adj y z ∧ c x z ≠ c x y ∧ c y z ≠ c x y := by
  classical
  choose z xz yz opposite using S.one c sym good
  have inj : Function.Injective z := by
    intro i j eq
    by_contra ne
    have hits : (S.copy j).adj (z i) x := eq.symm ▸ (S.copy j).symm (xz j)
    rcases S.apart i j ne _ _ _ ((S.copy i).symm (xz i)) hits with e|e|e|e
    · exact (S.copy i).loop x (e ▸ xz i)
    · exact (S.copy i).loop y (e ▸ yz i)
    · exact (S.separation i x S.a (.inl rfl) (.inl rfl)).2 (e ▸ xz i)
    · exact (S.separation i x S.b (.inl rfl) (.inr rfl)).2 (e ▸ xz i)
  refine ⟨univ.image z, by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin], ?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact ⟨S.sub i (xz i),S.sub i (yz i),opposite i⟩

include S sym good in
/-- On the opposite side, xy now satisfies the common-neighbour hypothesis
used by Graph.Covers.block. Edges outside H are unrestricted. -/
theorem guard {K : Graph U}
    (side : ∀ u v, H.adj u v → (K.adj u v ↔ c u v ≠ c x y)) :
    K.Protected h x y := by
  obtain ⟨Z,sz,all⟩ := S.centres c sym good
  refine ⟨fun e => (side x y S.edge).mp e rfl, Z, sz, ?_⟩
  intro z hz
  obtain ⟨a,b,p,q⟩ := all z hz
  exact ⟨(side x z a).mpr p,(side y z b).mpr q⟩

end Senders
end Price58
