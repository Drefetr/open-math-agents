import Basic110

namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86

/-- Expose four vertices of an actual graph. Injectivity and equal order
ensure the reindexed copy includes all vertices. -/
theorem certify {q n : Nat} {α β γ : Type} {t : Enumeration α} {G : α → α → Prop}
    (lo : 2 ≤ q) (g : Good t q G) (size : t.card allV = n)
    (d : Enumeration β) (f : β → α) (e : EndV → α) (z : β → Zone)
    (inj : Function.Injective (Sum.elim f e))
    (order : (d.sum endEnum).card allV = n)
    (ee : ∀ i j, G (e i) (e j) ↔ endEdge i j)
    (ez : ∀ i a, G (e i) (f a) ↔ endRows z i a)
    (r s : β) (zr : z r = .t0) (zs : z s = .t1)
    (rowR : ∀ a, G (f r) (f a) ↔ a = s ∨ R false (z a) = true)
    (rowS : ∀ a, G (f s) (f a) ↔ a = r ∨ S false (z a) = true)
    (h : Enumeration γ) (count : h.card allV = q-2)
    (x : γ → β) (ix : Function.Injective x)
    (ind : ∀ i j, ¬ G (f (x i)) (f (x j)))
    (free : ∀ j i b, ¬ endRow z i b (x j)) : Prepared q n := by
  subst n
  let K := fun a b => G (f a) (f b)
  have adj : ∀ a b, graph K endEdge (endRows z) a b ↔
      G (Sum.elim f e a) (Sum.elim f e b) := by
    rintro (a|i) (b|j)
    · exact Iff.rfl
    · exact (ez j a).symm.trans ⟨g.1.symm _ _, g.1.symm _ _⟩
    · exact (ez i b).symm
    · exact (ee i j).symm
  have good := induced_good g.1 g.2.1 g.2.2 (d.sum endEnum) inj (fun _ => trivial) adj
  obtain ⟨y, iy, _⟩ := index_set (Nat.le_of_eq count.symm)
  exact ⟨⟨lo, β, d, K, z, good, order, r, s, zr, zs, rowR, rowS,
    fun i => x (y i), fun _ _ eq => iy (ix eq), fun _ _ => ind _ _,
    fun _ _ _ => free _ _ _⟩⟩

end Prepared110
