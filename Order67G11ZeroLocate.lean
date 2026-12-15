import Order67G11ZeroPhysical
import Order67G11ZeroAtlas

/-! Choose a single numbering of the outsiders. The local charge bounds
are applied after transporting both adjacency and anchor membership by
that numbering. -/
namespace Erdos151.Order67.G11.ZeroCover
open Finset SimpleGraph PureAnchor
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem no_independent_triple (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (p : Fin n ↪ Fin 67) (hz : ∀ i, p i ∈ Z G x) : (G.comap p)ᶜ.CliqueFree 3 := by
  intro T h
  obtain ⟨i,j,k,a,b,c,_⟩ := is3Clique_iff.mp h
  have ij : ¬ G.Adj (p i) (p j) := a.2
  have ik : ¬ G.Adj (p i) (p k) := b.2
  have jk : ¬ G.Adj (p j) (p k) := c.2
  have hit := Small.triple_support pure cap d (hz i) (hz j) (hz k)
    (p.injective.ne a.ne) (p.injective.ne b.ne) (p.injective.ne c.ne)
    (fun t => ij t.1) (fun e => ij e.1) (fun e => ik e.1) (fun e => jk e.1)
  rcases hit with h | h | h
  · exact ij h.1
  · exact ik h.1
  · exact jk h.1

theorem find_six (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (size : (Z G x).card = n) (lo : 6 ≤ n)
    (prices : ∀ c ∈ ZeroAtlas.catalog n, ∃ e : Entry n, e.code = c ∧ e.passes = true)
    (bad : (∑ y ∈ S G x, m G x y) ≤ 2*n-5) :
    n = 6 ∧ ∃ p : Fin 6 ↪ Fin 67, (∀ i, p i ∈ Z G x) ∧
      ((∀ i j : Fin 6, G.Adj (p i) (p j) ↔ i.val / 2 ≠ j.val / 2) ∨
      (∀ i j : Fin 6, i ≠ j → i.val/3 = j.val/3 → G.Adj (p i) (p j) ∧
        ∃ y ∈ S G x, p i ∈ J G x y ∧ p j ∈ J G x y)) := by
  have hi : n ≤ 8 := size ▸ card_Z_eleven h4 pure cap d
  let f := (Fintype.equivFinOfCardEq (α := ↥(Z G x)) ((Fintype.card_coe _).trans size)).symm
  let i : Fin n ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (a) : i a ∈ Z G x := (f a).property
  have four : (G.comap i).CliqueFree 4 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨i,le_rfl⟩) h4
  obtain ⟨σ,c,hc,draw⟩ := ZeroAtlas.covers lo hi (G.comap i) four
    (no_independent_triple pure cap d i hz)
  obtain ⟨e,rfl,he⟩ := prices c hc
  let p := σ.toEmbedding.trans i
  have link : drawn G p = adj n e.code := draw
  have val := valid h4 pure cap d p (fun j => hz (σ j))
  rw [link] at val
  have result := residue_of_entry e he (by omega) val bad
  rw [← link] at result
  obtain ⟨eq,r,h⟩ := result
  refine ⟨eq,r.trans p,fun j => hz (σ (r j)),?_⟩
  simp only [drawn_iff,supporting] at h
  exact h

#print axioms find_six
end Erdos151.Order67.G11.ZeroCover
