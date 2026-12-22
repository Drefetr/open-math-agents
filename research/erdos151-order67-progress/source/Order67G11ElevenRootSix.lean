import Order67G11ElevenRootCapacity
import Order67G11ElevenRootMatching
import Order67G11ElevenRootLarge
import Order67G11ElevenRootFinite

/-! Apply the six-vertex incidence certificates. The degree
budget, private contacts and deficient matching all use the single
numbering selected by the proved catalogue. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 ZeroCover
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem six_contact
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (size : (Z G x).card = 6) :
    148 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  by_contra! bad
  have eq : (∑ y ∈ S G x, m G x y) = 8 := by
    have low := large_defect h4 cap pure d (by omega)
    by_contra! ne
    have high := eleven_transfer (a := 3) pure cap d (by omega)
    omega
  let f := (Fintype.equivFinOfCardEq (α := ↥(Z G x)) ((Fintype.card_coe _).trans size)).symm
  let i : Fin 6 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (j) : i j ∈ Z G x := (f j).property
  have four : (G.comap i).CliqueFree 4 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨i,le_rfl⟩) h4
  obtain ⟨σ,c,hc,draw⟩ := ZeroAtlas.covers le_rfl (by decide) (G.comap i) four
    (no_independent_triple pure cap d i hz)
  let p := σ.toEmbedding.trans i
  have H : View G x p := ⟨h4,pure,cap,d,fun t => hz (σ t)⟩
  have link : drawn G p = adj 6 c := draw
  have ok := valid h4 pure cap d p H.hz
  have num : (physical G x p).S.card = 11 := (card_S G x).trans d
  have meet := H.covered spare (by omega)
  have pay (y) (hy : y ∈ S G x) := H.forced_le hy
  have one : ∀ y ∈ S G x, m G x y = 1 → 3 ≤ debit G x p y := by
    intro y hy tiny
    have := H.one hy tiny
    omega
  have high := H.capacity
  rw [link] at ok pay high
  obtain ⟨um,no⟩ := eleven_cases hc ok num eq meet (debit G x p) pay one high
  rw [← link] at um
  exact no fun _ hy m => H.seven um hy m

theorem large_contact
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (size : 6 ≤ (Z G x).card) :
    148 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  rcases size.eq_or_lt with six|large
  · exact six_contact h4 cap spare pure d six.symm
  · exact (show 148 ≤ 150 by decide).trans (eleven_seven h4 pure cap d large)

#print axioms large_contact
end Erdos151.Order67.G11.PureAnchor.Eleven
