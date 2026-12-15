import Order67G11TenRootFinite
import Order67G11ZeroFloor

/-! On seven and eight zero-contact outsiders, the incidence certificates
give two more units of defect than the original degree-eleven estimate. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12 ZeroCover
open scoped Classical
variable {n : Nat} {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem numbered_bounds (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (size : (Z G x).card = n) (lo : 6 ≤ n) :
    ∃ p : Fin n ↪ Fin 67, (∀ j, p j ∈ Z G x) ∧
      Ten.Bounds (physical G x p) (drawn G p) := by
  have hi : n ≤ 8 := size ▸ card_Z_eleven h4 pure cap d
  let f := (Fintype.equivFinOfCardEq (α := ↥(Z G x)) ((Fintype.card_coe _).trans size)).symm
  let i : Fin n ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (a) : i a ∈ Z G x := (f a).property
  have four : (G.comap i).CliqueFree 4 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨i,le_rfl⟩) h4
  obtain ⟨σ,c,hc,draw⟩ := ZeroAtlas.covers lo hi (G.comap i) four
    (no_independent_triple pure cap d i hz)
  let p := σ.toEmbedding.trans i
  have link : drawn G p = adj n c := draw
  have val := valid h4 pure cap d p (fun j => hz (σ j))
  refine ⟨p,fun j => hz (σ j),?_⟩
  rw [link] at val ⊢
  exact Ten.tested lo hi c hc _ val

theorem seven_defect (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (large : 7 ≤ (Z G x).card) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 2 := by
  have hi := card_Z_eleven h4 pure cap d
  obtain ⟨p,_,a⟩ := numbered_bounds h4 pure cap d rfl (by omega)
  rcases show (Z G x).card = 7 ∨ (Z G x).card = 8 by omega with eq|eq
  · have lb : 12 ≤ ∑ y ∈ S G x, m G x y := (a.seven eq).1
    omega
  · have lb : 14 ≤ ∑ y ∈ S G x, m G x y := (a.eight eq).1
    omega

theorem eleven_transfer {a : Nat} (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (bound : 2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + a) :
    154 ≤ (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + 2*a := by
  have num : (outsiderSet G x).card = 55 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have sum : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 33 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 33 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have := lambda_lower G x
  omega

theorem eleven_seven (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (large : 7 ≤ (Z G x).card) :
    150 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have := eleven_transfer pure cap d (seven_defect h4 pure cap d large)
  omega

#print axioms seven_defect
#print axioms eleven_seven
end Erdos151.Order67.G11.PureAnchor
