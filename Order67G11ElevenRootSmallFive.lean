import Order67G11ElevenRootSmallFull
import Order67G11ElevenRootSmallTest
import Order67G11ElevenRootCapacity
import Order67G11ZeroLocate

/-! Apply the five-vertex test to a single numbering of all outsiders
with no bare contact. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

open ZeroCover
namespace Scarce
variable (H : Scarce G x)
include H

private theorem three_of_free {e : Fin 5 ↪ Fin 67} (hz : ∀ i, e i ∈ Z G x)
    (hy : y ∈ S G x) (one : m G x y = 1) (free : Test5.free (drawn G e)) :
    3 ≤ debit G x e y := by
  have sz : (P G x y).card = 2 := by
    unfold m r at one
    rw [H.d] at one
    omega
  let F := univ.filter fun i => hits G x y (e i) = 0
  have small : F.card ≤ 2 := by
    by_contra! many
    have miss (i) (hi : i ∈ F) : ∀ p ∈ P G x y, ¬ G.Adj (e i) p := by
      intro p hp a
      have pos : 0 < hits G x y (e i) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,a⟩⟩
      exact pos.ne' (mem_filter.mp hi).2
    have adj {i j} (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : drawn G e i j = true := by
      apply (drawn_iff _ _ _ _).mpr
      by_contra no
      exact no (pair_need H.cap H.pure H.d hy Subset.rfl sz (hz i) (hz j)
        (e.injective.ne ne) (miss i hi) (miss j hj) (fun b => no b.1)).1
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp many
    exact free i j k ⟨adj hi hj ij,adj hi hk ik,adj hj hk jk⟩
  have le : 5 ≤ F.card + debit G x e y := by
    unfold F debit
    rw [card_filter,← sum_add_distrib]
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) (f:=fun _ : Fin 5 => (1 : Nat))
        (g:=fun i => (if hits G x y (e i) = 0 then 1 else 0) + hits G x y (e i))
        (fun _ _ => by split <;> omega)
  omega

theorem required5 (five : (Z G x).card = 5) (e : Fin 5 ↪ Fin 67)
    (hz : ∀ i, e i ∈ Z G x) :
    Test5.required (physical G x e) (drawn G e) (debit G x e) := by
  have V : View G x e := ⟨H.h4,H.pure,H.cap,H.d,hz⟩
  have num : univ.map e = Z G x := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_map.mp hu
      exact hz i
    simp [five]
  have onto (u) (hu : u ∈ Z G x) : ∃ i, e i = u := by
    rw [← num] at hu
    obtain ⟨i,_,eq⟩ := mem_map.mp hu
    exact ⟨i,eq⟩
  have eq (i) : Test5.anchors (physical G x e) i = A G x (e i) := by
    ext y
    simp only [Test5.anchors,physical,A,J,mem_filter,decide_eq_true_eq,hz,true_and]
  have link (i j) : Test5.possible (physical G x e) (drawn G e) i j ↔ Rivals G x (e i) (e j) := by
    rw [Test5.possible,eq,eq,drawn_iff]
    rfl
  have cost (y) : debit G x e y = spent G x y := by
    rw [spent,← num,sum_map]
    rfl
  refine ⟨fun _ hy => V.forced_le hy,?_,?_,V.capacity,?_⟩
  · intro y hy one
    have b := V.one hy one
    exact ⟨by omega,H.three_of_free hz hy one⟩
  · intro y hy
    change y ∈ full G x at hy
    rw [cost]
    have base := H.full_cost hy
    refine ⟨by omega,?_,?_⟩
    · intro no
      by_contra! tight
      obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ac,ad,bc,bd⟩ := H.two_pairs five hy (by omega)
      obtain ⟨i,rfl⟩ := onto _ ha
      obtain ⟨j,rfl⟩ := onto _ hb
      obtain ⟨k,rfl⟩ := onto _ hc
      obtain ⟨l,rfl⟩ := onto _ hd
      exact no ⟨i,j,k,l,(link i j).mpr ab,(link k l).mpr cd,
        fun h => ac (congrArg _ h),fun h => ad (congrArg _ h),
        fun h => bc (congrArg _ h),fun h => bd (congrArg _ h)⟩
    · intro no
      have none (u) (hu : u ∈ Z G x) (v) (hv : v ∈ Z G x) : ¬ Rivals G x u v := by
        obtain ⟨i,rfl⟩ := onto _ hu
        obtain ⟨j,rfl⟩ := onto _ hv
        exact fun h => no i j ((link i j).mpr h)
      have := H.no_pairs hy none
      omega
  · intro b alt
    have card (y) : ((physical G x e).nodes y).length = (J G x y).card := by
      rw [V.node_card,J,card_filter,← num,sum_map]
    simp_rw [card,cost]
    apply H.anchor_cost five
    rcases alt with rfl|⟨rfl,f,i,a,r,no⟩
    · exact Or.inl rfl
    rw [eq] at a
    refine Or.inr ⟨rfl,f,e i,hz i,a,r.ge.trans (V.degree_inside i),?_⟩
    intro u hu
    obtain ⟨j,rfl⟩ := onto _ hu
    exact fun h => no j ((link i j).mpr h)

theorem exclude_five (tests : ∀ c ∈ SmallAtlas.catalog 5, Test5 c)
    (five : (Z G x).card = 5) : False := by
  let f := (Fintype.equivFinOfCardEq (α := ↥(Z G x)) ((Fintype.card_coe _).trans five)).symm
  let i : Fin 5 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (a) : i a ∈ Z G x := (f a).property
  have four : (G.comap i).CliqueFree 4 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨i,le_rfl⟩) H.h4
  obtain ⟨σ,c,hc,draw⟩ := ZeroAtlas.covers_of_valid (by decide) (G.comap i) four
    (no_independent_triple H.pure H.cap H.d i hz) _ SmallAtlas.plan5 SmallAtlas.checked5
  let p := σ.toEmbedding.trans i
  have link : drawn G p = adj 5 c := draw
  have V : View G x p := ⟨H.h4,H.pure,H.cap,H.d,fun j => hz (σ j)⟩
  have q := H.required5 five p V.hz
  have val := valid H.h4 H.pure H.cap H.d p V.hz
  rw [link] at val q
  refine tests c hc val ((card_S G x).trans H.d) ?_
    (V.covered H.spare (by have := H.cheap; omega)) (debit G x p) q
  change (∑ y ∈ S G x, m G x y) = 6
  have := H.exact_cost
  omega

end Scarce
#print axioms Scarce.exclude_five
end Erdos151.Order67.G11.PureAnchor.Eleven
