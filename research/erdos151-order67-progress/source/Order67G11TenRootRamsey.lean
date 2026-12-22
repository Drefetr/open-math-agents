import Order67G11TenRootBudget
import Order67G11AnchorTenWeight

/-! Ramsey bounds on neighborhoods in the zero-contact set, and
on anchor links after singly covered vertices are removed. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

namespace Root
variable (R : Root G x)
include R

theorem local_ramsey {U : Finset (Fin 67)} (sub : U ⊆ Z G x)
    (free : G.CliqueFreeOn (U : Set (Fin 67)) 3) : U.card ≤ 8 := by
  by_contra! many
  obtain ⟨D,s,e⟩ := exists_subset_card_eq (show 9 ≤ U.card by omega)
  let f₀ : D ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using e)
  let f : Fin 9 ↪ Fin 67 := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have edge : (G.comap f).CliqueFree 3 := by
    intro T hT
    apply free ?_ (hT.map.mono (map_comap_le f G))
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    exact s (f₀.symm i).property
  have dual : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj,f.injective.eq_iff]
  apply ramseyThreeFourOnNine (G.comap f) edge
  rw [dual]
  intro T hT
  have c := hT.map.mono (map_comap_le f Gᶜ)
  have ind : G.IsIndepSet (T.map f) := by simpa only [isClique_compl] using c.1
  have z : T.map f ⊆ Z G x := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    exact sub (s (f₀.symm i).property)
  have safe := R.join (Subset.rfl : S G x ⊆ S G x) ind
    (fun _ ha _ hb => zero_contact ha (z hb))
  have lim := R.cap _ safe
  rw [card_union_of_disjoint ((disjoint_Z G x).mono_right z),card_S,R.d,c.2] at lim
  omega

theorem J_size : (J G x y).card ≤ 8 := by
  apply R.local_ramsey (filter_subset _ _)
  intro T sub tri
  exact R.h4 _ (tri.insert (a:=y) fun _ ht => (mem_filter.mp (sub ht)).2)

theorem min_h (hz : z ∈ Z G x) : (Z G x).card ≤ h G x z + 9 := by
  have lim : rZ G x z ≤ 8 := by
    apply R.local_ramsey (filter_subset _ _)
    intro T sub tri
    exact R.h4 _ (tri.insert (a:=z) fun _ ht => (mem_filter.mp (sub ht)).2)
  have := split_degree hz
  omega

theorem single_cost (hy : y ∈ S G x) : 3*cost G x y ≤ 8*m G x y := by
  let U := single G x y
  let B := J G x y \ U
  have num : B.card + U.card = (J G x y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have bound := R.J_size (y:=y)
  have ce : cost G x y = (J G x y).card + U.card := rfl
  have free : TriangleFree G B := fun a ha b hb c hc =>
    free_J G x y R.h4 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1
  have test {T} (h : T ⊆ B) (ind : G.IsIndepSet T) : U.card + T.card ≤ m G x y :=
    defect_of_indep R.h4 R.pure R.cap hy h ind
  by_cases six : 6 ≤ B.card
  · obtain ⟨D,sub,ind,size⟩ := free_triple free six
    have := test sub ind
    omega
  by_cases three : 3 ≤ B.card
  · obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge free three
    have q := test (insert_subset ha (singleton_subset_iff.mpr hb)) (pair_independent no)
    rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩] at q
    omega
  by_cases some : B.Nonempty
  · obtain ⟨a,ha⟩ := some
    have q := test (singleton_subset_iff.mpr ha) (by simp [IsIndepSet])
    rw [card_singleton] at q
    omega
  rw [not_nonempty_iff_eq_empty.mp some,card_empty] at num
  have := test (empty_subset _) (by simp [IsIndepSet])
  omega


theorem few (small : (Z G x).card ≤ 9) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 11 := by
  have lo := cost_sum (G:=G) (x:=x) (fun z hz => card_pos.mp (R.positive z hz))
  have hi := sum_le_sum (s:=S G x) (fun y hy => R.single_cost hy)
  rw [← mul_sum,← mul_sum] at hi
  omega

end Root
end Erdos151.Order67.G11.PureAnchor.Ten
