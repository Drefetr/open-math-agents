import Order67G11PureSmallRegular

/-! A triangle-free group containing six vertices has an independent
triple. Apply this after setting aside all singly covered vertices. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z a b c u v : Fin 67}

open Erdos151.Order67.G11.PureAnchor.Small

theorem free_triple {R : Finset (Fin 67)} (free : TriangleFree G R) (many : 6 ≤ R.card) :
    ∃ T ⊆ R, G.IsIndepSet T ∧ 3 ≤ T.card := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  let U := R.filter (G.Adj z)
  by_cases big : 3 ≤ U.card
  · refine ⟨U,filter_subset _ _,?_,big⟩
    intro a ha b hb _ e
    obtain ⟨ra,za⟩ := mem_filter.mp ha
    obtain ⟨rb,zb⟩ := mem_filter.mp hb
    exact free z hz a ra b rb ⟨za,zb,e⟩
  let D := R.erase z \ U
  have sub : D ⊆ R := sdiff_subset.trans (erase_subset _ _)
  have d : 3 ≤ D.card := by
    have q := le_card_sdiff U (R.erase z)
    rw [card_erase_of_mem hz] at q
    unfold D
    omega
  obtain ⟨a,ha,b,hb,ab,no⟩ := nonedge
    (G:=G) (fun a ha b hb c hc => free a (sub ha) b (sub hb) c (sub hc)) d
  have za := (mem_erase.mp (mem_sdiff.mp ha).1).1.symm
  have zb := (mem_erase.mp (mem_sdiff.mp hb).1).1.symm
  have miss (p) (hp : p ∈ ({a,b} : Finset (Fin 67))) : ¬ G.Adj z p := by
    have e : p ∈ D := (insert_subset ha (singleton_subset_iff.mpr hb)) hp
    exact fun zp => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨sub e,zp⟩)
  refine ⟨{z,a,b},insert_subset hz (insert_subset (sub ha)
    (singleton_subset_iff.mpr (sub hb))),?_,by simp [za,zb,ab]⟩
  intro p hp q hq ne e
  rcases mem_insert.mp hp with rfl|pp <;> rcases mem_insert.mp hq with rfl|qq
  · exact ne rfl
  · exact miss _ qq e
  · exact miss _ pp e.symm
  exact pair_independent no pp qq ne e

theorem cost_bounds (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x)
    (small : (Z G x).card ≤ 9) :
    cost G x y ≤ 3*m G x y ∧ (m G x y ≤ 1 → cost G x y ≤ 2*m G x y) := by
  let U := single G x y
  let R := J G x y \ U
  have num : R.card + U.card = (J G x y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have bound : (J G x y).card ≤ 9 := (card_le_card (filter_subset _ _)).trans small
  have ce : cost G x y = (J G x y).card + U.card := rfl
  have free : TriangleFree G R := fun a ha b hb c hc =>
    free_J G x y h4 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1
  have test {T} (h : T ⊆ R) (ind : G.IsIndepSet T) : U.card + T.card ≤ m G x y :=
    defect_of_indep h4 pure cap hy h ind
  by_cases six : 6 ≤ R.card
  · obtain ⟨D,sub,ind,size⟩ := free_triple free six
    have := test sub ind
    omega
  by_cases three : 3 ≤ R.card
  · obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge free three
    have q := test (insert_subset ha (singleton_subset_iff.mpr hb)) (pair_independent no)
    rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩] at q
    omega
  by_cases some : R.Nonempty
  · obtain ⟨a,ha⟩ := some
    have q := test (singleton_subset_iff.mpr ha) (by simp [IsIndepSet])
    rw [card_singleton] at q
    omega
  rw [not_nonempty_iff_eq_empty.mp some,card_empty] at num
  have := test (empty_subset _) (by simp [IsIndepSet])
  omega

#print axioms cost_bounds
end Erdos151.Order67.G11.PureAnchor.Ten
