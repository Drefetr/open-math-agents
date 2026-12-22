import Order67G11TenRootBudget

/-! A full private group needs at least two contacts per outsider,
except for at most two single contacts at each of its four vertices. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

namespace Root
variable (R : Root G x)
include R

theorem avoids {T D : Finset (Fin 67)} (hy : y ∈ S G x) (sub : T ⊆ Z G x)
    (ind : G.IsIndepSet T) (part : D ⊆ P G x y)
    (miss : ∀ z ∈ T, ∀ p ∈ D, ¬ G.Adj z p) : T.card + D.card ≤ 4 := by
  have other : G.IsIndepSet D := fun _ hi _ hj => private_independent G x y (part hi) (part hj)
  have safe := R.join (erase_subset y (S G x)) (independent_join ind other miss)
    (fun a ha b hb => (mem_union.mp hb).elim
      (fun h => zero_contact (mem_of_mem_erase ha) (sub h))
      (fun h => (private_contact (part h)).2 a ha))
  have lim := R.cap _ safe
  rw [card_union_of_disjoint (disjoint_union_right.mpr
    ⟨(disjoint_Z G x).mono (erase_subset _ _) sub,(disjoint_P G x y).mono (erase_subset _ _) part⟩),
    card_union_of_disjoint ((P_disjoint_Z hy).symm.mono sub part),
    card_erase_of_mem hy,card_S,R.d] at lim
  omega

theorem clique_miss {T D : Finset (Fin 67)} (hy : y ∈ S G x) (sub : T ⊆ Z G x)
    (part : D ⊆ P G x y) (sz : D.card = 3)
    (miss : ∀ z ∈ T, ∀ p ∈ D, ¬ G.Adj z p) : G.IsClique T := by
  intro u hu v hv ne
  by_contra no
  have lim := R.avoids hy (insert_subset (sub hu) (singleton_subset_iff.mpr (sub hv)))
    (pair_independent no) part
    (fun z hz => miss z ((insert_subset hu (singleton_subset_iff.mpr hv)) hz))
  rw [card_eq_two.mpr ⟨u,v,ne,rfl⟩] at lim
  omega

theorem clique_bound {T : Finset (Fin 67)} (cl : G.IsClique T) : T.card ≤ 3 := by
  by_contra! bad
  obtain ⟨D,sub,num⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  exact R.h4 _ ⟨fun _ hi _ hj => cl (sub hi) (sub hj),num⟩

theorem one_limit (hy : y ∈ S G x) (one : m G x y = 1) : (avoided G x y).card ≤ 3 := by
  have := R.parts hy
  exact R.clique_bound (R.clique_miss hy (filter_subset _ _) Subset.rfl (by omega)
    (fun _ hz p hp e => (mem_filter.mp hz).2 p hp e.symm))

theorem single_limit (hy : y ∈ S G x) (zero : m G x y = 0)
    {p : Fin 67} (hp : p ∈ P G x y) :
    (((Z G x).filter (fun z => hits G x y z = 1)).filter (G.Adj p)).card ≤ 2 := by
  let T := ((Z G x).filter (fun z => hits G x y z = 1)).filter (G.Adj p)
  have := R.parts hy
  have cl : G.IsClique T := by
    refine R.clique_miss hy ((filter_subset _ _).trans (filter_subset _ _)) (erase_subset p _)
      (by rw [card_erase_of_mem hp]; omega) ?_
    intro z hz q hq zq
    obtain ⟨one,pz⟩ := mem_filter.mp hz
    obtain ⟨b,eq⟩ := card_eq_one.mp (mem_filter.mp one).2
    have up : p ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hp,pz.symm⟩
    have uq : q ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨mem_of_mem_erase hq,zq⟩
    rw [eq,mem_singleton] at up uq
    exact (mem_erase.mp hq).1 (uq.trans up.symm)
  by_contra! bad
  obtain ⟨D,sub,num⟩ := exists_subset_card_eq (show 3 ≤ T.card from bad)
  have three : G.IsNClique 3 D := ⟨fun _ hi _ hj => cl (sub hi) (sub hj),num⟩
  exact R.h4 _ (three.insert (a:=p) fun _ h => (mem_filter.mp (sub h)).2)

theorem full_demand (hy : y ∈ S G x) (zero : m G x y = 0) :
    2*(Z G x).card ≤ spent G x y + 8 := by
  let T := (Z G x).filter fun z => hits G x y z = 1
  have cnt := sum_le_sum (s:=P G x y) fun p hp => R.single_limit hy zero hp
  change (∑ p ∈ P G x y, (T.filter (G.Adj p)).card) ≤ _ at cnt
  have eq : (∑ p ∈ P G x y, (T.filter (G.Adj p)).card) = T.card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _z ∈ T, 1 := by
        apply sum_congr rfl
        intro z hz
        have one : ((P G x y).filter (G.Adj z)).card = 1 := (mem_filter.mp hz).2
        rw [card_filter] at one
        refine Eq.trans (sum_congr rfl ?_) one
        intro p _
        simp only [adj_comm]
      _ = _ := by simp
  rw [eq,sum_const,smul_eq_mul] at cnt
  have each (z) (hz : z ∈ Z G x) :
      2 ≤ hits G x y z + (if hits G x y z = 1 then 1 else 0) := by
    have low : 1 ≤ hits G x y z := has_contact R.pure R.cap hz (mem_filter.mpr ⟨hy,zero⟩)
    split <;> omega
  have le := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at le
  have := R.parts hy
  unfold T at cnt
  unfold spent
  omega
end Root

theorem missed (G : SimpleGraph (Fin 67)) (x y : Fin 67) :
    (Z G x).card ≤ spent G x y + (avoided G x y).card := by
  unfold spent avoided
  rw [card_filter,← sum_add_distrib]
  have each (z) : 1 ≤ hits G x y z + (if ∀ p ∈ P G x y, ¬ G.Adj p z then 1 else 0) := by
    split
    · omega
    next h =>
      push Not at h
      obtain ⟨p,hp,pz⟩ := h
      exact Nat.le_add_right_of_le (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,pz.symm⟩⟩)
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum (s:=Z G x) (fun z _ => each z)
end Erdos151.Order67.G11.PureAnchor.Ten
