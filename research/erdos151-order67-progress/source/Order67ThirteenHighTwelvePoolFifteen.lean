import Order67ThirteenHighTwelvePoolSixteenMaximum
import Order67ThirteenHighTwelvePoolSixteenBareAnchors
import Order67PrivateGroups
import Order67BarePacking
import Order67Reduction

/-! Private fibres of a maximum independent set bound the order of a pool with a small safe number. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open scoped Classical

section
variable {n : Nat} {G : SimpleGraph (Fin n)}
local notation "Pts" => Finset (Fin n)

private theorem noTriangleAt (hG : G.CliqueFree 4) {x a b c : Fin n}
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have h1 : G.IsNClique 1 ({c} : Pts) := by
    refine ⟨?_,card_singleton _⟩
    intro u hu v hv hne
    have hu' : u = c := mem_singleton.mp hu
    have hv' : v = c := mem_singleton.mp hv
    exact False.elim (hne (hu'.trans hv'.symm))
  have h2 : G.IsNClique 2 ({b,c} : Pts) :=
    h1.insert (a := b) (by intro y hy; rw [mem_singleton.mp hy]; exact hbc)
  have h3 : G.IsNClique 3 ({a,b,c} : Pts) :=
    h2.insert (a := a) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hab
      · rw [mem_singleton.mp hy]
        exact hac)
  apply hG _ (h3.insert (a := x) ?_)
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact ha
  rcases mem_insert.mp hy with rfl | hy
  · exact hb
  rw [mem_singleton.mp hy]
  exact hc

private theorem neighbourSafe (hG : G.CliqueFree 4) (R : Pts) (x : Fin n) :
    Safe G (R.filter (fun y => G.Adj y x)) := by
  constructor
  · intro a ha b hb c hc h
    exact noTriangleAt hG (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm
      (mem_filter.mp hc).2.symm h.1 h.2.1 h.2.2
  · intro a ha b hb h
    exact h.2 ⟨x,(mem_filter.mp ha).2.symm,(mem_filter.mp hb).2.symm⟩

private theorem pairSafe {I J : Pts} (hI : G.IsIndepSet I) (hJ : G.IsIndepSet J)
    (hB : ∀ y ∈ J, ∀ x ∈ I, ¬ Bare G y x) : Safe G (I ∪ J) := by
  constructor
  · intro a ha b hb c hc h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
      rcases mem_union.mp hc with hc|hc
    · exact hI ha hb h.1.ne h.1
    · exact hI ha hb h.1.ne h.1
    · exact hI ha hc h.2.1.ne h.2.1
    · exact hJ hb hc h.2.2.ne h.2.2
    · exact hI hb hc h.2.2.ne h.2.2
    · exact hJ ha hc h.2.1.ne h.2.1
    · exact hJ ha hb h.1.ne h.1
    · exact hJ ha hb h.1.ne h.1
  · intro a ha b hb h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hI ha hb h.1.ne h.1
    · exact hB b hb a ha ⟨h.1.symm,fun ⟨w,hwb,hwa⟩ => h.2 ⟨w,hwa,hwb⟩⟩
    · exact hB a ha b hb h
    · exact hJ ha hb h.1.ne h.1

private theorem addIndep {A B : Pts} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (h : ∀ y ∈ B, ∀ x ∈ A, ¬ G.Adj y x) : G.IsIndepSet (↑(A ∪ B : Pts) : Set (Fin n)) := by
  intro x hx y hy hxy hE
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hA hx hy hxy hE
  · exact h y hy x hx hE.symm
  · exact h x hx y hy hE
  · exact hB hx hy hxy hE

private theorem pairIndep {x y : Fin n} (h : ¬ G.Adj x y) :
    G.IsIndepSet (↑({x,y} : Pts) : Set (Fin n)) := by
  intro a ha b hb _ e
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact e.ne rfl
  · exact h e
  · exact h e.symm
  · exact e.ne rfl

private theorem countSwap (I R : Pts) :
    (∑ y ∈ R, (I.filter (G.Adj y)).card) =
      ∑ x ∈ I, (R.filter fun y => G.Adj y x).card := by
  have e (y : Fin n) : (I.filter (G.Adj y)).card =
      ∑ x ∈ I, if G.Adj y x then 1 else (0 : ℕ) := by simp [sum_boole]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [sum_boole]

private theorem bareSymm (x y : Fin n) : Bare G x y ↔ Bare G y x := by
  constructor <;> intro h
  · exact ⟨h.1.symm,fun ⟨w,hwy,hwx⟩ => h.2 ⟨w,hwx,hwy⟩⟩
  · exact ⟨h.1.symm,fun ⟨w,hwx,hwy⟩ => h.2 ⟨w,hwy,hwx⟩⟩

theorem pool_sixteen_impossible (hG : G.CliqueFree 4) {D : Pts}
    (hA : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hS : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (hD16 : D.card = 16) : False := by
  obtain ⟨I,hID,hI,hI4⟩ := pool_sixteen_has_independent_four hG hA hS hD16
  have hNoFour (J : Pts) (hJD : J ⊆ D) (hJ : G.IsIndepSet J) (hJ4 : J.card = 4) :
      ∀ v ∈ D \ J, (J.filter (G.Adj v)).card ≤ 3 :=
    (pool_sixteen_no_four_independent_neighbors hG hA hS hD16 hJD hJ hJ4).1
  have hAnchor := (pool_sixteen_no_four_independent_neighbors hG hA hS hD16 hID hI hI4).2
  have hBare := pool_four_anchor_bare_at_most_two hID hNoFour hAnchor
  let R := D \ I
  let Y := R.filter fun y => ∀ x ∈ I, ¬ Bare G y x
  have hR : R ⊆ D := sdiff_subset
  have hR12 : R.card = 12 := by
    change (D \ I).card = 12
    rw [card_sdiff_of_subset hID,hD16,hI4]
  have hYsub : Y ⊆ R := filter_subset _ _
  have hYcl (y : Fin n) (hy : y ∈ Y) (z : Fin n) (hz : z ∈ Y)
      (hne : y ≠ z) : G.Adj y z := by
    by_contra hn
    have hSub : ({y,z} : Pts) ⊆ Y := insert_subset hy (singleton_subset_iff.mpr hz)
    have hSafe : Safe G (I ∪ {y,z}) := pairSafe hI (pairIndep hn)
      (fun _ hu => (mem_filter.mp (hSub hu)).2)
    have h := hS _ (union_subset hID (Subset.trans hSub (Subset.trans hYsub hR))) hSafe
    have hDis : Disjoint I ({y,z} : Pts) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hYsub (hSub hb))).2 ha
    rw [card_union_of_disjoint hDis,card_pair hne,hI4] at h
    omega
  have hY3 : Y.card ≤ 3 := by
    by_contra! hh
    obtain ⟨T,hT,hT4⟩ := exists_subset_card_eq (show 4 ≤ Y.card by omega)
    exact hG T ⟨fun u hu v hv hn => hYcl u (hT hu) v (hT hv) hn,hT4⟩
  have hRminus : 9 ≤ (R \ Y).card := by
    rw [card_sdiff_of_subset hYsub,hR12]
    omega
  have hPositive (y : Fin n) (hy : y ∈ R \ Y) : 1 ≤ bareContacts G I y := by
    have hSome : ∃ x ∈ I, Bare G y x := by
      by_contra hh
      apply (mem_sdiff.mp hy).2
      refine mem_filter.mpr ⟨(mem_sdiff.mp hy).1,?_⟩
      intro x hx hb
      exact hh ⟨x,hx,hb⟩
    obtain ⟨x,hx,hb⟩ := hSome
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩
  have hDemand : 9 ≤ ∑ y ∈ R, bareContacts G I y := by
    have hs : (∑ _y ∈ R \ Y, (1 : Nat)) ≤ ∑ y ∈ R \ Y, bareContacts G I y :=
      sum_le_sum hPositive
    have ht : (∑ y ∈ R \ Y, bareContacts G I y) ≤ ∑ y ∈ R, bareContacts G I y :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const,smul_eq_mul,mul_one] at hs
    omega
  have hSwap : (∑ x ∈ I, bareContacts G R x) = ∑ y ∈ R, bareContacts G I y := by
    have hx (x : Fin n) : bareContacts G R x =
        ∑ y ∈ R, if Bare G x y then 1 else (0 : Nat) := by simp [bareContacts,sum_boole]
    have hy (y : Fin n) : bareContacts G I y =
        ∑ x ∈ I, if Bare G y x then 1 else (0 : Nat) := by simp [bareContacts,sum_boole]
    simp_rw [hx]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [hy]
    apply sum_congr rfl
    intro x _
    simp only [bareSymm x y]
  have hUpper : (∑ x ∈ I, bareContacts G R x) ≤ 8 := by
    have hs : (∑ x ∈ I, bareContacts G R x) ≤ ∑ _x ∈ I, (2 : Nat) := by
      apply sum_le_sum
      intro x hx
      have hh := card_le_card (filter_subset_filter (Bare G x) hR)
      change bareContacts G R x ≤ (D.filter (Bare G x)).card at hh
      exact hh.trans (hBare x hx)
    simpa [sum_const,smul_eq_mul,hI4] using hs
  omega

theorem pool_bound_fifteen (hG : G.CliqueFree 4) {D : Pts}
    (hA : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hS : ∀ T ⊆ D, Safe G T → T.card ≤ 5) : D.card ≤ 15 := by
  by_contra! hh
  obtain ⟨E,hED,hE⟩ := exists_subset_card_eq (show 16 ≤ D.card by omega)
  apply pool_sixteen_impossible hG (D := E) ?_ ?_ hE
  · intro T hT hI
    exact hA T (hT.trans hED) hI
  · intro T hT hSafe
    exact hS T (hT.trans hED) hSafe

theorem anticomplete_eight_pool_bound_fifteen
    (hG : G.CliqueFree 4) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12)
    {S D : Pts} (hI : G.IsIndepSet S) (hS8 : S.card = 8) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬ G.Adj v z) : D.card ≤ 15 := by
  apply pool_bound_fifteen hG
  · intro T hT hi
    have hUnion : G.IsIndepSet (↑(S ∪ T : Pts) : Set (Fin n)) := by
      intro x hx' y hy hne he
      rcases mem_union.mp hx' with hxs | hxt <;> rcases mem_union.mp hy with hys | hyt
      · exact hI hxs hys hne he
      · exact hx x hxs y (hT hyt) he
      · exact hx y hys x (hT hxt) he.symm
      · exact hi hxt hyt hne he
    have hh := hUnion.card_le_indepNum.trans ha
    rw [card_union_of_disjoint (hd.mono_right hT),hS8] at hh
    omega
  · intro T hT hs
    have hh := hn _ (safe_union_of_anticomplete (safe_of_isIndepSet hI) hs
      (fun v hv z hz => hx v hv z (hT hz)))
    rw [card_union_of_disjoint (hd.mono_right hT),hS8] at hh
    omega

#print axioms pool_sixteen_impossible
#print axioms pool_bound_fifteen
#print axioms anticomplete_eight_pool_bound_fifteen
end
end Erdos151.Order67.Reservoir
