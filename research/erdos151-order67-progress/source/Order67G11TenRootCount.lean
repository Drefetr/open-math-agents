import Order67G11PureAnchorBase
import Order67PrivateGroups
import Order67Generalisation12EIdentity

/-! Selecting six or seven low neighbors at a pure root leaves an
explicit lower bound on the number of outsiders with no bare contact.
The estimate retains the private deficits at all remaining anchors. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem low_selection (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    {j : Nat} (enough : j + highBareContacts G x ≤ 10) :
    ∃ D ⊆ S G x, D.card = j ∧ ∀ y ∈ D, bareDegree G y ≤ 5 := by
  let B := (highSet G).filter (Bare G x)
  have sub : B ⊆ S G x := fun y hy =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
  have size : j ≤ (S G x \ B).card := by
    rw [card_sdiff_of_subset sub,card_S,d]
    exact Nat.le_sub_of_add_le enough
  obtain ⟨D,inc,num⟩ := exists_subset_card_eq size
  refine ⟨D,inc.trans sdiff_subset,num,?_⟩
  intro y hy
  obtain ⟨ys,out⟩ := mem_sdiff.mp (inc hy)
  by_contra! hi
  exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,spoke pure ys⟩)

theorem residual (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    {D : Finset (Fin 67)} (sub : D ⊆ S G x) (low : ∀ y ∈ D, bareDegree G y ≤ 5) :
    2*(56-4*D.card) + (∑ y ∈ S G x \ D, m G x y) ≤
      (10-D.card)*(13-D.card) + 2*(Z G x).card + 4*(10-D.card) := by
  let O := outsiderSet G x
  let C := O.filter fun z => ∃ y ∈ D, Bare G y z
  let U := O \ C
  let B := S G x \ D
  let f := fun z => (B.filter fun y => Bare G y z).card
  have dis : Disjoint (S G x) U := (disjoint_out G x).mono_right sdiff_subset
  have miss (y) (hy : y ∈ D) (z) (hz : z ∈ U) : ¬ Bare G y z := fun e =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,y,hy,e⟩)
  have cu : 56-4*D.card ≤ U.card := by
    have free : Disjoint C ({x} : Finset (Fin 67)) := by
      refine disjoint_left.mpr ?_
      intro z hz h
      exact (mem_filter.mp (mem_filter.mp hz).1).2.1 (mem_singleton.mp h)
    have num : C.card + D.card ≤ 5 * D.card :=
      card_bare_touched_add_reserved_le Subset.rfl free low
        (fun y hy => ⟨x,mem_singleton_self _,⟨(spoke pure (sub hy)).1.symm,
          fun ⟨w,a,b⟩ => (spoke pure (sub hy)).2 ⟨w,b,a⟩⟩⟩)
        (fun _ hz => (mem_filter.mp hz).2)
    have cnt : O.card = 56 := by
      have eq : O = univ \ insert x (G.neighborFinset x) := by ext z; simp [O,outsiderSet]
      rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
    unfold U
    rw [card_sdiff_of_subset (show C ⊆ O from filter_subset _ _),cnt]
    omega
  have each (a : Fin 67) : (U.filter (Bare G a)).card ≤ 13-D.card := by
    let T := U.filter (Bare G a)
    have sl : G.IsIndepSet D := fun _ hx _ hy => independent pure (sub hx) (sub hy)
    have ss : G.IsIndepSet T := by
      intro u hu v hv _ e
      exact (mem_filter.mp hu).2.2 ⟨v,(mem_filter.mp hv).2.1.symm,e.symm⟩
    have h := cap _ (safe_union_of_independent sl ss
      (fun i hi u hu => miss i hi u (mem_filter.mp hu).1))
    rw [card_union_of_disjoint ((dis.mono_left sub).mono_right
      (show T ⊆ U from filter_subset _ _))] at h
    change T.card ≤ _
    omega
  have upper : (∑ z ∈ U, f z) ≤ B.card*(13-D.card) := by
    have eq : (∑ z ∈ U, f z) = ∑ a ∈ B, (U.filter (Bare G a)).card := by
      simp only [f,card_filter]
      rw [sum_comm]
    rw [eq,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun a _ => each a)
  have point (z) (hz : z ∈ U) :
      2 ≤ f z + (if z ∈ Z G x then 2 else 0) + ∑ y ∈ B, if z ∈ P G x y then 1 else 0 := by
    by_cases zero : z ∈ Z G x
    · rw [if_pos zero]; omega
    have pos : 0 < f z := by
      by_contra! no
      refine zero (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,?_⟩)
      intro y hy e
      by_cases yd : y ∈ D
      · exact miss _ yd _ hz e
      exact (Nat.not_lt_of_le no) (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,yd⟩,e⟩⟩)
    by_cases one : f z = 1
    · obtain ⟨y,eq⟩ := card_eq_one.mp (show (B.filter fun a => Bare G a z).card = 1 from one)
      obtain ⟨yb,yz⟩ := mem_filter.mp (eq.symm ▸ mem_singleton_self y :
        y ∈ B.filter (fun a => Bare G a z))
      have pr : z ∈ P G x y := by
        refine mem_filter.mpr ⟨(mem_sdiff.mp hz).1,yz,?_⟩
        intro a ha e
        by_cases ad : a ∈ D
        · exact (miss _ ad _ hz e).elim
        have q : a ∈ B.filter (fun a => Bare G a z) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,ad⟩,e⟩
        rwa [eq,mem_singleton] at q
      have paid := single_le_sum (f := fun a => if z ∈ P G x a then 1 else 0)
        (s := B) (fun _ _ => Nat.zero_le _) yb
      rw [if_pos pr] at paid
      omega
    omega
  have tot := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
    smul_eq_mul,sum_comm (s := U) (t := B)] at tot
  have price : (∑ y ∈ B, ∑ z ∈ U, if z ∈ P G x y then 1 else 0) +
      (∑ y ∈ B, m G x y) ≤ 4*B.card := by
    rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have le : (U.filter (· ∈ P G x y)).card ≤ (P G x y).card :=
      card_le_card fun _ h => (mem_filter.mp h).2
    have py := card_P pure cap (mem_sdiff.mp hy).1
    unfold m
    rw [r,d] at *
    omega
  have zc : (U.filter (· ∈ Z G x)).card ≤ (Z G x).card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have bc : B.card = 10-D.card := by rw [card_sdiff_of_subset sub,card_S,d]
  rw [bc] at price upper
  change 2*(56-4*D.card) + (∑ y ∈ B, m G x y) ≤ _
  omega

theorem four_anchors (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (t : highBareContacts G x ≤ 4) :
    10 ≤ (Z G x).card ∧ ∃ C ⊆ S G x, C.card = 4 ∧
      (∑ y ∈ C, m G x y) + 20 ≤ 2 * (Z G x).card := by
  obtain ⟨D,sub,size,low⟩ := low_selection pure d (j := 6) (by omega)
  have q := residual cap pure d sub low
  rw [size] at q
  exact ⟨by omega,S G x \ D,sdiff_subset,by rw [card_sdiff_of_subset sub,card_S,d,size],by omega⟩

theorem three_anchors (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (t : highBareContacts G x ≤ 3) : 13 ≤ (Z G x).card := by
  obtain ⟨D,sub,size,low⟩ := low_selection pure d (j := 7) (by omega)
  have q := residual cap pure d sub low
  rw [size] at q
  omega

#print axioms four_anchors
#print axioms three_anchors
end Erdos151.Order67.G11.PureAnchor.Ten
