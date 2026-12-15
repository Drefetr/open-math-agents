import Order67G11AnchorTwelve
import Order67G11PureSlack

/-! Outsiders of a pure root grouped by their bare contacts with its neighbourhood.
All contacts are measured in the original graph. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

noncomputable def S (G : SimpleGraph V) (x : V) := G.neighborFinset x

noncomputable def Z (G : SimpleGraph V) (x : V) :=
  (outsiderSet G x).filter fun z => ∀ y ∈ S G x, ¬ Bare G y z

noncomputable def P (G : SimpleGraph V) (x y : V) :=
  (outsiderSet G x).filter fun z => Bare G y z ∧ ∀ a ∈ S G x, Bare G a z → a = y

noncomputable def J (G : SimpleGraph V) (x y : V) := (Z G x).filter (G.Adj y)

noncomputable def r (G : SimpleGraph V) (x : V) := 14 - G.degree x

noncomputable def m (G : SimpleGraph V) (x y : V) := r G x - (P G x y).card

variable {G : SimpleGraph V} {x y z : V}

theorem card_S (G : SimpleGraph V) (x : V) : (S G x).card = G.degree x :=
  G.card_neighborFinset_eq_degree x

theorem spoke (pure : G.degree x = bareDegree G x) (hy : y ∈ S G x) : Bare G x y := by
  have p := Generalisation12.Luna.original_partition G x
  have empty : markedNbrs G x = ∅ := card_eq_zero.mp (by omega)
  by_contra no
  have h : y ∈ markedNbrs G x :=
    mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hy,no⟩
  simp [empty] at h

theorem independent (pure : G.degree x = bareDegree G x) : G.IsIndepSet (S G x) := by
  intro a ha b hb _ e
  exact (spoke pure ha).2 ⟨b,(spoke pure hb).1.symm,e.symm⟩

theorem disjoint_out (G : SimpleGraph V) (x : V) :
    Disjoint (S G x) (outsiderSet G x) :=
  disjoint_left.mpr fun _ hy out => (mem_filter.mp out).2.2 ((G.mem_neighborFinset _ _).mp hy)

theorem disjoint_Z (G : SimpleGraph V) (x : V) : Disjoint (S G x) (Z G x) :=
  (disjoint_out G x).mono_right (filter_subset _ _)

theorem disjoint_P (G : SimpleGraph V) (x y : V) : Disjoint (S G x) (P G x y) :=
  (disjoint_out G x).mono_right (filter_subset _ _)

theorem zero_contact (hy : y ∈ S G x) (hz : z ∈ Z G x) : ¬ Bare G y z :=
  (mem_filter.mp hz).2 y hy

theorem private_contact (hz : z ∈ P G x y) :
    Bare G y z ∧ ∀ a ∈ (S G x).erase y, ¬ Bare G a z := by
  obtain ⟨_,e,only⟩ := mem_filter.mp hz
  exact ⟨e,fun a ha az => (mem_erase.mp ha).1 (only a (mem_of_mem_erase ha) az)⟩

theorem card_P (pure : G.degree x = bareDegree G x)
    (cap : ∀ A, Safe G A → A.card ≤ 13) (hy : y ∈ S G x) : (P G x y).card ≤ r G x := by
  unfold r
  rw [← card_S]
  exact bare_private_card_le cap (independent pure) hy (disjoint_P G x y)
    (fun _ hz => private_contact hz)

theorem card_Z_eleven (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ A, Safe G A → A.card ≤ 13) (d : G.degree x = 11) : (Z G x).card ≤ 8 :=
  bare_residual_card_le_eight_of_independent_eleven h4 cap (independent pure)
    ((card_S G x).trans d) (disjoint_Z G x) (fun _ hy _ hz => zero_contact hy hz)

theorem card_Z_twelve (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ A, Safe G A → A.card ≤ 13) (d : G.degree x = 12) : (Z G x).card ≤ 3 :=
  bare_residual_card_le_three_of_independent_twelve h4 cap (independent pure)
    ((card_S G x).trans d) (disjoint_Z G x) (fun _ hy _ hz => zero_contact hy hz)

private theorem at_outsider (hz : z ∈ outsiderSet G x) :
    4 ≤ contactLambda2 G x z + (if z ∈ Z G x then 4 else 0) +
      ∑ y ∈ S G x, if z ∈ P G x y then 2 else 0 := by
  by_cases zero : z ∈ Z G x
  · rw [if_pos zero]
    omega
  have one : ∃ y ∈ S G x, Bare G y z := by
    by_contra! no
    exact zero (mem_filter.mpr ⟨hz,no⟩)
  obtain ⟨y,hy,yz⟩ := one
  let C := (S G x).filter (Bare G z)
  have inC (a) (ha : a ∈ S G x) (az : Bare G a z) : a ∈ C :=
    mem_filter.mpr ⟨ha,az.1.symm,fun ⟨w,u,v⟩ => az.2 ⟨w,v,u⟩⟩
  have yc := inC y hy yz
  have eq : contactB G x z = C.card := rfl
  rw [contactLambda2,eq]
  by_cases many : 2 ≤ C.card
  · omega
  obtain ⟨a,h⟩ := card_eq_one.mp (show C.card = 1 from by
    have := card_pos.mpr ⟨y,yc⟩
    omega)
  have p : z ∈ P G x y := by
    refine mem_filter.mpr ⟨hz,yz,fun b hb bz => ?_⟩
    have bc := inC b hb bz
    rw [h,mem_singleton] at bc yc
    exact bc.trans yc.symm
  have two := single_le_sum (f := fun a => if z ∈ P G x a then 2 else 0)
    (fun _ _ => Nat.zero_le _) hy
  rw [if_pos p] at two
  have := card_pos.mpr ⟨y,yc⟩
  omega

theorem lambda_lower (G : SimpleGraph V) (x : V) :
    4*(outsiderSet G x).card ≤ (∑ z ∈ outsiderSet G x, contactLambda2 G x z) +
      4*(Z G x).card + 2*(∑ y ∈ S G x, (P G x y).card) := by
  have h := sum_le_sum (s := outsiderSet G x) (fun _ hz => at_outsider hz)
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,
    sum_comm (s := outsiderSet G x) (t := S G x)] at h
  simp only [← sum_filter,sum_const,smul_eq_mul] at h
  have cut {A : Finset V} (sub : A ⊆ outsiderSet G x) :
      ((outsiderSet G x).filter (· ∈ A)) = A := by
    ext a
    exact mem_filter.trans (and_iff_right_of_imp fun ha => sub ha)
  have z := cut (show Z G x ⊆ outsiderSet G x from filter_subset _ _)
  have p (y) := cut (show P G x y ⊆ outsiderSet G x from filter_subset _ _)
  simp only [z,p] at h
  rw [mul_comm 4 (Z G x).card,mul_comm 2,sum_mul]
  exact h

#print axioms independent
#print axioms card_P
#print axioms card_Z_eleven
#print axioms card_Z_twelve
#print axioms lambda_lower
end Erdos151.Order67.G11.PureAnchor
