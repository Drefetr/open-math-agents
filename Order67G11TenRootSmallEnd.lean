import Order67G11TenRootSmallPrism

/-! Aggregate weight bounds for the zero-contact sets of orders ten and eleven. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x : V} (info : SmallInfo G x)
include info

theorem weight_adjusted {X : Finset V} (sub : X ⊆ Z G x)
    (more : ∀ u ∈ X, 2 ≤ a G x u) :
    W G x + (∑ u ∈ X, ((a G x u : Int) - 2)) + (loss G x).card ≤
      4*((Z G x).card : Int) + (peaks G x).card := by
  have each (v) (hv : v ∈ Z G x) :
      w G x v + (if v ∈ X then (a G x v : Int) - 2 else 0) +
        (if h G x v ≤ 5 ∧ 2 ≤ a G x v then (1:Int) else 0) ≤
      4 + (if h G x v = 6 ∧ a G x v = 1 then (1:Int) else 0) := by
    have inside := more v
    have := info.positive v hv
    have := info.bound v hv
    unfold w
    split_ifs <;> omega
  have t := sum_le_sum each
  have eq : (Z G x).filter (· ∈ X) = X := by
    ext v; rw [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,eq,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at t
  rw [mul_comm 4];exact t

theorem weight : W G x + (loss G x).card ≤
    4*((Z G x).card : Int) + (peaks G x).card := by
  simpa using info.weight_adjusted (empty_subset _) (by simp)

theorem eleven (size : (Z G x).card = 11) : W G x ≤ 45 := by
  have := info.weight
  have := info.peak_cross
  have := counts (G:=G) (x:=x)
  omega

theorem loss_present (size : (Z G x).card = 10) : 0 < (loss G x).card := by
  by_contra! bad
  apply info.no_prism size
  intro v hv ha
  have := info.bound v hv
  by_contra! ne
  exact Nat.not_lt_of_ge bad (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,by omega,ha⟩⟩)

theorem four_of_pos (pos : 0 < (peaks G x).card) : 4 ≤ (loss G x).card := by
  obtain ⟨v,hv⟩ := card_pos.mp pos
  exact (info.four_loss hv).trans (card_le_card inter_subset_right)

theorem ten (size : (Z G x).card = 10) : W G x < 40 := by
  by_contra! bad
  have := info.weight
  have := info.peak_cross
  have := counts (G:=G) (x:=x)
  have := info.loss_present size
  have := info.four_of_pos (by omega)
  by_cases four : (loss G x).card = 4
  · exact info.no_four (by omega) four
  · exact info.no_five size (by omega) (by omega) bad

theorem ten_extra (size : (Z G x).card = 10) {X : Finset V}
    (sub : X ⊆ Z G x) (large : 7 ≤ X.card) (more : ∀ u ∈ X, 2 ≤ a G x u) :
    W G x + (∑ u ∈ X, ((a G x u : Int) - 2)) < 40 := by
  have dis : Disjoint (peaks G x) X := by
    refine disjoint_left.mpr ?_
    intro v hv h
    have := (mem_filter.mp hv).2.2
    have := more v h
    omega
  have ct := card_le_card (union_subset (show peaks G x ⊆ Z G x from filter_subset _ _) sub)
  rw [card_union_of_disjoint dis] at ct
  have := info.weight_adjusted sub more
  have := info.loss_present size
  have := info.four_of_pos
  omega

#print axioms eleven
#print axioms ten
#print axioms ten_extra
end Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
