import Order67G11TenRootRates
import Order67G11TenRootSmallEnd

/-! Weight contradictions for ten through twelve zero-contact vertices.
A private pair missing seven or eight vertices costs extra incidences
in those same vertices. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem coarse (size : (Z G x).card ≤ gap + 1) :
    3*W G x ≤ 13*((Z G x).card : Int) :=
  coarse_weight C.positive (C.low size) C.many

theorem generic_small (g : 12 ≤ gap) (lo : 10 ≤ (Z G x).card) (hi : (Z G x).card ≤ 12) :
    False := by
  have pay := C.simple_pay lo hi
  have loss := C.loss
  rcases (show (Z G x).card = 10 ∨ (Z G x).card = 11 ∨ (Z G x).card = 12 by omega)
      with h|h|h
  · have := C.payment h
    have := (C.info (by omega) (by omega)).ten h
    omega
  · have := C.payment h
    have := (C.info (by omega) (by omega)).eleven h
    omega
  · have := C.payment h
    have := C.coarse (by omega)
    omega

theorem weight_set (size : (Z G x).card ≤ gap + 1) {X : Finset (Fin 67)}
    (sub : X ⊆ Z G x) :
    W G x + (∑ z ∈ X, a G x z : Nat) ≤ 5*((Z G x).card : Int) + X.card := by
  have each (z) (hz : z ∈ Z G x) :
      w G x z + (if z ∈ X then (a G x z : Int) else 0) ≤
        5 + (if z ∈ X then (1 : Int) else 0) := by
    have := C.low size z hz
    have := C.positive z hz
    unfold w
    split <;> omega
  have t := sum_le_sum each
  have e : (Z G x).filter (· ∈ X) = X := by
    ext z
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,e,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm _ (5 : Int)] at t
  unfold W
  rw [Nat.cast_sum]
  exact t

theorem extra (g : 11 ≤ gap) (size : (Z G x).card = 10) {X : Finset (Fin 67)}
    (sub : X ⊆ Z G x) (large : 7 ≤ X.card) (more : ∀ z ∈ X, 2 ≤ a G x z) :
    W G x + (∑ z ∈ X, a G x z : Nat) < 40 + 2*(X.card : Int) := by
  have h := (C.info g (by omega)).ten_extra size sub large more
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [Nat.cast_sum]
  omega

theorem four_small (g : 11 ≤ gap) (four : Four G x)
    (lo : 10 ≤ (Z G x).card) (hi : (Z G x).card ≤ 12) : False := by
  have coarse := C.coarse (by omega)
  have pay := C.simple_pay lo hi
  have loss := C.loss
  have cut {k} (rs : Rates G x k) (kk : k ≤ 8) (ten : (Z G x).card = 10) :=
    (C.cut_pay g four ten rs kk (.inl rfl)).1 rfl
  have nextcut {k} (rs : Rates G x k) (kk : k ≤ 8) (eleven : (Z G x).card = 11) :=
    (C.cut_pay g four eleven rs kk (.inr rfl)).2 rfl
  by_cases all : ∀ y ∈ S G x, m G x y = 2 → (avoided G x y).card ≤ 7
  · have rs := C.rates all
    by_cases h : (Z G x).card = 12
    · have := C.twelve g h rs
      omega
    by_cases six : ∀ y ∈ S G x, m G x y = 2 → (avoided G x y).card ≤ 6
    · have r := C.rates six
      by_cases e : (Z G x).card = 10
      · have := (cut r (by decide) e).1 rfl
        have := (C.info g (by omega)).ten e
        omega
      have := (nextcut r (by decide) (by omega)).1 rfl
      omega
    push Not at six
    obtain ⟨y,hy,my,big⟩ := six
    have s := all y hy my
    have e : (avoided G x y).card = 7 := by omega
    have V := C.pair_view hy my
    obtain ⟨_,more,total⟩ := (C.bounds C.toRoot V).seven e
    by_cases t : (Z G x).card = 10
    · have := (cut rs (by decide) t).2.1 rfl
      have := C.extra g t V.zero big more
      omega
    have := (nextcut rs (by decide) (by omega)).2.1 rfl
    have := C.weight_set (by omega) V.zero
    omega
  push Not at all
  obtain ⟨y,hy,my,big⟩ := all
  have V := C.pair_view hy my
  have := V.small C.toRoot
  have e : (avoided G x y).card = 8 := by omega
  obtain ⟨_,more,total⟩ := (C.bounds C.toRoot V).eight e
  by_cases t : (Z G x).card = 10
  · have := (cut C.rates8 (by decide) t).2.2 rfl
    have := C.extra g t V.zero (by omega) more
    omega
  have := C.weight_set (by omega) V.zero
  by_cases j : (Z G x).card = 11
  · have := (nextcut C.rates8 (by decide) j).2.2 rfl
    omega
  have := C.payment (n:=12) (by omega)
  omega

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
