import Order67G11TenRootDemand

/-! Lower bounds on total spending. In the range of four high
anchors a separate set of four carries a tighter defect budget. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

def Rate (n k j p : Nat) : Prop :=
  (j = 0 → 2*n ≤ p+8) ∧ (j = 1 → n ≤ p+3) ∧ (j = 2 → n ≤ p+k)

def Four (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop :=
  ∃ D ⊆ S G x, D.card = 4 ∧ (∑ y ∈ D, m G x y) + 20 ≤ 2*(Z G x).card

def Rates (G : SimpleGraph (Fin 67)) (x : Fin 67) (k : Nat) : Prop :=
  ∀ y ∈ S G x, Rate (Z G x).card k (m G x y) (spent G x y)

theorem Root.rates (R : Root G x) {k : Nat}
    (lim : ∀ y ∈ S G x, m G x y = 2 → (avoided G x y).card ≤ k) :
    Rates G x k := by
  intro y hy
  have := missed G x y
  exact ⟨R.full_demand hy,fun h => by have := R.one_limit hy h; omega,
    fun h => by have := lim y hy h; omega⟩

theorem Root.rates8 (R : Root G x) : Rates G x 8 :=
  R.rates (fun _ hy my => (R.pair_view hy my).small R)

theorem Rates.pay {k n : Nat} (rs : Rates G x k) (size : (Z G x).card = n)
    {D : Finset (Fin 67)} (sub : D ⊆ S G x) {a b c : Nat}
    (pay : ∀ j p, Rate n k j p → a ≤ b*p+c*j) :
    D.card*a ≤ b*(∑ y ∈ D, spent G x y) + c*(∑ y ∈ D, m G x y) := by
  have point (y) (hy : y ∈ D) := pay (m G x y) (spent G x y) (size ▸ rs y (sub hy))
  have s := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at s
  exact s

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem simple_pay (lo : 10 ≤ (Z G x).card) (hi : (Z G x).card ≤ 12) :
    10*((Z G x).card+2) ≤ paid G x + 5*(∑ y ∈ S G x, m G x y) := by
  have e := C.rates8.pay rfl Subset.rfl (a:=(Z G x).card+2) (b:=1) (c:=5)
    (fun j p rate => by unfold Rate at rate; omega)
  rw [card_S,C.d,one_mul] at e
  exact e

theorem payment {n : Nat} (size : (Z G x).card = n) :
    (paid G x : Int) ≤ (n : Int)*(14-n) + W G x := by
  rw [← size]
  exact C.total

theorem twelve (g : 11 ≤ gap) (size : (Z G x).card = 12) (rs : Rates G x 7) :
    53 ≤ W G x := by
  have p := rs.pay size Subset.rfl (a:=27) (b:=2) (c:=9)
    (fun j p rate => by unfold Rate at rate; omega)
  rw [card_S,C.d] at p
  have l := C.loss
  have t := C.payment size
  unfold paid at t
  omega

theorem cut_pay (g : 11 ≤ gap) (four : Four G x) {n k : Nat} (size : (Z G x).card = n)
    (rs : Rates G x k) (kk : k ≤ 8) (nn : n = 10 ∨ n = 11) :
    (n = 10 → (k = 6 → 40 ≤ W G x) ∧ (k = 7 → 38 ≤ W G x) ∧ (k = 8 → 35 ≤ W G x)) ∧
    (n = 11 → (k = 6 → 48 ≤ W G x) ∧ (k = 7 → 47 ≤ W G x) ∧ (k = 8 → 44 ≤ W G x)) := by
  obtain ⟨D,sub,count,lim⟩ := four
  let Y := S G x \ D
  have card : Y.card = 6 := by unfold Y; rw [card_sdiff_of_subset sub,card_S,C.d,count]
  have l := C.loss
  have t := C.payment size
  unfold paid at t
  rw [← sum_sdiff sub] at t
  rw [← sum_sdiff sub] at l
  have left := rs.pay size sub (a:=2*n-8) (b:=1) (c:=6)
    (fun j p rate => by unfold Rate at rate; omega)
  rw [count,one_mul] at left
  have right {a b c : Nat} := rs.pay size (D:=Y) sdiff_subset (a:=a) (b:=b) (c:=c)
  constructor
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have h := right (a:=21) (b:=2) (c:=7) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      unfold Y at h
      omega
    · rintro rfl
      have h := right (a:=11) (b:=1) (c:=4) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      unfold Y at h
      omega
    · rintro rfl
      have h := right (a:=12) (b:=1) (c:=5) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      unfold Y at h
      omega
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      have rate (y) (hy : y ∈ Y) : Rate 11 6 (m G x y) (spent G x y) :=
        size ▸ rs y (mem_sdiff.mp hy).1
      have a := sum_le_sum (s:=Y) (fun y hy => show
          11 ≤ spent G x y + 3*m G x y + 2*(m G x y/2) by
        have r := rate y hy
        unfold Rate at r
        omega)
      have b := sum_le_sum (s:=Y) (fun y hy => show
          13 + 2*(m G x y/2) ≤ spent G x y + 5*m G x y by
        have r := rate y hy
        unfold Rate at r
        omega)
      simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,card] at a b
      by_contra! bad
      have h := right (a:=12) (b:=1) (c:=4) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      have sum : (∑ y ∈ Y, m G x y) = 9 ∧ (∑ y ∈ Y, spent G x y) = 36 := by
        unfold Y at h ⊢
        omega
      rw [sum.1,sum.2] at a b
      omega
    · rintro rfl
      have h := right (a:=12) (b:=1) (c:=4) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      unfold Y at h
      omega
    · rintro rfl
      have h := right (a:=13) (b:=1) (c:=5) (fun j p rate => by unfold Rate at rate; omega)
      rw [card] at h
      unfold Y at h
      omega

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
