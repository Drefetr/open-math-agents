import Order67G11TenRootFrames
import Order67G11PureSmall

/-! Count private incidences once from each end. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

noncomputable def paid (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  ∑ y ∈ S G x, spent G x y

theorem split_degree (hz : z ∈ Z G x) :
    h G x z + rZ G x z + 1 = (Z G x).card := by
  have eq : ((Z G x).erase z).filter (G.Adj z) = (Z G x).filter (G.Adj z) := by
    ext t
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have e := card_filter_add_card_filter_not (s := ((Z G x).erase z)) (G.Adj z)
  rw [eq,card_erase_of_mem hz] at e
  have p := card_pos.mpr (show (Z G x).Nonempty from ⟨_,hz⟩)
  unfold h link rZ
  omega

theorem Root.capacity (R : Root G x) (hz : z ∈ Z G x) :
    ((∑ y ∈ S G x, hits G x y z : Nat) : Int) ≤ 14 - ((Z G x).card : Int) + w G x z := by
  have hi := group_capacity R.h4 R.cap x z
  have eq := split_degree hz
  unfold hits w a
  omega

theorem Root.total (R : Root G x) :
    (paid G x : Int) ≤ (Z G x).card * (14 - ((Z G x).card : Int)) + W G x := by
  unfold paid spent W
  rw [sum_comm,Nat.cast_sum]
  have b := sum_le_sum fun v hv => R.capacity (z := v) hv
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  exact b

theorem Root.parts (R : Root G x) (hy : y ∈ S G x) :
    m G x y + (P G x y).card = 4 := by
  rw [m,Nat.sub_add_cancel (card_P R.pure R.cap hy),r,R.d]

theorem Root.project (R : Root G x) (hz : z ∈ Z G x) :
    (∑ y ∈ S G x, projected G x {z} y) + 10 =
      (∑ y ∈ S G x, m G x y) + ∑ y ∈ S G x, hits G x y z := by
  have each (y) (hy : y ∈ S G x) :
      projected G x {z} y + 1 = m G x y + hits G x y z := by
    have le := (R.single_view hz).remaining_le R hy
    have eq : (P G x y).filter (fun p => ¬ G.Adj z p) = remaining G x {z} y := by
      ext p
      simp [remaining]
    have e := card_filter_add_card_filter_not (s := (P G x y)) (G.Adj z)
    rw [eq] at e
    have := R.parts hy
    unfold projected hits
    omega
  have b := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_S,R.d] at b
  exact b

structure Tight (G : SimpleGraph (Fin 67)) (x : Fin 67) (gap : Nat) extends Root G x where
  loss : (∑ y ∈ S G x, m G x y) + gap ≤ 2*(Z G x).card
  bounds : LocalBound

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem price (hz : z ∈ Z G x) :
    ∃ b : Nat, Estimates G x (link G x z) b ∧
      (b : Int) + gap ≤ (Z G x).card + 4 + w G x z := by
  refine ⟨_,C.bounds C.toRoot (C.single_view hz),?_⟩
  have := C.project hz
  have := C.capacity hz
  have := C.loss
  omega

theorem many (z) (hz : z ∈ Z G x) (six : h G x z = 6) :
    4 ≤ ((link G x z).filter fun u => 2 ≤ a G x u).card := by
  exact (C.bounds C.toRoot (C.single_view hz)).six six

theorem bound (hz : z ∈ Z G x) : h G x z ≤ 8 :=
  (C.single_view hz).small C.toRoot

theorem high (hz : z ∈ Z G x) (big : 7 ≤ h G x z) :
    (2 : Int)*h G x z - 2 + gap ≤ (Z G x).card + 4 + w G x z ∧
    (∀ u ∈ link G x z, 2 ≤ a G x u) ∧
    (h G x z = 8 → 21 ≤ ∑ u ∈ link G x z, a G x u) := by
  obtain ⟨b,E,p⟩ := C.price hz
  have := C.bound hz
  rcases (show h G x z = 7 ∨ h G x z = 8 by omega) with j|j
  · obtain ⟨lo,all,_⟩ := E.seven j
    exact ⟨by omega,all,by omega⟩
  · obtain ⟨lo,all,sum⟩ := E.eight j
    exact ⟨by omega,all,fun _ => sum⟩

theorem low (small : (Z G x).card ≤ gap+1) (z) (hz : z ∈ Z G x) :
    h G x z ≤ 6 := by
  by_contra! bad
  have b := (C.high hz bad).1
  have := C.positive z hz
  unfold w at b
  omega

theorem info (g : 11 ≤ gap) (small : (Z G x).card < gap) :
    SmallInfo G x where
  h4 := C.h4
  pure := C.pure
  cap := C.cap
  d := C.d
  deflt := by have := C.loss; omega
  positive := C.positive
  bound := C.low (by omega)
  many := C.many
  prism := by
    intro z hz six two
    obtain ⟨b,E,p⟩ := C.price hz
    unfold w at p
    exact E.six_low six (by omega)

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
