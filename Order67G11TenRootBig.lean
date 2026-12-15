import Order67G11TenRootPeaks

/-! Every vertex of weight six sees at least five units of loss in
its complementary link. A vertex with large loss cannot belong to
every such link, since its complementary degree is at most eight. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem outside (lo : 15 ≤ (Z G x).card) (g : 11 ≤ gap)
    (hz : z ∈ Z G x)
    (test : 5*((Z G x).card : Int) + h G x z + w G x z - 5 < W G x) :
    ∃ v ∈ (Z G x).erase z, v ∉ link G x z ∧ w G x v = 6 := by
  by_contra! no
  have rate (v) (hv : v ∈ (Z G x).erase z) :
      w G x v ≤ 5 + (if v ∈ link G x z then 1 else 0) := by
    have := (C.regular (by omega) g v (mem_of_mem_erase hv)).1
    split
    · omega
    next missed =>
      have := no v hv missed
      omega
  have cut : ((Z G x).erase z).filter (· ∈ link G x z) = link G x z := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨(show link G x z ⊆ (Z G x).erase z from filter_subset _ _) h,h⟩⟩
  have s := sum_le_sum rate
  rw [sum_add_distrib,← sum_filter,cut,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_erase_of_mem hz] at s
  unfold W h at test
  rw [← add_sum_erase _ _ hz] at test
  omega

theorem link_loss (lo : 15 ≤ (Z G x).card) (g : 11 ≤ gap)
    (hv : v ∈ Z G x) (six : w G x v = 6) {d : Int}
    (loss : ∀ u ∈ link G x v, 6-w G x u ≥ d*((a G x u : Int)-2))
    (pos : 0 ≤ d) : 5*d ≤ ∑ u ∈ link G x v, (6-w G x u) := by
  have e := (C.regular (by omega) g v hv).2 six
  have hi := (C.high hv (by omega)).2.2 e
  have b := sum_le_sum loss
  rw [← mul_sum,sum_sub_distrib,← Nat.cast_sum,sum_const,nsmul_eq_mul] at b
  unfold h at e
  rw [e] at b
  rw [mul_comm 5]
  exact le_trans (mul_le_mul_of_nonneg_left (by omega) pos) b

theorem separate (lo : 15 ≤ (Z G x).card) (g : 11 ≤ gap)
    (z) (hz : z ∈ Z G x)
    (test : 5*((Z G x).card : Int) + h G x z + w G x z - 5 < W G x) :
    11 - w G x z ≤ 6*((Z G x).card : Int) - W G x := by
  obtain ⟨v,vz,out,six⟩ := C.outside lo g hz test
  have sv := mem_of_mem_erase vz
  have first := C.link_loss lo g sv six (d:=1) (fun u hu => by
    have := C.bound (link_subset G x v hu)
    unfold w
    omega) (by decide)
  have sub : link G x v ⊆ (Z G x).erase z := by
    intro u hu
    refine mem_erase.mpr ⟨?_,link_subset _ _ _ hu⟩
    rintro rfl
    exact out (reverse_link sv hu)
  have rest := sum_le_sum_of_subset_of_nonneg sub
    (f:=fun u => 6 - w G x u)
    (fun u hu _ => sub_nonneg.mpr (C.regular (by omega) g u (mem_of_mem_erase hu)).1)
  have whole : (∑ u ∈ Z G x, (6-w G x u)) = 6*((Z G x).card : Int) - W G x := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm,W]
  rw [← add_sum_erase _ _ hz] at whole
  omega

theorem big_impossible (g : 11 ≤ gap) (lo : 13 ≤ (Z G x).card) : False := by
  have big := C.large lo g
  obtain ⟨top,_,_,w15,w16,w17⟩ := C.band g lo
  have enough : 6*((Z G x).card : Int) - W G x ≤ 9 := by omega
  have low (z) (hz : z ∈ Z G x) : 2 ≤ w G x z := by
    by_contra! bad
    have := C.bound hz
    have := C.separate big g z hz (by omega)
    omega
  have inc (u) (hu : u ∈ Z G x) : 6-w G x u ≥ 2*((a G x u : Int)-2) := by
    have up := C.bound hu
    by_cases n : (Z G x).card = 15
    · have small := low u hu
      unfold w at small ⊢
      by_cases b : 7 ≤ h G x u
      · have q := (C.high hu b).1
        unfold w at q
        omega
      omega
    have := C.separate big g u hu (by
      have := (C.regular lo g u hu).1
      omega)
    unfold w at this ⊢
    omega
  have peak : ∃ v ∈ Z G x, w G x v = 6 := by
    by_contra! no
    have s := sum_le_sum (s:=Z G x) (fun z hz => show w G x z ≤ 5 by
      have := no z hz
      have := (C.regular lo g z hz).1
      omega)
    rw [sum_const,nsmul_eq_mul] at s
    unfold W at enough
    omega
  obtain ⟨v,hv,six⟩ := peak
  have first := C.link_loss big g hv six (d:=2)
    (fun u hu => inc u (link_subset _ _ _ hu)) (by decide)
  have rest := sum_le_sum_of_subset_of_nonneg (link_subset G x v)
    (f:=fun u => 6 - w G x u) (fun u hu _ => sub_nonneg.mpr (C.regular lo g u hu).1)
  rw [sum_sub_distrib (s:=Z G x),sum_const,nsmul_eq_mul] at rest
  unfold W at enough
  omega

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
