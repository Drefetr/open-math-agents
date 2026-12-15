import Order67G11ElevenRootSmallPairs
import Order67G11ElevenRootSmallPressure

/-! Full groups, paired contacts, and the extra cost when one of
five outsiders cannot participate in any collision. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

namespace Scarce
variable (H : Scarce G x)
include H

theorem full_cost (hy : y ∈ full G x) : (Z G x).card ≤ spent G x y := by
  have s := sum_le_sum (s:=Z G x) (fun z hz => show 1 ≤ hits G x y z from has_contact H.pure H.cap hz hy)
  rw [sum_const,smul_eq_mul,mul_one] at s
  exact s

theorem no_pairs (hy : y ∈ full G x)
    (none : ∀ u ∈ Z G x, ∀ v ∈ Z G x, ¬ Rivals G x u v) :
    2*(Z G x).card ≤ spent G x y + 3 := by
  have s := H.paired hy Subset.rfl none
  simp at s
  omega

theorem same (hy : y ∈ full G x) (tight : spent G x y ≤ (Z G x).card)
    (hz : z ∈ Z G x) : hits G x y z = 1 := by
  have low (u) (hu : u ∈ Z G x) : 1 ≤ hits G x y u := has_contact H.pure H.cap hu hy
  have rest := sum_le_sum (s := (Z G x).erase z) (fun u hu => low u (mem_of_mem_erase hu))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at rest
  unfold spent at tight
  rw [← add_sum_erase _ _ hz] at tight
  have := low z hz
  omega

theorem two_pairs (five : (Z G x).card = 5) (hy : y ∈ full G x)
    (tight : spent G x y ≤ (Z G x).card) :
    ∃ u ∈ Z G x, ∃ v ∈ Z G x, ∃ w ∈ Z G x, ∃ z ∈ Z G x,
      Rivals G x u v ∧ Rivals G x w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z := by
  have choice (z) (hz : z ∈ Z G x) : ∃ p ∈ P G x y, G.Adj z p := by
    obtain ⟨p,hp,zp,_⟩ := protect H.pure H.cap hz hy
    exact ⟨p,hp,zp⟩
  choose! f mem adj using choice
  have seen {u} (hu : u ∈ Z G x) : u ∈ users G x y (f u) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hu,H.same hy tight hu⟩,(adj u hu).symm⟩
  have collide {u v} (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v) (eq : f u = f v) :
      Rivals G x u v :=
    (H.rival hy (mem u hu) (seen hu) (eq.symm ▸ seen hv) ne).1
  have count : (P G x y).card = 3 := by rw [full_size H.pure H.cap hy,r,H.d]
  obtain ⟨u,hu,v,hv,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=f) (show (P G x y).card < (Z G x).card by omega) mem
  let R := ((Z G x).erase u).erase v
  have vv := mem_erase.mpr ⟨ne.symm,hv⟩
  have smaller : ((P G x y).erase (f u)).card < R.card := by
    unfold R
    rw [card_erase_of_mem (mem u hu),card_erase_of_mem vv,card_erase_of_mem hu,five,count]
    decide
  have remaining (w) (hw : w ∈ R) : f w ∈ (P G x y).erase (f u) := by
    obtain ⟨wv,q⟩ := mem_erase.mp hw
    obtain ⟨wu,ww⟩ := mem_erase.mp q
    refine mem_erase.mpr ⟨fun e => ?_,mem _ ww⟩
    exact (H.two_users hy (mem u hu)).not_gt (two_lt_card_iff.mpr
      ⟨w,u,v,e ▸ seen ww,seen hu,eq.symm ▸ seen hv,wu,wv,ne⟩)
  obtain ⟨w,hw,z,hz,wz,eq'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to smaller remaining
  obtain ⟨wv,q⟩ := mem_erase.mp hw
  obtain ⟨wu,ww⟩ := mem_erase.mp q
  obtain ⟨zv,q'⟩ := mem_erase.mp hz
  obtain ⟨zu,zz⟩ := mem_erase.mp q'
  exact ⟨u,hu,v,hv,w,ww,z,zz,collide hu hv ne eq,collide ww zz wz eq',
    wu.symm,zu.symm,wv.symm,zv.symm⟩

theorem extra (hz : z ∈ Z G x) (r : 2 ≤ rZ G x z)
    (a : (A G x z).card = 2) (f : (full G x).card = 7)
    (lo : (activeS G x ∩ highSet G).card ≤ 1) : 2 ≤ (bills G x z).card := by
  have fee := H.paid_hits hz
  have small := (cheap_le G z).trans (H.low_Z hz)
  have d := (load_le G x z).trans (H.degree z)
  have sub : (A G x z ∩ highSet G).card ≤ 1 := le_trans
    (card_le_card (inter_subset_inter (fun _ ha => H.live hz ha) Subset.rfl)) lo
  have h12 := H.price12 hz
  have h13 := H.price13 hz
  by_cases t : load G x z = 13
  · have := h13 t
    unfold load at *
    omega
  by_cases b : load G x z = 12
  · have := h12 b sub
    unfold load at *
    omega
  unfold load at *
  omega

theorem anchor_cost (five : (Z G x).card = 5) {b : Nat}
    (bonus : b = 0 ∨ (b = 2 ∧ (full G x).card = 7 ∧ ∃ z ∈ Z G x, (A G x z).card = 2 ∧
        2 ≤ rZ G x z ∧ ∀ u ∈ Z G x, ¬ Rivals G x z u)) :
    14*(full G x).card + (∑ y ∈ S G x, (J G x y).card) + b ≤
      2*(∑ y ∈ full G x, spent G x y) + 8*(11-(full G x).card) + 3 := by
  have cap := H.available
  have num : (activeS G x).card = 11 - (full G x).card := by
    rw [activeS,card_sdiff_of_subset (show full G x ⊆ S G x from filter_subset _ _),card_S,H.d]
  rw [num] at cap
  have := H.reserve
  have basic := H.isolated (empty_subset _) (by simp)
  rw [sum_empty,five] at basic
  rcases bonus with rfl|⟨rfl,f,z,hz,a,r,no⟩
  · omega
  by_cases lo : (activeS G x ∩ highSet G).card ≤ 1
  · have pay := H.extra hz r a f lo
    have inc := H.isolated (singleton_subset_iff.mpr hz) (fun u hu => (mem_singleton.mp hu).symm ▸ no)
    rw [sum_singleton,five] at inc
    omega
  omega

end Scarce
end Erdos151.Order67.G11.PureAnchor.Eleven
