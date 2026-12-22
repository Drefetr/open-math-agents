import Order67ThirteenHighElevenZeroSixSpokeNineSixNarrowSlot
import Order67ThirteenHighElevenZeroSixSpokeEightSixDegree
import Order67PrivateGroups

/-! Two pure grade-nine old spokes cannot coexist with an eight-six old spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (fiber fiber_contact fiber_private fiber_card_le_two sum_fiber_sizes oneContact ordinaryContacts)

open Classical in
theorem rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 6)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hS : bareRow G u ∩ H = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hxP : PureAt G x) (hyP : PureAt G y)
    (hz8 : bareDegree G z = 8) : 11 ≤ G.degree z := by
  by_contra! hzD
  let A := bareRow G u
  let S := A ∩ H
  let L := A \ H
  let O := univ \ A
  let F (a : Fin 67) := (fiber G A O a).card
  have hSA : S ⊆ A := inter_subset_left
  have hAS : S = {x,y,z} := hS
  have hzS : z ∈ S := hAS.symm ▸ (by simp : z ∈ ({x,y,z} : Finset (Fin 67)))
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hS3 : S.card = 3 := by
    rw [hAS,card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
  have hL6 : L.card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at h
    omega
  obtain ⟨hDom,hPair⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry c hH hAlpha hSp hGrade hu hu9 hu6
  have hOld : (S.filter (fun a => bareDegree G a = 9)).card ≤ 2 := by
    have hSub : S.filter (fun a => bareDegree G a = 9) ⊆ ({x,y} : Finset (Fin 67)) := by
      rw [hAS]
      intro a ha
      obtain ⟨haS,ha9⟩ := mem_filter.mp ha
      simp only [mem_insert,mem_singleton] at haS
      rcases haS with rfl | rfl | rfl
      · simp
      · simp
      · omega
    exact (card_le_card hSub).trans_eq (card_pair hxy)
  have hL (a : Fin 67) (ha : a ∈ L) : F a ≤ 2 :=
    rank_eleven_six_spoke_nine_six_low_slot_two_of_old_grade_eight c hH hAlpha hSp hGrade
      hu hu9 hu6 (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 hOld
  have hHS (a : Fin 67) (ha : a ∈ S) : G.IsClique (fiber G A O a : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hn
    have hxP := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyP := fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
    exact (hPair a (hSA ha) x y hxP hyP hne hn).1 (mem_inter.mp ha).2
  have hPureCap (a : Fin 67) (ha : a ∈ S) (hp : PureAt G a) : F a ≤ 1 := by
    apply card_le_one.mpr
    intro b hb d hd
    by_contra hne
    have hadj := hHS a ha hb hd hne
    exact (hp b (fiber_contact hb).2.symm).2 ⟨d,(fiber_contact hd).2,hadj.symm⟩
  have hxS : x ∈ S := hAS.symm ▸ (by simp : x ∈ ({x,y,z} : Finset (Fin 67)))
  have hyS : y ∈ S := hAS.symm ▸ (by simp : y ∈ ({x,y,z} : Finset (Fin 67)))
  have hX := hPureCap x hxS hxP
  have hY := hPureCap y hyS hyP
  have hZ : F z ≤ 2 := fiber_card_le_two c.fourFree (hHS z hzS)
  have hSlots := sum_sdiff (f := F) hSA
  rw [sdiff_inter_self_left] at hSlots
  have hHighSlots : ∑ a ∈ S, F a ≤ 4 := by
    rw [hAS,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton]
    omega
  have hLowSlots := sum_le_sum hL
  rw [sum_const,smul_eq_mul,hL6] at hLowSlots
  have hFSum : ∑ a ∈ A, F a = (oneContact G A O).card := sum_fiber_sizes G A O
  have hUP : (oneContact G A O).card ≤ 16 := by
    change (∑ a ∈ L, F a) + (∑ a ∈ S, F a) = ∑ a ∈ A, F a at hSlots
    omega
  have hPureDegree (a : Fin 67) (hp : PureAt G a) (h9 : bareDegree G a = 9) : G.degree a = 9 := by
    have he : G.neighborFinset a = bareRow G a := by
      ext b
      simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
      exact ⟨hp b,fun h => h.1⟩
    rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card,h9]
  have hHighDegrees : ∑ a ∈ S, G.degree a ≤ 28 := by
    rw [hAS,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton,
      hPureDegree x hxP hx9,hPureDegree y hyP hy9]
    omega
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hLowDegrees := sum_le_sum (s := L) (g := fun _ => 13)
    (fun a _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe a)
  rw [sum_const,smul_eq_mul,hL6] at hLowDegrees
  have hPart := sum_sdiff (f := fun a => G.degree a) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hPart
  change (∑ a ∈ L, G.degree a) + (∑ a ∈ S, G.degree a) = ∑ a ∈ A, G.degree a at hPart
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hU : ordinaryContacts G A u = 9 := by
    change (A.filter (G.Adj u)).card = 9
    rw [(filter_eq_self (s := A)).mpr (fun a ha => (mem_filter.mp ha).2.1),hA9]
  have hEx := single_le_sum (s := O) (f := fun a => ordinaryContacts G A a - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ a ∈ A, G.degree a) + (oneContact G A O).card =
    2 * (67 - A.card) + ∑ a ∈ O, (ordinaryContacts G A a - 2) at hLedger
  omega

open Classical in
theorem rank_eleven_six_spoke_nine_six_no_two_pure_and_eight_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 6)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hS : bareRow G u ∩ H = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hxP : PureAt G x) (hyP : PureAt G y)
    (hz8 : bareDegree G z = 8) (hz6 : spokes G H z = 6) : False := by
  have hlo := rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
    c hH hAlpha hSp hGrade hu hu9 hu6 hS hxy hxz hyz hx9 hy9 hxP hyP hz8
  have hzIn : z ∈ bareRow G u ∩ H := hS.symm ▸ (by simp : z ∈ ({x,y,z} : Finset (Fin 67)))
  have hhi := rank_eleven_six_spoke_eight_six_degree_le_ten
    c hH hAlpha hSp hGrade (mem_inter.mp hzIn).2 hz8 hz6
  omega

#print axioms rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
#print axioms rank_eleven_six_spoke_nine_six_no_two_pure_and_eight_six
end Erdos151.Order67
