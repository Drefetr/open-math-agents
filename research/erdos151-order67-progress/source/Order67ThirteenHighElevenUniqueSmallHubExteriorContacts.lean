import Order67ThirteenHighElevenUniqueSmallHubLeaves
/-! Independent exterior highs see only deficient old spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_independent_exterior_contacts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hInd : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hw : w ∈ H \ insert p (H.filter (Bare G p))) :
    let S := H.filter (Bare G p)
    let D := S.filter (fun x => spokes G H x ≠ 7)
    H.filter (Bare G w) ⊆ D ∧ D.card ≤ 5 ∧ bareContacts G H w ≤ 5 ∧
      (bareDegree G w = 10 → spokes G H w = 5) := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let D := S.filter (fun x => spokes G H x ≠ 7)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hwH := (mem_sdiff.mp hw).1
  have hwp : w ≠ p := fun he => (mem_sdiff.mp hw).2 (he ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hr : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hr⟩))
  have hOld : H.filter (Bare G w) ⊆ S := by
    intro x hx
    obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
    by_contra hxS
    have hxp : x ≠ p := fun he => hNotP (he ▸ hwx)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
    exact hInd hw hxW hwx.1.ne hwx.1
  have hSub : H.filter (Bare G w) ⊆ D := by
    intro x hx
    have hxS := hOld hx
    have hxH := (mem_filter.mp hxS).1
    have hpx := (mem_filter.mp hxS).2
    have hwx := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨hxS,?_⟩
    intro hx7
    have hxnot10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hxS
    have hxnot9 : bareDegree G x ≠ 9 := fun he =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 (by omega) hUnique hxS he hx7
    have hxne : x ≠ p := hpx.1.ne.symm
    have hb := hUnique x hxH hxne
    have hrevp : Bare G x p := ⟨hpx.1.symm,fun ⟨z,hzx,hzp⟩ => hpx.2 ⟨z,hzp,hzx⟩⟩
    have hrevw : Bare G x w := ⟨hwx.1.symm,fun ⟨z,hzx,hzw⟩ => hwx.2 ⟨z,hzw,hzx⟩⟩
    have hpair : ({p,w} : Finset (Fin 67)) ⊆ H.filter (Bare G x) :=
      insert_subset (mem_filter.mpr ⟨hpH,hrevp⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hwH,hrevw⟩))
    have hcount := card_le_card hpair
    have hpw : p ≠ w := Ne.symm hwp
    rw [card_pair hpw] at hcount
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
    omega
  have hEq : bareRow G p ∩ H = S := by ext x; simp [S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq] at hHub
  have hDlow : D.card ≤ ∑ x ∈ S, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := D) (f := fun _ => (1 : ℕ)) (g := fun x => 7 - spokes G H x) (by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxH := (mem_filter.mp hxS).1
      have hn := (mem_filter.mp hx).2
      have hc := c.spokesCap x hxH
      have he : spokes G H x ≠ 8 := by
        intro he
        have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
        omega
      omega)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (filter_subset (fun x => spokes G H x ≠ 7) S) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ D, (7 - spokes G H x)) ≤ ∑ x ∈ S, (7 - spokes G H x) at hsum
    have hsmall : D.card ≤ ∑ x ∈ D, (7 - spokes G H x) := by simpa using hh
    omega
  have hD5 : D.card ≤ 5 := by omega
  have hContact : bareContacts G H w ≤ 5 := by
    have h := card_le_card hSub
    change bareContacts G H w ≤ D.card at h
    omega
  have hR : bareDegree G w = 10 → spokes G H w = 5 := by
    intro hw10
    have hNoD := rank_eleven_zero_unique_hub_independent_exterior_no_D
      c hH hAlpha hZero hpH hp11 hUnique hInd hw hw10
    have hCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hwH hw10
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) w
    rw [hrow] at hcut
    change bareContacts G H w + spokes G H w = bareDegree G w at hcut
    omega
  exact ⟨hSub,hD5,hContact,hR⟩
open Classical in
theorem rank_eleven_unique_small_hub_independent_exterior_ten_saturation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hInd : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hw : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10) :
    let D := (H.filter (Bare G p)).filter (fun x => spokes G H x ≠ 7)
    spokes G H w = 5 ∧ D.card = 5 ∧ H.filter (Bare G w) = D := by
  intro D
  obtain ⟨hSub,hDle,hCont,hR⟩ :=
    rank_eleven_unique_small_hub_independent_exterior_contacts c hH hAlpha hpH hp11 hp2 hUnique hInd hw
  change H.filter (Bare G w) ⊆ D at hSub
  change D.card ≤ 5 at hDle
  have hw5 := hR hw10
  have h5 : bareContacts G H w = 5 := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) w
    rw [hrow] at hcut
    change bareContacts G H w + spokes G H w = bareDegree G w at hcut
    omega
  have hN5 : (H.filter (Bare G w)).card = 5 := h5
  have hDge := card_le_card hSub
  have hD5 : D.card = 5 := by omega
  refine ⟨hw5,hD5,?_⟩
  exact eq_of_subset_of_card_le hSub (by omega)
#print axioms rank_eleven_unique_small_hub_independent_exterior_ten_saturation
#print axioms rank_eleven_unique_small_hub_independent_exterior_contacts
end Erdos151.Order67
