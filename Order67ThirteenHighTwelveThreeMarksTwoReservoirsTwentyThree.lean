import Order67ThirteenHighTwelveThreeMarksTwoDistinctRealizedReservoirs

/-! Two distinct realized supports force private low vertices exclusive to each reservoir. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem private_roots_force_six_reservoir_difference
    (S T R : Finset (Fin 67)) (hSsub : S ⊆ H) (hTsub : T ⊆ H)
    (hRsub : R ⊆ S \ T) (hR2 : 2 ≤ R.card)
    (hPrivate : ∀ x ∈ R, 3 ≤ (highBarePrivateFiber G H x).card) :
    let DS := (lows H).filter fun l => bareContacts G S l = 0
    let DT := (lows H).filter fun l => bareContacts G T l = 0
    6 ≤ (DT \ DS).card := by
  let DS := (lows H).filter fun l => bareContacts G S l = 0
  let DT := (lows H).filter fun l => bareContacts G T l = 0
  have hDis : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Disjoint (highBarePrivateFiber G H x) (highBarePrivateFiber G H y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hlx
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp hly
    exact hxy (hUnique y (hSsub (mem_sdiff.mp (hRsub hy)).1) hyBare).symm
  have hSub : R.biUnion (highBarePrivateFiber G H) ⊆ DT \ DS := by
    intro l hl
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    obtain ⟨hlLow,hxBare,hUnique⟩ := mem_filter.mp hxl
    have hxS := (mem_sdiff.mp (hRsub hx)).1
    have hxT := (mem_sdiff.mp (hRsub hx)).2
    have hZero : bareContacts G T l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzT := (mem_filter.mp hz).1
      have hzx := hUnique z (hTsub hzT) (flipBare (mem_filter.mp hz).2)
      exact hxT (hzx ▸ hzT)
    have hPos : 0 < bareContacts G S l := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxS,flipBare hxBare⟩⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hlLow,hZero⟩,fun hlDS => by
      have hh := (mem_filter.mp hlDS).2
      omega⟩
  have hCard : 6 ≤ (R.biUnion (highBarePrivateFiber G H)).card := by
    rw [card_biUnion hDis]
    have hh := sum_le_sum hPrivate
    have hSum : (∑ _x ∈ R, (3 : Nat)) = 3 * R.card := by simp [Nat.mul_comm]
    rw [hSum] at hh
    omega
  exact hCard.trans (card_le_card hSub)

theorem three_marks_two_reservoirs_twenty_four_union
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S₁ X₁ D₁ S₂ X₂ D₂ : Finset (Fin 67), S₁ ≠ S₂ ∧
      S₁ ⊆ H ∧ G.IsIndepSet S₁ ∧ S₁.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S₁ ∧ X₁ ⊆ H \ S₁ ∧ X₁.card = 3 ∧
      (∀ x ∈ X₁, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₁) ∧
      D₁ = (lows H).filter (fun l => bareContacts G S₁ l = 0) ∧ 17 ≤ D₁.card ∧
      (∀ T ⊆ D₁, Safe G T → T.card ≤ 5) ∧
      S₂ ⊆ H ∧ G.IsIndepSet S₂ ∧ S₂.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S₂ ∧ X₂ ⊆ S₁ ∧ X₂ ⊆ H \ S₂ ∧ X₂.card = 2 ∧
      (∀ x ∈ X₂, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₂) ∧
      D₂ = (lows H).filter (fun l => bareContacts G S₂ l = 0) ∧ 16 ≤ D₂.card ∧
      (∀ T ⊆ D₂, Safe G T → T.card ≤ 5) ∧
      6 ≤ (D₁ \ D₂).card ∧ 7 ≤ (D₂ \ D₁).card ∧ 24 ≤ (D₁ ∪ D₂).card := by
  obtain ⟨S₁,X₁,D₁,S₂,X₂,D₂,hNe,hS1sub,hS1ind,hS1card,hM1,hX1sub,hX1card,hRoot1,hD1,h17,hSafe1,
    hS2sub,hS2ind,hS2card,hM2,hX2S,hX2out,hX2card,hRoot2,hD2,h16,hSafe2⟩ :=
    three_marks_two_distinct_realized_reservoirs ctx hH hAlpha hP h hm hRows
  have hX2diff : X₂ ⊆ S₁ \ S₂ := fun x hx => mem_sdiff.mpr ⟨hX2S hx,(mem_sdiff.mp (hX2out hx)).2⟩
  have h12 : 2 ≤ (S₁ \ S₂).card := by have hh := card_le_card hX2diff; omega
  have h21 : 2 ≤ (S₂ \ S₁).card := by
    have h1 := card_sdiff_add_card_inter S₁ S₂
    have h2 := card_sdiff_add_card_inter S₂ S₁
    rw [inter_comm S₂ S₁] at h2
    omega
  have hPriv21 (x : Fin 67) (hx : x ∈ S₂ \ S₁) : 3 ≤ (highBarePrivateFiber G H x).card := by
    have hxH := hS2sub (mem_sdiff.mp hx).1
    have hx8 : spokes G H x ≠ 8 := fun hh => (mem_sdiff.mp hx).2 (hM1 (mem_filter.mpr ⟨hxH,hh⟩))
    exact regular_root_three_private_lows ctx hH hAlpha h hm hRows hxH hx8
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (show 1 < X₂.card by omega)
  let Rx := D₂.filter (Bare G x)
  let Rz := D₂.filter (Bare G z)
  have hRow (p : Fin 67) (hp : p ∈ X₂) :
      (D₂.filter (Bare G p)).card = 4 ∧
        (∑ y ∈ (H \ S₂).erase p, bareContacts G (D₂.filter (Bare G p)) y) ≤ 1 := by
    obtain ⟨e,_,hn,hw,hk,hr,hCharge,heq⟩ := hRoot2 p hp
    have hh := regular_root_four_row_given_support ctx hH hAlpha hP h hm hRows e hn hw hk hr hCharge
    simpa only [heq,← hD2] using hh
  have hRx4 : Rx.card = 4 := (hRow x hx).1
  have hRz4 : Rz.card = 4 := (hRow z hz).1
  have hzOff : z ∈ (H \ S₂).erase x := mem_erase.mpr ⟨hxz.symm,hX2out hz⟩
  have hCross : bareContacts G Rx z ≤ 1 := by
    have hh := single_le_sum (f := fun y => bareContacts G Rx y)
      (fun _ _ => Nat.zero_le _) hzOff
    have hp := (hRow x hx).2
    change (∑ y ∈ (H \ S₂).erase x, bareContacts G Rx y) ≤ 1 at hp
    omega
  have hInter : (Rx ∩ Rz).card ≤ 1 := by
    have hSub : Rx ∩ Rz ⊆ Rx.filter (Bare G z) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_inter.mp hl).1,(mem_filter.mp (mem_inter.mp hl).2).2⟩
    exact (card_le_card hSub).trans hCross
  have hRowSub (p : Fin 67) (hp : p ∈ X₂) : D₂.filter (Bare G p) ⊆ D₂ \ D₁ := by
    intro l hl
    have hpS := hX2S hp
    have hPos : 0 < bareContacts G S₁ l := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨hpS,flipBare (mem_filter.mp hl).2⟩⟩
    refine mem_sdiff.mpr ⟨(mem_filter.mp hl).1,?_⟩
    intro hlD
    rw [hD1] at hlD
    have hh := (mem_filter.mp hlD).2
    omega
  have hDiff2 : 7 ≤ (D₂ \ D₁).card := by
    have hSub : Rx ∪ Rz ⊆ D₂ \ D₁ := union_subset (hRowSub x hx) (hRowSub z hz)
    have hh := card_le_card hSub
    have hp := card_union_add_card_inter Rx Rz
    omega
  have hDiff1 : 6 ≤ (D₁ \ D₂).card := by
    have hh := private_roots_force_six_reservoir_difference S₂ S₁ (S₂ \ S₁) hS2sub hS1sub (Subset.rfl) h21 hPriv21
    simpa only [← hD1,← hD2] using hh
  have hUnion : 24 ≤ (D₁ ∪ D₂).card := by
    have hh := card_sdiff_add_card D₂ D₁
    rw [union_comm D₂ D₁] at hh
    omega
  exact ⟨S₁,X₁,D₁,S₂,X₂,D₂,hNe,hS1sub,hS1ind,hS1card,hM1,hX1sub,hX1card,hRoot1,hD1,h17,hSafe1,
    hS2sub,hS2ind,hS2card,hM2,hX2S,hX2out,hX2card,hRoot2,hD2,h16,hSafe2,hDiff1,hDiff2,hUnion⟩

#print axioms private_roots_force_six_reservoir_difference
#print axioms three_marks_two_reservoirs_twenty_four_union
end Erdos151.Order67.AfterIsolation
