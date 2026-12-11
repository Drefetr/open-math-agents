import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowMarkSelectedCrossingRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRaw73RemainingExcessRound4
/-! A two-low mark selected at the existing successor forces a width-seven crossing. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K J B S : Finset (Fin 67)} {v z y b0 : Fin 67}
private theorem flip_bare_mark_cross {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨r,hra,hrb⟩ => h.2 ⟨r,hrb,hra⟩⟩
open Classical in
theorem thirteen_ten_two_low_selected_width_seven_crossing_round4
    (hAlpha : G.indepNum = 10) (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hBL : B ⊆ K \ H) (hB2 : B.card = 2)
    (hzH : z ∈ H) (hzK : z ∉ K) (hzJ : z ∈ J)
    (hvH : v ∈ H) (hvJ : v ∉ J)
    (hZB : ∀ b ∈ B, Bare G z b) (hVB : ∀ b ∈ B, Bare G v b)
    (hb0J : b0 ∈ J) (hb0H : b0 ∉ H) (hvb0 : Bare G v b0)
    (hyH : y ∈ H) (hSH : S ⊆ H)
    (hBudget : (∑ t ∈ (univ \ insert v (J.erase b0)) \ insert y S,
      (bareContacts G (insert v (J.erase b0)) t - 2)) ≤ 2) :
    let I := insert v (J.erase b0)
    ∃ x ∈ (J \ K).erase z, ∃ b ∈ B,
      G.Adj x b ∧ ¬ G.Adj v x ∧ ¬ G.Adj z x ∧ x ∈ I ∧
      (Bare G x b → 3 ≤ bareContacts G I b ∧
        (∑ t ∈ ((univ \ I) \ insert y S).erase b, (bareContacts G I t - 2)) ≤ 1) := by
  intro I
  have hBK : B ⊆ K := hBL.trans sdiff_subset
  obtain ⟨hBnoJ,x,hx,b,hb,hxb,hvx,hzx⟩ :=
    thirteen_ten_two_low_mark_selected_extra_crossing_round4 hAlpha hK hK10 hJ hJ10 hBK hB2 hzK hzJ hZB hVB
  have hxJ := (mem_sdiff.mp (mem_erase.mp hx).2).1
  have hxz : x ≠ z := (mem_erase.mp hx).1
  have hxb0 : x ≠ b0 := by
    intro he
    subst x
    exact hvx hvb0.1
  have hxI : x ∈ I := mem_insert_of_mem (mem_erase.mpr ⟨hxb0,hxJ⟩)
  have hzb0 : z ≠ b0 := fun he => hb0H (he ▸ hzH)
  have hzI : z ∈ I := mem_insert_of_mem (mem_erase.mpr ⟨hzb0,hzJ⟩)
  have hvI : v ∈ I := mem_insert_self _ _
  have hvz : v ≠ z := fun he => hvJ (he ▸ hzJ)
  have hvxNe : v ≠ x := fun he => hvJ (he ▸ hxJ)
  have hbH : b ∉ H := (mem_sdiff.mp (hBL hb)).2
  have hbJ : b ∉ J := (mem_sdiff.mp (hBnoJ hb)).2
  have hbI : b ∉ I := by
    intro hbI
    change b ∈ insert v (J.erase b0) at hbI
    rcases mem_insert.mp hbI with he | he
    · exact hbH (he ▸ hvH)
    · exact hbJ (mem_of_mem_erase he)
  have hby : b ≠ y := fun he => hbH (he ▸ hyH)
  have hbS : b ∉ S := fun h => hbH (hSH h)
  let E := (univ \ I) \ insert y S
  let f : Fin 67 → Nat := fun t => bareContacts G I t - 2
  have hbE : b ∈ E := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hbI⟩,by simp [hby,hbS]⟩
  refine ⟨x,hx,b,hb,hxb,hvx,hzx,hxI,?_⟩
  intro hxbBare
  have hSub : ({v,z,x} : Finset (Fin 67)) ⊆ I.filter (Bare G b) := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hvI,flip_bare_mark_cross (hVB b hb)⟩
    · exact mem_filter.mpr ⟨hzI,flip_bare_mark_cross (hZB b hb)⟩
    · exact mem_filter.mpr ⟨hxI,flip_bare_mark_cross hxbBare⟩
  have h3 : ({v,z,x} : Finset (Fin 67)).card = 3 := by simp [hvz,hvxNe,Ne.symm hxz]
  have hh := card_le_card hSub
  rw [h3] at hh
  change 3 ≤ bareContacts G I b at hh
  have hbEx : 1 ≤ f b := by dsimp [f]; omega
  have hErase := sum_erase_add E f hbE
  change (∑ t ∈ E, f t) ≤ 2 at hBudget
  refine ⟨hh,?_⟩
  change (∑ t ∈ E.erase b, f t) ≤ 1
  omega
#print axioms thirteen_ten_two_low_selected_width_seven_crossing_round4
end
end Erdos151.Order67.ElevenHighThirteen
