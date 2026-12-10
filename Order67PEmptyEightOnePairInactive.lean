import Order67PEmptyEightTightCompanion

/-! The one-pair branch has exactly one inactive center. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_inactive_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    2 + (∑ x ∈ X, bareContacts G U x) = 8 →
    (∃ p ∈ X, bareContacts G U p = 2) →
    (X.filter (fun p => bareContacts G U p = 0)).card = 1 := by
  intro U X hInc hDouble
  let F := X.filter (fun p => bareContacts G U p = 0)
  obtain ⟨p,hp,hp2⟩ := hDouble
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (Bare G p)).card by
    change 0 < bareContacts G U p
    omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,hz₁,hz₂⟩ => hpu.2 ⟨z,hz₂,hz₁⟩⟩
  obtain ⟨_,q,J,hqp,hqX,hq0,hJX,_,_,_,_,_,_,_,_,hType,hCut⟩ :=
    noP_eight_tight_leaf_companion hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (m := 1) hInc huU hp hup (show 3 ≤ 1 + bareContacts G U p by omega)
  change J ∩ X = {p,q} at hJX
  have hqF : q ∈ F := mem_filter.mpr ⟨hqX,hq0⟩
  have hpJX : p ∈ J ∩ X := hJX.symm ▸ mem_insert_self _ _
  have hpH := (mem_sdiff.mp hp).1
  have ⟨hp9,hp7⟩ := hType p (mem_inter.mpr ⟨(mem_inter.mp hpJX).1,hpH⟩)
  have hRow : H.filter (Bare G p) = U.filter (Bare G p) := by
    symm
    apply eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _))
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he'] at he
    have hp7' := hp7 (mem_sdiff.mp hp).2
    change bareContacts G H p ≤ bareContacts G U p
    omega
  have hFsub : F ⊆ {q} := by
    intro r hrF
    by_contra hrq
    have hrq' : r ≠ q := fun h => hrq (mem_singleton.mpr h)
    obtain ⟨hrX,hr0⟩ := mem_filter.mp hrF
    obtain ⟨hrH,hrU⟩ := mem_sdiff.mp hrX
    have hrp : r ≠ p := fun h => by rw [h,hp2] at hr0; omega
    have hrJ : r ∉ J := by
      intro h
      have hr : r ∈ J ∩ X := mem_inter.mpr ⟨h,hrX⟩
      rw [hJX] at hr
      exact (mem_insert.mp hr).elim hrp (fun he => hrq he)
    have hru : r ≠ u := fun h => hrU (h.symm ▸ huU)
    have hrCut := hCut r (mem_erase.mpr ⟨hru,mem_sdiff.mpr ⟨hrH,hrJ⟩⟩)
    rw [if_neg hrU] at hrCut
    have hSub : (J ∩ H).filter (Bare G r) ⊆ {q} := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hrx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      by_cases hxU : x ∈ U
      · have hpos : 0 < bareContacts G U r := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hrx⟩⟩
        omega
      · have hxJX : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
        rw [hJX] at hxJX
        rcases mem_insert.mp hxJX with he | he
        · have hrpBare : Bare G r p := he ▸ hrx
          have hrR : r ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hrH,
            ⟨hrpBare.1.symm,fun ⟨z,hz₁,hz₂⟩ => hrpBare.2 ⟨z,hz₂,hz₁⟩⟩⟩
          rw [hRow] at hrR
          exact (hrU (mem_filter.mp hrR).1).elim
        · exact he
    have hh := card_le_card hSub
    rw [card_singleton] at hh
    change bareContacts G (J ∩ H) r ≤ 1 at hh
    omega
  have hEq : F = {q} := eq_of_subset_of_card_le hFsub (by rw [card_singleton]; exact card_pos.mpr ⟨q,hqF⟩)
  change F.card = 1
  rw [hEq,card_singleton]

#print axioms noP_eight_one_pair_inactive_unique
end Erdos151.Order67.ThirteenHighThirteen
