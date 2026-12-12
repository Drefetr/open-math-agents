import Order67ThirteenHighTwelveNoPSixZeroPairedOwner

/-! Exactly four active and three inactive centers occur when two hubs are paired. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_paired_active_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hAll : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    {a b : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b = 8) (hab : G.Adj a b) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let V := U \ {a,b}
    let A := X.filter fun x => 0 < bareContacts G U x
    let D := X \ A
    A.card = 4 ∧ D.card = 3 ∧
      (∀ p ∈ A, ∃ x ∈ V, Bare G x p ∧ U.filter (Bare G p) = {x} ∧
        bareDegree G p = 9 ∧ spokes G H p = 7) := by
  intro U X V A D
  have haU : a ∈ U := mem_filter.mpr ⟨ha,ha8⟩
  have hbU : b ∈ U := mem_filter.mpr ⟨hb,hb8⟩
  have hPairU : ({a,b} : Finset (Fin 67)) ⊆ U := insert_subset haU (singleton_subset_iff.mpr hbU)
  have hV4 : V.card = 4 := by
    change (U \ {a,b}).card = 4
    rw [card_sdiff_of_subset hPairU,card_pair hab.ne,show U.card = 6 from hCount]
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 6 from hCount]
  have hPure := rank_twelve_no_p_six_all_marks_pure_of_no_exception ctx hH hAlpha hP hAll
  have habB := (hPure a ha ha8).2.2 b hab
  have hbaB := (hPure b hb hb8).2.2 a hab.symm
  have haUni (x : Fin 67) (hx : x ∈ H) (hax : G.Adj a x) :=
    (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP ha ha8 hb hx habB hax).symm
  have hbUni (x : Fin 67) (hx : x ∈ H) (hbx : G.Adj b x) :=
    (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hb hb8 ha hx hbaB hbx).symm
  have hOwner (x : Fin 67) (hx : x ∈ V) :
      ∃ p ∈ A, Bare G x p ∧ U.filter (Bare G p) = {x} ∧ bareDegree G p = 9 ∧ spokes G H p = 7 := by
    obtain ⟨hxU,hxP⟩ := mem_sdiff.mp hx
    have hxa : x ≠ a := fun he => hxP (mem_insert.mpr (Or.inl he))
    have hxb : x ≠ b := fun he => hxP (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
    obtain ⟨p,hpX,hxp,hpU,hp9,hp7⟩ := rank_twelve_no_p_six_paired_leaf_owner ctx hH hAlpha hP hCount hAll ha ha8 hb hb8 hab x hxU hxa hxb
    have hPos : 0 < bareContacts G U p := by change 0 < (U.filter (Bare G p)).card; rw [hpU,card_singleton]; decide
    exact ⟨p,mem_filter.mpr ⟨hpX,hPos⟩,hxp,hpU,hp9,hp7⟩
  let f : Fin 67 → Fin 67 := fun x => if hx : x ∈ V then (hOwner x hx).choose else a
  have hf (x : Fin 67) (hx : x ∈ V) :
      f x ∈ A ∧ Bare G x (f x) ∧ U.filter (Bare G (f x)) = {x} ∧
        bareDegree G (f x) = 9 ∧ spokes G H (f x) = 7 := by
    simpa only [f,dif_pos hx] using (hOwner x hx).choose_spec
  have hImg : V.image f = A := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact (hf x hx).1
    · intro p hp
      obtain ⟨hpX,hPos⟩ := mem_filter.mp hp
      obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
      obtain ⟨x,hx⟩ := card_pos.mp hPos
      obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
      have hxa : x ≠ a := fun he => hpU (by
        have hpEq := haUni p hpH (he ▸ hpx.1.symm)
        simpa [hpEq] using hbU)
      have hxb : x ≠ b := fun he => hpU (by
        have hpEq := hbUni p hpH (he ▸ hpx.1.symm)
        simpa [hpEq] using haU)
      have hxV : x ∈ V := mem_sdiff.mpr ⟨hxU,by simp [hxa,hxb]⟩
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      have hfH := (mem_sdiff.mp (mem_filter.mp (hf x hxV).1).1).1
      have hfEq := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP
        hxH hx8 hfH hpH (hf x hxV).2.1 hpx.1.symm
      exact mem_image.mpr ⟨x,hxV,hfEq⟩
  have hInj : Set.InjOn f (V : Set (Fin 67)) := by
    intro x hx y hy he
    have hX := (hf x hx).2.2.1
    have hY := (hf y hy).2.2.1
    rw [he,hY] at hX
    exact (singleton_inj.mp hX).symm
  have hA4 : A.card = 4 := by rw [← hImg,card_image_of_injOn hInj,hV4]
  have hD3 : D.card = 3 := by
    change (X \ A).card = 3
    rw [card_sdiff_of_subset (filter_subset _ _),hX7,hA4]
  refine ⟨hA4,hD3,?_⟩
  intro p hp
  rw [← hImg] at hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact ⟨x,hx,(hf x hx).2⟩

#print axioms rank_twelve_no_p_six_paired_active_count
end Erdos151.Order67
