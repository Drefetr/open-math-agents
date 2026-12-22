import Order67ThirteenHighTwelveNoPTenMixedFourTripleLowsRound4
/-! Saturated rows cannot select five leaves of the three stars. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_five_leaves_impossible_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hCap : ∀ l ∉ H, bareContacts G (J ∩ H) l ≤ 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    let L := X.biUnion F
    (J ∩ L).card ≤ 4 := by
  intro U X F L
  let T := (lows H).filter (fun l => bareContacts G L l = 3)
  have hT : 4 ≤ T.card := rank_twelve_no_p_ten_mixed_four_triple_lows_round4 ctx hH hAlpha hP h10
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  change L.card = 6 ∧ _ at hSix
  have hLH : L ⊆ H := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (mem_filter.mp hx).1).1
  by_contra hBad
  have hDiff : (L \ J).card ≤ 1 := by
    have hh := card_sdiff_add_card_inter L J
    rw [inter_comm L J] at hh
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < T.card)
  have htH : t ∉ H := (mem_sdiff.mp (mem_filter.mp ht).1).2
  have ht3 : bareContacts G L t = 3 := (mem_filter.mp ht).2
  have hExist : ∃ a, a ∈ L \ J := by
    by_contra h
    have hSub : L.filter (Bare G t) ⊆ (J ∩ H).filter (Bare G t) := by
      intro a ha
      have haL := (mem_filter.mp ha).1
      have haJ : a ∈ J := by
        by_contra hn
        exact h ⟨a,mem_sdiff.mpr ⟨haL,hn⟩⟩
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨haJ,hLH haL⟩,(mem_filter.mp ha).2⟩
    have hh := card_le_card hSub
    change bareContacts G L t ≤ bareContacts G (J ∩ H) t at hh
    have hc := hCap t htH
    omega
  obtain ⟨a,ha⟩ := hExist
  have haL := (mem_sdiff.mp ha).1
  have hSingleton : L \ J ⊆ {a} := by
    intro b hb
    have hh : b = a := by
      by_contra hne
      have hs : ({a,b} : Finset (Fin 67)) ⊆ L \ J := by
        intro c hc
        simp only [mem_insert,mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      have hc := card_le_card hs
      have hab : a ≠ b := Ne.symm hne
      simp [hab] at hc
      omega
    simpa [hh]
  have hMeet : ∀ t ∈ T, Bare G a t := by
    intro t ht
    by_contra hn
    have htH : t ∉ H := (mem_sdiff.mp (mem_filter.mp ht).1).2
    have ht3 : bareContacts G L t = 3 := (mem_filter.mp ht).2
    have hSub : L.filter (Bare G t) ⊆ (J ∩ H).filter (Bare G t) := by
      intro b hb
      have hbL := (mem_filter.mp hb).1
      have hbJ : b ∈ J := by
        by_contra hbJ
        have hba := mem_singleton.mp (hSingleton (mem_sdiff.mpr ⟨hbL,hbJ⟩))
        subst b
        exact hn (flipBare (mem_filter.mp hb).2)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hbJ,hLH hbL⟩,(mem_filter.mp hb).2⟩
    have hh := card_le_card hSub
    change bareContacts G L t ≤ bareContacts G (J ∩ H) t at hh
    have hc := hCap t htH
    omega
  obtain ⟨p,hpX,haF⟩ := mem_biUnion.mp haL
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
  have haU := (mem_filter.mp haF).1
  obtain ⟨K,q,hq,r,hr,z,hz,hqr,hQ,hK,hK12,hKX,hK6,hD3,hSel,hNoEx,hqz,hrz,hD2,hTriple⟩ :=
    rank_twelve_no_p_ten_mixed_two_triple_lows_round4 ctx hH hAlpha hP h10
      (mem_filter.mp haU).1 (mem_filter.mp haU).2 hpH hp8 (flipBare (mem_filter.mp haF).2)
  have hpF2 : (F p).card = 2 := hSix.2.2.1 p hpX
  have hTSub : T ⊆ (lows H).filter (Bare G a) \ K := by
    intro t ht
    have htH : t ∉ H := (mem_sdiff.mp (mem_filter.mp ht).1).2
    have ht3 : bareContacts G L t = 3 := (mem_filter.mp ht).2
    have hOther : ∃ b ∈ L \ F p, Bare G b t := by
      by_contra hn
      have hSub : L.filter (Bare G t) ⊆ F p := by
        intro b hb
        have hbL := (mem_filter.mp hb).1
        by_contra hbF
        exact hn ⟨b,mem_sdiff.mpr ⟨hbL,hbF⟩,flipBare (mem_filter.mp hb).2⟩
      have hh := card_le_card hSub
      change bareContacts G L t ≤ (F p).card at hh
      omega
    obtain ⟨b,hb,hbt⟩ := hOther
    have hbK := (mem_inter.mp (hSel hb)).1
    have htK : t ∉ K := by
      intro htK
      exact hK hbK htK hbt.1.ne hbt.1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1,hMeet t ht⟩,htK⟩
  have hh := card_le_card hTSub
  omega
#print axioms rank_twelve_no_p_ten_mixed_five_leaves_impossible_round4
end Erdos151.Order67
