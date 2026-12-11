import Order67ThirteenHighTwelveNoPTenMixedTwoTripleLowsRound4
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_four_triple_lows_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    let L := X.biUnion F
    let T := (lows H).filter (fun l => bareContacts G L l = 3)
    4 ≤ T.card := by
  intro U X F L T
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  change L.card = 6 ∧ _ at hSix
  have hEach : ∀ u ∈ L, 2 ≤ bareContacts G T u := by
    intro u huL
    obtain ⟨p,hpX,hupF⟩ := mem_biUnion.mp huL
    have hpH := (mem_sdiff.mp hpX).1
    have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
    have huU := (mem_filter.mp hupF).1
    have hup := flipBare (mem_filter.mp hupF).2
    obtain ⟨J,q,hq,r,hr,z,hz,hqr,hQ,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hqz,hrz,hD2,hTriple⟩ :=
      rank_twelve_no_p_ten_mixed_two_triple_lows_round4 ctx hH hAlpha hP h10
        (mem_filter.mp huU).1 (mem_filter.mp huU).2 hpH hp8 hup
    let D := ((lows H).filter (Bare G u) \ J).erase z
    have hSub : D ⊆ T.filter (Bare G u) := by
      intro l hl
      have hlD := (mem_erase.mp hl).2
      have hlC := (mem_sdiff.mp hlD).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hlC).1,hTriple l hl⟩,(mem_filter.mp hlC).2⟩
    have hh := card_le_card hSub
    change D.card = 2 at hD2
    change D.card ≤ bareContacts G T u at hh
    omega
  have hSum : 12 ≤ ∑ u ∈ L, bareContacts G T u := by
    have hh := sum_le_sum (fun u hu => hEach u hu)
    simpa [hSix.1] using hh
  have hSwap : (∑ u ∈ L, bareContacts G T u) = ∑ l ∈ T, bareContacts G L l :=
    sum_bareContacts_comm L T
  have hEq : (∑ l ∈ T, bareContacts G L l) = 3 * T.card := by
    calc
      _ = ∑ l ∈ T, 3 := by
        apply sum_congr rfl
        intro l hl
        exact (mem_filter.mp hl).2
      _ = 3 * T.card := by simp [Nat.mul_comm]
  omega
#print axioms rank_twelve_no_p_ten_mixed_four_triple_lows_round4
end Erdos151.Order67
