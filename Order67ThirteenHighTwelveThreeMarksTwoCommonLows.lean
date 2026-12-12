import Order67ThirteenHighTwelveThreeMarksFiveRepeatedLows

/-! Two actual marks share two distinct bare low spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_two_common_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ u ∈ H, spokes G H u = 8 ∧ ∃ v ∈ H, spokes G H v = 8 ∧ u ≠ v ∧
      ∃ a ∈ lows H, ∃ b ∈ lows H, a ≠ b ∧
        Bare G u a ∧ Bare G u b ∧ Bare G v a ∧ Bare G v b := by
  let M := H.filter fun z => spokes G H z = 8
  let L := lows H
  have hRow (u : Fin 67) (hu : u ∈ M) : (L.filter (Bare G u)).card = 8 := (mem_filter.mp hu).2
  have hRepeat := three_marks_five_repeated_low_incidences ctx hH hAlpha h hm hRows
  obtain ⟨u,hu,v,hv,huv,hTwo⟩ := three_mark_repeats_two_common M L hm hRow hRepeat
  have hCard : 1 < ((L.filter (Bare G u)).filter (Bare G v)).card := by
    change 1 < bareContacts G (L.filter (Bare G u)) v
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hCard
  obtain ⟨haU,haV⟩ := mem_filter.mp ha
  obtain ⟨haL,haU⟩ := mem_filter.mp haU
  obtain ⟨hbU,hbV⟩ := mem_filter.mp hb
  obtain ⟨hbL,hbU⟩ := mem_filter.mp hbU
  exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,
    huv,a,haL,b,hbL,hab,haU,hbU,haV,hbV⟩

#print axioms three_marks_two_common_lows
end Erdos151.Order67.AfterIsolation
