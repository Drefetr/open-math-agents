import Order67ThirteenHighElevenSevenEnlarge

/-! Any vertex that can extend the bare row of an (8,7) high must itself be high. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x y : Fin 67}

theorem seven_companion_high (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (hx : x∈H) (g : bareDegree G x=8) (s : spokes G H x=7)
    (ny : y∉bareRow G x) (miss : ∀ z∈bareRow G x, ¬G.Adj y z) : y∈H := by
  let A := bareRow G x
  let J := insert y A
  have size : J.card=9 := by
    have a : A.card=8 := (TwelveHighUpper.bare_row_card x).trans g
    rw [show J=insert y A from rfl,card_insert_of_notMem ny,a]
  have ind : G.IsIndepSet J := indep_insert_of_misses (TwelveHighUpper.bare_row_independent x) miss
  have low : 7≤bareContacts G (J \ H) x := by
    rw [←s]
    apply card_le_card
    intro z hz
    obtain ⟨l,b⟩ := mem_filter.mp hz
    have za : z∈A := mem_filter.mpr ⟨mem_univ _,b⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem za,(mem_sdiff.mp l).2⟩,b⟩
  have two := (seven_enlarge c hH ha cut ind size hx low).1
  by_contra n
  have eq : J∩H=bareRow G x∩H := by
    ext z
    simp only [J,A,mem_inter,mem_insert]
    grind
  rw [eq] at two
  have := bare_row_cut (G:=G) (H:=H) x
  omega

theorem seven_marked_high (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (hx : x∈H) (g : bareDegree G x=8) (s : spokes G H x=7)
    (xy : G.Adj x y) (nb : ¬Bare G x y) : y∈H :=
  seven_companion_high c hH ha cut hx g s (fun h => nb (mem_filter.mp h).2)
    fun z hz yz => (mem_filter.mp hz).2.2 ⟨y,xy.symm,yz⟩

#print axioms seven_companion_high
#print axioms seven_marked_high
end Erdos151.Order67.ElevenSlack
