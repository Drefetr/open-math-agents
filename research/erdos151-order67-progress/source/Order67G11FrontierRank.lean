import Order67G11FrontierPhysical
import Order67G11FrontierMono
import Order67G11FrontierRankRegion1
import Order67G11FrontierRankRegion2
import Order67G11FrontierRankRegion3
import Order67G11FrontierRankRegion4
import Order67G11FrontierRankRegion5
import Order67G11FrontierRankRegion6
import Order67G11FrontierRankRegion7

/-! Apply the single scan at 29 highs throughout the interval from
26 to 29. The population calculation keeps the actual high count. -/
namespace Erdos151.Order67.G11.Frontier.Rank
open SimpleGraph Generalisation12.Luna
open scoped Classical

theorem coverage {K : Nat} (lo : 26 ≤ K) (hi : K ≤ 29) :
    ∀ r ∈ requirements, Covered ⟨K,21,false⟩ 0 r := by
  intro r hr
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,TwentyFive.Valid.fewer Region1.valid hi,Region1.negative K lo hi⟩
  · exact ⟨_,TwentyFive.Valid.fewer Region2.valid hi,Region2.negative K lo hi⟩
  · exact ⟨_,TwentyFive.Valid.fewer Region3.valid hi,Region3.negative K lo hi⟩
  · exact ⟨_,TwentyFive.Valid.fewer Region4.valid hi,Region4.negative K lo hi⟩
  · exact ⟨_,TwentyFive.Valid.fewer Region5.valid hi,Region5.negative K lo hi⟩
  · exact ⟨_,TwentyFive.Valid.fewer Region6.valid hi,Region6.negative K lo hi⟩

theorem colour_coverage {K : Nat} (lo : 26 ≤ K) (hi : K ≤ 29) :
    ColourCovered ⟨K,21,false⟩ 0 :=
  ⟨_,TwentyFive.Colour.Valid.fewer Region7.valid hi,rfl,Region7.negative K lo hi⟩

theorem exclude29 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (lo : 26 ≤ Erdos151.Order67.highCount G) (hi : Erdos151.Order67.highCount G ≤ 29)
    (limits : ∀ v, G.degree v + bareDegree G v ≤ 21) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have bd := bare_le_ten G limits
  have zero := no_heavy G bd
  refine exclude_of_coverage G X h4 cap ⟨Erdos151.Order67.highCount G,21,false⟩ rfl
    (contact_rank G h4 cap bd _) limits ?_ ?_ ?_ ?_
  · rw [zero]
    exact colour_coverage lo hi
  · exact le_trans (by decide : 25 ≤ 26) lo
  · rw [zero]
    simpa using hi.trans (by decide : 29 ≤ 53)
  · rw [zero]
    exact coverage lo hi

#print axioms coverage
#print axioms colour_coverage
#print axioms exclude29
end Erdos151.Order67.G11.Frontier.Rank
