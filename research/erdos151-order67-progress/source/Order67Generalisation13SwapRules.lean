import Order67Generalisation13SwapPair
import Order67Generalisation13SwapUnique

/-! Assemble the exchange hypotheses from the physical bounds for each private fibre. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v : Fin 67}

theorem rules_of_fibre_facts (rt : Root G v) (facts : FibreFacts G v) : Rules G v := by
  have bounds (A) (ba : Basis G v A) :=
    represented_bounds rt ba (group_unique rt ba) (facts.localCap A ba)
  have rows (A) (ba : Basis G v A) := clean_anchor rt ba (positive_score rt ba)
    (bounds A ba).2 (facts.localCap A ba)
    (fun a ha _ b s => no_pair rt facts ba ha (bounds A ba).1 b
      (by rw [represented_count (group_unique rt ba)]; exact s))
  refine ⟨rt,fun _ ba => group_unique rt ba,fun A ba => (rows A ba).1,
    fun A ba => (bounds A ba).1,fun A ba => (rows A ba).2.1,?_,?_,
    fun A ba a ha _ => facts.shared A ba a ha⟩
  · intro A ba lt
    rw [represented_count (group_unique rt ba)] at lt
    exact (rows A ba).2.2 lt
  · intro A ba a ha cl i ir ai p hp
    by_contra miss
    obtain ⟨k,hk,ak,pk⟩ := facts.shared A ba a ha p hp miss
    have unique (z) (hz : z∈G.neighborFinset v) (az : G.Adj a z) : z=i :=
      card_le_one.mp cl.2.1.le z (mem_filter.mpr ⟨hz,az⟩) i (mem_filter.mpr ⟨(mem_filter.mp ir).1,ai⟩)
    exact facts.strict A ba a ha p hp i ir ai ((unique k hk ak) ▸ pk) (fun j hj aj _ => unique j hj aj)

theorem nine_seven_of_fibre_facts (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) (x : Fin 67)
    (hx : bareDegree G x=9) (hs : 7≤(univ.filter fun y => Bare G x y ∧ bareDegree G y≤5).card)
    (facts : Root G x → FibreFacts G x) : False := by
  obtain ⟨rt,A,ba⟩ := original_nine_seven_basis hG hc hn ha hx hs
  exact swap_contradiction (rules_of_fibre_facts rt (facts rt)) ba

#print axioms rules_of_fibre_facts
#print axioms nine_seven_of_fibre_facts
end Erdos151.Order67.G13.Swap
