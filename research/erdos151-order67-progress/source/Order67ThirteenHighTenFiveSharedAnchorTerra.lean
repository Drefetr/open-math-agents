import Order67ThirteenHighTenFiveDoubleLowSwapTerra

/-! Two low vertices cannot share the same bare anchor and second high contact. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_high_shared_anchor_pair_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x a b u v : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) (hx5 : bareContacts G H x=5)
    (haJ : a∈bareRow G x∩H) (hbJ : b∈bareRow G x∩H) (hab : a≠b)
    (huL : u∈lows H) (hvL : v∈lows H) (huJ : u∉bareRow G x) (hvJ : v∉bareRow G x)
    (huv : u≠v) (hau : Bare G a u) (hav : Bare G a v)
    (hub : G.Adj u b) (hvb : G.Adj v b)
    (huC : ordinaryContacts G (bareRow G x) u≤2) (hvC : ordinaryContacts G (bareRow G x) v≤2) : False := by
  let J := bareRow G x
  have pairSub (t : Fin 67) (hta : G.Adj t a) (htb : G.Adj t b) :
      ({a,b} : Finset (Fin 67))⊆J.filter (G.Adj t) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_filter.mpr ⟨(mem_inter.mp haJ).1,hta⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp hbJ).1,htb⟩
  have pairEq (t : Fin 67) (hta : G.Adj t a) (htb : G.Adj t b)
      (hc : ordinaryContacts G J t≤2) : J.filter (G.Adj t)={a,b} := by
    have hp : ({a,b} : Finset (Fin 67)).card=2 := by simp [hab]
    apply (eq_of_subset_of_card_le (pairSub t hta htb) ?_).symm
    change (J.filter (G.Adj t)).card≤({a,b} : Finset (Fin 67)).card
    rw [hp]
    exact hc
  have eu := pairEq u hau.1.symm hub huC
  have ev := pairEq v hav.1.symm hvb hvC
  have hN : ¬G.Adj u v := fun h => hav.2 ⟨u,hau.1.symm,h⟩
  have miss (t : Fin 67) (eq : J.filter (G.Adj t)={a,b}) :
      ∀ z∈(J.erase a).erase b, ¬G.Adj t z := by
    intro z hz edge
    have hzJ : z∈J := (mem_erase.mp (mem_erase.mp hz).2).2
    have hm : z∈J.filter (G.Adj t) := mem_filter.mpr ⟨hzJ,edge⟩
    rw [eq] at hm
    have hza := (mem_erase.mp (mem_erase.mp hz).2).1
    have hzb := (mem_erase.mp hz).1
    simp [hza,hzb] at hm
  exact five_high_two_low_swap_impossible ctx ha hx10 hx5 haJ hbJ hab huL hvL huJ hvJ huv hN (miss u eu) (miss v ev)

#print axioms five_high_shared_anchor_pair_impossible
end Erdos151.Order67.RankTenJoint
