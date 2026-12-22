import Order67ThirteenHighTenFiveSharedAnchorTerra

/-! At most four outside lows can use a fixed bare high anchor and another high. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_high_anchor_other_high_at_most_four {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x a : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) (hx5 : bareContacts G H x=5)
    (haJ : a∈bareRow G x∩H)
    (hCap : ∀ u∈lows H \ bareRow G x, ordinaryContacts G (bareRow G x) u≤2) :
    let J := bareRow G x
    let P := J∩H
    let C := (lows H \ J).filter fun u => Bare G a u ∧ ∃ b∈P.erase a, G.Adj u b
    C.card≤4 := by
  intro J P C
  let f := fun u => (P.filter (G.Adj u)).erase a
  have hPc : P.card=5 := (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans hx5
  have haP : a∈P := haJ
  have hPsub : P⊆J := inter_subset_left
  have hPair (u : Fin 67) (hu : u∈C) :
      (P.filter (G.Adj u)).card=2 := by
    obtain ⟨hu,hab,b,hb,hub⟩ := mem_filter.mp hu
    have haC : a∈P.filter (G.Adj u) := mem_filter.mpr ⟨haP,hab.1.symm⟩
    have hbC : b∈P.filter (G.Adj u) := mem_filter.mpr ⟨(mem_erase.mp hb).2,hub⟩
    have hba : b≠a := (mem_erase.mp hb).1
    have hSub : ({a,b} : Finset (Fin 67))⊆P.filter (G.Adj u) := insert_subset haC (singleton_subset_iff.mpr hbC)
    have lo := card_le_card hSub
    have hi := (card_le_card (filter_subset_filter (G.Adj u) hPsub)).trans (hCap u hu)
    simp [Ne.symm hba] at lo
    omega
  have hMap (u : Fin 67) (hu : u∈C) : f u∈(P.erase a).powersetCard 1 := by
    apply mem_powersetCard.mpr
    constructor
    · intro z hz
      obtain ⟨za,hz⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨za,(mem_filter.mp hz).1⟩
    · have haC : a∈P.filter (G.Adj u) := by
        have huBare := (mem_filter.mp hu).2.1
        exact mem_filter.mpr ⟨haP,huBare.1.symm⟩
      dsimp [f]
      rw [card_erase_of_mem haC,hPair u hu]
  have hInj : Set.InjOn f C := by
    intro u hu v hv huv
    by_contra hne
    obtain ⟨hu0,hua,b,hb,hub⟩ := mem_filter.mp hu
    obtain ⟨hv0,hva,_⟩ := mem_filter.mp hv
    have hbF : b∈f u := mem_erase.mpr ⟨(mem_erase.mp hb).1,mem_filter.mpr ⟨(mem_erase.mp hb).2,hub⟩⟩
    rw [huv] at hbF
    have hvb : G.Adj v b := (mem_filter.mp (mem_erase.mp hbF).2).2
    have hbP : b∈P := (mem_erase.mp hb).2
    have hbJ : b∈J∩H := hbP
    have hba : b≠a := (mem_erase.mp hb).1
    exact five_high_shared_anchor_pair_impossible ctx ha hx10 hx5 haJ hbJ (Ne.symm hba)
      (mem_sdiff.mp hu0).1 (mem_sdiff.mp hv0).1 (mem_sdiff.mp hu0).2 (mem_sdiff.mp hv0).2 hne
      hua hva hub hvb (hCap u hu0) (hCap v hv0)
  have bound := card_le_card_of_injOn f hMap hInj
  have hc : ((P.erase a).powersetCard 1).card=4 := by
    rw [card_powersetCard,card_erase_of_mem haP,hPc]
    decide
  omega

#print axioms five_high_anchor_other_high_at_most_four
end Erdos151.Order67.RankTenJoint
