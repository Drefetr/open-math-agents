import Order67ThirteenHighTwelveDiscardGraphTransfer
import Order67ThirteenHighTwelveSuppliedProfileOriginal

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_discard_table_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) {p : Profile} {t : DiscardTable}
    (hStatic : DiscardStatic p t) (hScan : DiscardInterval p t 0 8192) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    Realizes G H p → False := by
  intro H hMatch
  obtain ⟨hm,e,hImg,hR,hUpper,hFixed⟩ := hMatch
  let F : SimpleGraph (Fin 13) :=
    { Adj := fun i j => Bare G (e i) (e j)
      symm := ⟨fun _ _ => RankTwelveCrossing.flipBare⟩
      loopless := ⟨fun _ hh => hh.1.ne rfl⟩ }
  have hAdj (i j : Fin 13) : F.Adj i j ↔ Bare G (e i) (e j) := Iff.rfl
  have rows : RowsFor (fun j => row p.rows j) F := hR
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x≤5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hCard : H.card=13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : e 0 ∈ H := hImg ▸ mem_map.mpr ⟨0,mem_univ _,rfl⟩
  have hd := ((pop13_correct (row p.rows 0)).trans (bitCount_degree rows 0)).trans
    (projected_contacts (J := H) hImg hAdj 0).2
  change p.d 0 = bareContacts G H (e 0) at hd
  have hb := hFixed 0 hStatic.1.ge
  have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e 0)
  have hs8 : spokes G H (e 0)=8 := by have := hStatic.1; have := hStatic.2.1; omega
  have hpos : 0 < (H.filter fun v => spokes G H v=8).card := card_pos.mpr ⟨e 0,mem_filter.mpr ⟨hxH,hs8⟩⟩
  have hIso := AfterIsolation.original_graph_after_isolation hG hc hn ha hpos
  exact discard_table_excludes_labeled_graph ctx ha.le (fun _ hv => (by decide : 5≤6).trans (mem_filter.mp hv).2)
    hIso hImg hAdj hStatic hScan rows hUpper hFixed

#print axioms original_discard_table_impossible
end Erdos151.Order67.RankTwelveProfile
