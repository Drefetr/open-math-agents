import Order67ThirteenHighTwelveProfileCoveredMarkDrop
import Order67ThirteenHighTwelveSuppliedProfileOriginal

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_matched_markdrop_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) {p : Profile} {cols : List (Nat × Nat)}
    (hCaps : ThreeMarkGrades p) (hCols : coverBits cols=true) (hScan : DropInterval p cols 0 8192) :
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
  have hGrade (i : Fin 13) := hFixed i (hCaps.2 i).1
  have hMark (i : Fin 13) : spokes G H (e i)=8 ↔ i.val<3 := by
    have hd := ((pop13_correct (row p.rows i)).trans (bitCount_degree rows i)).trans
      (projected_contacts (J := H) hImg hAdj i).2
    change p.d i=bareContacts G H (e i) at hd
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e i)
    rw [← (hCaps.2 i).2]
    have hb := hGrade i
    omega
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x≤5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hCard : H.card=13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hm3 := hm.trans hCaps.1
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha (show 1 ≤ (H.filter (fun v => spokes G H v=8)).card by omega)
  apply labelled_drop_profile_impossible ctx ha.le (fun _ hv => (by decide : 5 ≤ 6).trans (mem_filter.mp hv).2)
    h hImg hAdj hScan hCols rows hGrade (fun i => (by decide : 7 ≤ 8).trans (hCaps.2 i).1) hMark

#print axioms original_matched_markdrop_impossible
end Erdos151.Order67.RankTwelveProfile
