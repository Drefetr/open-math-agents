import Order67ThirteenHighTwelveDiscardGraphProbe
import Order67ThirteenHighTwelveMarkedDiscardRowBound

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem mask_contains_of_and_eq {s c : Nat} {i : Fin 13}
    (he : s &&& c=c) (hc : c.testBit i=true) : s.testBit i=true := by
  have hh := congrArg (fun m : Nat => m.testBit i) he
  simpa only [Nat.testBit_and,hc,Bool.and_true] using hh

theorem discard_table_excludes_labeled_graph {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (h : AfterIsolation.Conclusion G H) (hImg : univ.map e=H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {t : DiscardTable} (hStat : DiscardStatic p t) (hScan : DiscardInterval p t 0 8192)
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (hFix : ∀ i, 8≤p.b i → bareDegree G (e i)=p.b i) : False := by
  obtain ⟨hb0,hd0,hPure,hCols,hPlans⟩ := hStat
  have hMem (i : Fin 13) : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hB0 := hFix 0 hb0.ge
  have hd := ((pop13_correct (row p.rows 0)).trans (bitCount_degree hRows 0)).trans
    (projected_contacts (J := H) hImg hAdj 0).2
  change p.d 0=bareContacts G H (e 0) at hd
  have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (e 0)
  have h8 : spokes G H (e 0)=8 := by omega
  have probe (i : Fin 13) (hi : 8≤p.b i) := discard_table_probe ctx ha hHigh hImg hAdj
    hScan hRows hCap i (hFix i hi) ((by decide : 7≤8).trans hi)
  obtain ⟨z,_,hChoose⟩ := probe 0 hb0.ge
  obtain ⟨a,ha0,hS,hn,hPay,hRet⟩ := hChoose rfl
  obtain ⟨hOut,hMany,hReq,hPair⟩ := hPlans a ha0
  let P := univ.filter (fun i : Fin 13 => a.requested.testBit i=true)
  let Q := P.map e
  have hQH : Q ⊆ H := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact hMem i
  have hxQ : e 0 ∉ Q := by
    intro hv
    obtain ⟨i,hi,he⟩ := mem_map.mp hv
    obtain rfl := e.injective he
    exact Bool.noConfusion ((mem_filter.mp hi).2.symm.trans hOut)
  suffices hCount : Q.card + (RankElevenLowIncidence.retained G H z.J (e 0)).card ≤ 8 by
    have hCard : Q.card=pop13 a.requested := by
      rw [show Q=P.map e from rfl,card_map,pop13_correct,bitCount_eq_card]
    change p.b 0 - (a.n-p.b 0) - pop13 (row p.rows 0 &&& a.s) ≤ (RankElevenLowIncidence.retained G H z.J (e 0)).card at hRet
    rw [hb0] at hRet
    rw [hCard] at hCount
    exact (Nat.not_lt_of_ge ((Nat.add_le_add_left hRet _).trans hCount)) hMany
  apply RankTwelveMask.marked_discard_row_bound ctx h z (hMem 0) h8 hxQ hQH
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    have hp := (hReq i (mem_filter.mp hi).2).1
    exact discard_table_low_pure ctx ha hHigh hImg hAdj hScan hRows hCap i (hFix i (hPure i hp))
      ((by decide : 7≤8).trans (hPure i hp)) hp
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    rcases (hReq i (mem_filter.mp hi).2).2 with hBit | ⟨hd2,h0⟩
    · left
      rw [← hS] at hBit
      exact (mem_filter.mp ((setWord_test (selectedLabels e z.J) i).mp hBit)).2
    · right
      have ht := ((pop13_correct (row p.rows i &&& setWord (selectedLabels e z.J))).trans
        (bitCount_contacts hRows (selectedLabels e z.J) i)).trans (projected_contacts (J := z.J) hImg hAdj i).1
      rw [← hS] at hd2
      refine ⟨hd2.trans_eq ht,?_⟩
      change RankTwelveSupport.retainedCharge G H z.J (e 0)=0
      omega
  · intro y hy v hv hnv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    rcases hPair i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 (fun he => hnv (congrArg e he)) with hf | ⟨c,hc,hx,hy,hz⟩
    · exact Or.inl ((hAdj i j).mp ((hRows i j).mp hf))
    · obtain ⟨w,hC,_⟩ := probe c.1 (hCols c hc)
      obtain ⟨hIncl,hZero⟩ := hC c hc rfl
      have hMeet (v : Fin 13) (hv : c.2.testBit v=true) : e v ∈ w.J ∩ H :=
        mem_inter.mpr ⟨(mem_filter.mp ((setWord_test (selectedLabels e w.J) v).mp
          (mask_contains_of_and_eq hIncl hv))).2,hMem v⟩
      exact Or.inr ⟨bareRow G (e c.1),w,hZero,hMeet 0 hx,hMeet i hy,hMeet j hz⟩

#print axioms discard_table_excludes_labeled_graph
end Erdos151.Order67.RankTwelveProfile
