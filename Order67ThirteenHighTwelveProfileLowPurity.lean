import Order67ThirteenHighTwelveProfileWordTransfer
import Order67ThirteenHighTwelveProfileDropConsequences

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open ManyHigh (bareRow)
open scoped Classical

theorem low_pure_of_extra_row_rejection {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile}
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (i : Fin 13) (hb : bareDegree G (e i)=p.b i) (h7 : 7 ≤ p.b i)
    (hReject : ∀ s < 8192, ∀ n, rawProfileRow p s i (p.b i) 1 n 0=true → False) :
    ∀ l ∉ H, G.Adj (e i) l → Bare G (e i) l := by
  intro l hl hEdge
  by_contra hBad
  let A := bareRow G (e i)
  let I := insert l A
  have hAway : l ∉ A := fun hy => hBad (mem_filter.mp hy).2
  have hInd : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent (e i))
    (fun z hz he => (mem_filter.mp hz).2.2 ⟨l,hEdge.symm,he⟩)
  have hN (z : Fin 67) (hz : z ∈ I) : G.Adj (e i) z := by
    rcases mem_insert.mp hz with rfl | hz
    · exact hEdge
    · exact (mem_filter.mp hz).2.1
  have hSize : I.card = bareDegree G (e i)+1 := by
    rw [show I=insert l A from rfl,card_insert_of_notMem hAway]
    exact congrArg (·+1) (TwelveHighUpper.bare_row_card (G := G) (e i))
  have hCut : I ∩ H = bareRow G (e i) ∩ H := by
    ext z
    simp only [I,A,mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl | hz,hzH⟩
      · exact (hl hzH).elim
      · exact ⟨hz,hzH⟩
    · exact fun hz => ⟨Or.inr hz.1,hz.2⟩
  obtain ⟨z,hr,_⟩ := physical_probe_has_profile_row ctx ha hHigh hImg hAdj hCap i hSize
    (by omega) hInd hN (subset_insert _ _) hCut
  have hw := raw_profile_word_of_row hRows hr
  let s := setWord (RankTenJoint.selectedLabels e z.J)
  have hs : s<8192 := encodeRow_lt _
  rw [hb] at hw
  change rawProfileRow p s i (p.b i) 1 z.J.card z.lowExcess=true at hw
  unfold rawProfileRow at hw
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hw
  obtain ⟨⟨⟨ho,hInd⟩,h9,h12⟩,hw⟩ := hw
  apply hReject s hs z.J.card
  unfold rawProfileRow
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨⟨⟨ho,hInd⟩,h9,h12⟩,raw_row_weaken_excess (Nat.zero_le _) hw⟩

theorem low_pure_of_complete_drop_scan {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {cols : List (Nat × Nat)} (hScan : DropInterval p cols 0 8192)
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (i : Fin 13) (hb : bareDegree G (e i)=p.b i) (h7 : 7 ≤ p.b i) :
    ∀ l ∉ H, G.Adj (e i) l → Bare G (e i) l := by
  apply low_pure_of_extra_row_rejection ctx ha hHigh hImg hAdj hRows hCap i hb h7
  intro s hs n hw
  unfold rawProfileRow at hw
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hw
  obtain ⟨⟨⟨ho,hInd⟩,h9,h12⟩,hw⟩ := hw
  have hc := (drop_scan_at_budget i (hScan s (Nat.zero_le _) hs) hInd ho h9 h12).1
  rw [hc] at hw
  contradiction

#print axioms low_pure_of_extra_row_rejection
#print axioms low_pure_of_complete_drop_scan
end Erdos151.Order67.RankTwelveProfile
