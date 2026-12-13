import Order67ThirteenHighTwelveProfileLowPurity
import Order67ThirteenHighTwelveDiscardPlanRows

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem discard_table_low_pure {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e=H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {t : DiscardTable} (hScan : DiscardInterval p t 0 8192)
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (i : Fin 13) (hb : bareDegree G (e i)=p.b i) (h7 : 7≤p.b i) (hp : t.pure.testBit i=true) :
    ∀ l ∉ H, G.Adj (e i) l → Bare G (e i) l := by
  apply low_pure_of_extra_row_rejection ctx ha hHigh hImg hAdj hRows hCap i hb h7
  intro s hs n hw
  unfold rawProfileRow at hw
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hw
  obtain ⟨⟨⟨ho,hInd⟩,h9,h12⟩,hw⟩ := hw
  have hc := (discard_scan_consume i (hScan s (Nat.zero_le _) hs) hInd ho h9 h12).1 hp
  rw [hc] at hw
  contradiction

theorem discard_table_probe {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e=H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {t : DiscardTable} (hScan : DiscardInterval p t 0 8192)
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (i : Fin 13) (hb : bareDegree G (e i)=p.b i) (h7 : 7≤p.b i) :
    ∃ z : Endpoint G H (bareRow G (e i)),
      let s := setWord (selectedLabels e z.J)
      (∀ c ∈ t.columns, i=c.1 → s &&& c.2=c.2 ∧ z.lowExcess=0) ∧
      (i.val=0 → ∃ a ∈ t.plans, s=a.s ∧ z.J.card=a.n ∧
        retainedCharge G H z.J (e i) ≤ a.slack ∧
        p.b i - (a.n - p.b i) - pop13 (row p.rows i &&& a.s) ≤
          (RankElevenLowIncidence.retained G H z.J (e i)).card) := by
  let I := bareRow G (e i)
  have hN : I.card=bareDegree G (e i) := TwelveHighUpper.bare_row_card (e i)
  obtain ⟨z,hr,hRet⟩ := physical_probe_has_charged_profile_row (extra := 0) ctx ha hHigh hImg hAdj hCap i
    hN (by omega) (TwelveHighUpper.bare_row_independent _) (fun y hy => (mem_filter.mp hy).2.1) Subset.rfl rfl
  let S := selectedLabels e z.J
  let s := setWord S
  let pay := retainedCharge G H z.J (e i)
  have hw := raw_profile_word_of_row hRows hr
  rw [hb] at hw
  change rawProfileRow p s i (p.b i) 0 z.J.card (pay+z.lowExcess)=true at hw
  unfold rawProfileRow at hw
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hw
  obtain ⟨⟨⟨ho,hInd⟩,h9,h12⟩,hw⟩ := hw
  have hs : s<8192 := encodeRow_lt _
  have use := (discard_scan_consume i (hScan s (Nat.zero_le _) hs) hInd ho h9 h12).2
    (raw_row_weaken_excess (Nat.zero_le _) hw)
  refine ⟨z,?_,?_⟩
  · intro c hc he
    obtain ⟨hBits,h1⟩ := use.1 c hc he
    have bound := charged_row_spend_le (limit := 0) hw h1
    exact ⟨hBits,by omega⟩
  · intro h0
    obtain ⟨a,ha0,hS,hn,hlim⟩ := use.2 h0
    have hsp := charged_row_spend_le hw hlim
    have ht : pop13 (row p.rows i &&& s)=contacts F S i := (pop13_correct _).trans (bitCount_contacts hRows S i)
    have hn0 := z.size
    change z.J.card=I.card+z.steps at hn0
    change bareDegree G (e i) - z.steps - contacts F S i ≤ _ at hRet
    refine ⟨a,ha0,hS,hn,show pay≤a.slack by omega,?_⟩
    rw [← hS,ht]
    omega

#print axioms discard_table_low_pure
#print axioms discard_table_probe
end Erdos151.Order67.RankTwelveProfile
