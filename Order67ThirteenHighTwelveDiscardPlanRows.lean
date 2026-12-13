import Order67ThirteenHighTwelveDiscardPlans

namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

theorem discard_scan_consume {p : Profile} {t : DiscardTable} {s n : Nat} (i : Fin 13)
    (hScan : discardScanAt p t s=true) (hInd : independent p.rows s=true)
    (ho : s.testBit i.val=false) (h9 : 9≤n) (h12 : n≤12) :
    (t.pure.testBit i=true → rawRowAt p s i (p.b i) 1 n 0=false) ∧
    (rawRowAt p s i (p.b i) 0 n 0=true →
      (∀ c ∈ t.columns, i=c.1 → s &&& c.2=c.2 ∧ rawRowAt p s i (p.b i) 0 n 1=false) ∧
      (i.val=0 → ∃ a ∈ t.plans, s=a.s ∧ n=a.n ∧ rawRowAt p s i (p.b i) 0 n (a.slack+1)=false)) := by
  unfold discardScanAt at hScan
  simp only [hInd,Bool.not_true,Bool.false_eq_true,ite_false] at hScan
  have hi := List.all_eq_true.mp hScan i (List.mem_finRange i)
  simp only [ho,Bool.false_eq_true,ite_false] at hi
  have hj := List.all_eq_true.mp hi (n-9) (List.mem_range.mpr (by omega))
  rw [show 9+(n-9)=n by omega] at hj
  change ((!t.pure.testBit i || !rawRowAt p s i (p.b i) 1 n 0) &&
    (!rawRowAt p s i (p.b i) 0 n 0 || _))=true at hj
  obtain ⟨hPure,hBare⟩ := Bool.and_eq_true_iff.mp hj
  constructor
  · intro ht
    simpa [ht] using hPure
  · intro h0
    simp only [h0,Bool.not_true,Bool.false_or] at hBare
    obtain ⟨hC,hA⟩ := Bool.and_eq_true_iff.mp hBare
    constructor
    · intro c hc he
      have hh := List.all_eq_true.mp hC c hc
      simp only [he,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨hh.1,by simpa [rawRowAt,he] using hh.2⟩
    · intro hi0
      simp only [hi0,decide_true,Bool.not_true,Bool.false_or] at hA
      obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp hA
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
      exact ⟨a,ha,hh.1.1,hh.1.2,by simpa [rawRowAt,hi0] using hh.2⟩

theorem charged_row_spend_le {p : Profile} {s i b extra n spend limit : Nat}
    (h : rawRowAt p s i b extra n spend=true)
    (hReject : rawRowAt p s i b extra n (limit+1)=false) : spend≤limit := by
  by_contra! hlt
  have hh := raw_row_weaken_excess hlt h
  rw [hReject] at hh
  contradiction

#print axioms discard_scan_consume
#print axioms charged_row_spend_le
end Erdos151.Order67.RankTwelveProfile
