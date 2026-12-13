import Order67ThirteenHighTwelveProfileDropScan

namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

theorem raw_row_weaken_excess {p : Profile} {s i b extra n ex ex' : Nat} (hle : ex' ≤ ex)
    (h : rawRowAt p s i b extra n ex=true) : rawRowAt p s i b extra n ex'=true := by
  unfold rawRowAt rawRowBudget at *
  simp only [decide_eq_true_eq] at *
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(Nat.add_le_add_left hle _).trans h.2.2.2.2⟩

theorem drop_scan_at_budget {p : Profile} {columns : List (Nat × Nat)} {s n : Nat} (i : Fin 13)
    (hScan : dropScanAt p columns s=true) (hInd : independent p.rows s=true)
    (ho : s.testBit i.val=false) (h9 : 9≤n) (h12 : n≤12) :
    rawRowAt p s i (p.b i) 1 n 0 = false ∧ (rawRowAt p s i (p.b i) 0 n 0=true →
      (i.val=0 → (pop13 s=6 ∧ 5≤p.b i-(n-p.b i)-pop13 (row p.rows i &&& s) ∧ s &&& 7≠0) ∧
        rawRowAt p s i (p.b i) 0 n 1=false) ∧
      (∀ c ∈ columns, i.val=c.1 → s &&& c.2=c.2 ∧ rawRowAt p s i (p.b i) 0 n 1=false)) := by
  unfold dropScanAt at hScan
  simp only [hInd,Bool.not_true,Bool.false_eq_true,ite_false] at hScan
  have hs := List.all_eq_true.mp hScan i.val (List.mem_range.mpr i.isLt)
  simp only [ho,Bool.false_eq_true,ite_false] at hs
  have ht := List.all_eq_true.mp hs (n-9) (List.mem_range.mpr (by omega))
  rw [show 9+(n-9)=n by omega] at ht
  change ((!rawRowAt p s i (p.b i) 1 n 0) && ((!rawRowAt p s i (p.b i) 0 n 0) || _))=true at ht
  obtain ⟨hNo,hChoice⟩ := Bool.and_eq_true_iff.mp ht
  refine ⟨by simpa using hNo,?_⟩
  intro hBase
  simp only [hBase,Bool.not_true,Bool.false_or] at hChoice
  obtain ⟨hRoot,hCover⟩ := Bool.and_eq_true_iff.mp hChoice
  constructor
  · intro h0
    simp only [h0,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hRoot
    refine ⟨by simpa only [Profile.b,h0] using hRoot.1,?_⟩
    simpa [rawRowAt,Profile.b,h0] using hRoot.2
  · intro c hc he
    have hh := List.all_eq_true.mp hCover c hc
    simp only [he,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨hh.1,by simpa [rawRowAt,Profile.b,he] using hh.2⟩

#print axioms raw_row_weaken_excess
#print axioms drop_scan_at_budget
end Erdos151.Order67.RankTwelveProfile
