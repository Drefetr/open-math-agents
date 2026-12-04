import Order67ZeroMarkPAppend
import Order67IsolatedLargeHighLowGood

/-! Domination at a zero-mark five-spoke grade ten with a deficient neighbor. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- If one of the five old highs has at most six low spokes, an independent
high append would retain it in an all-seven-spoke XII. Low appends are also
excluded, so the bare ten dominates. -/
theorem zero_mark_five_spoke_ten_dominates_of_short_spoke
    {I H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hI : I.card = 10) (hIHigh : (I ∩ H).card = 5)
    (hOld : ∀ v, v ∈ I ↔ Bare G x v)
    (hShort : ∃ v ∈ I ∩ H, bareContacts G (univ \ H) v ≤ 6)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNoMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack)) :
    ∀ y ∉ I, ∃ a ∈ I, G.Adj y a := by
  classical
  intro y hyI
  by_contra! hMiss
  have hIInd : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hAppend := indep_insert_of_misses hIInd hMiss
  by_cases hyH : y ∈ H
  · obtain ⟨K, k, hInd, hLocal, hChain⟩ :=
      exists_ordinary_local_after_adjacency_enlargements hAppend
    obtain ⟨_, _, _, hRetained, _, hAllSeven, _, _⟩ :=
      zero_mark_five_spoke_ten_high_append_rank hH hx hI hIHigh
        (fun v hv => (hOld v).mp hv) hyH hyI hChain hInd (hMax K hInd)
        hHigh hLow hNoMark hNoTD (hFloor K hLocal).2
    obtain ⟨v, hv, hvShort⟩ := hShort
    have hvH := (mem_inter.mp hv).2
    have hvK : v ∈ K := hRetained (mem_inter.mpr
      ⟨mem_insert_of_mem (mem_inter.mp hv).1, hvH⟩)
    have hvSeven := (hAllSeven v (mem_inter.mpr ⟨hvK, hvH⟩)).1
    omega
  · have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 :=
      (hNoMark v hv).trans (by decide)
    have hDeficit (v : Fin n) (hv : v ∈ H) :
        bareDegree G v ≤ 8 + (8 - bareContacts G (univ \ H) v) := by
      have hb := hHigh v hv
      have hc := hNoMark v hv
      by_cases hTen : bareDegree G v = 10
      · have hFew := hNoTD v hv hTen
        omega
      · omega
    exact isolated_large_high_no_low_append hH hx (Or.inr ⟨hI, hIHigh.le⟩)
      hOld hHigh hLow hSpokes hDeficit hMax hFloor hyH hyI hAppend

end Erdos151.Order67
