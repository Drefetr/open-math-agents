import Order67TenResidueBaseCheckMatchingA
import Order67TenResidueBaseCheckMatchingB
import Order67TenResidueBaseCheckPaths
import Order67TenResidueBaseCompleteMatching
import Order67TenResidueBaseCompletePaths

/-! Coverage of the six-vertex bare-pin bases. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem matchingCertificateValid :
    residueMatchingCertificates.all (fun c => decide (residueBaseCertificateValid 16897 residueMatchingBaseCodes c)) = true := by
  simp only [residueMatchingCertificates, List.all_append, residueMatchingACertificatesValid,
    residueMatchingBCertificatesValid, Bool.and_self]

/-- Every admissible matching-pin code has one of the 19 bases, via a
pin-preserving permutation. -/
theorem residue_matching_code_coverage {code : Nat} (hBound : code < 32768)
    (hGood : residueMatchingBaseGood code = true) :
    ∃ r ∈ residueMatchingBaseCodes, ∃ p : Fin 6 ≃ Fin 6,
      (∀ i j, residueBaseAdj 16897 i j = residueBaseAdj 16897 (p i) (p j)) ∧
      (∀ i j, residueBaseAdj code i j = residueBaseAdj r (p i) (p j)) := by
  have hMem : code ∈ residueMatchingCertificates.map Prod.fst := by
    rw [← residueMatchingCodesComplete]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hBound, hGood⟩
  obtain ⟨⟨c, r, p⟩, hCert, hCode⟩ := List.mem_map.mp hMem
  change c = code at hCode
  subst c
  have hValid := of_decide_eq_true (List.all_eq_true.mp matchingCertificateValid _ hCert)
  obtain ⟨hr, hInj, hPins, hEdges⟩ := hValid
  let q : Fin 6 ≃ Fin 6 := Equiv.ofBijective p ⟨hInj, Finite.surjective_of_injective hInj⟩
  exact ⟨r, hr, q, hPins, hEdges⟩

/-- Every admissible two-path-pin code has one of the 13 bases. -/
theorem residue_paths_code_coverage {code : Nat} (hBound : code < 32768)
    (hGood : residuePathsBaseGood code = true) :
    ∃ r ∈ residuePathsBaseCodes, ∃ p : Fin 6 ≃ Fin 6,
      (∀ i j, residueBaseAdj 2569 i j = residueBaseAdj 2569 (p i) (p j)) ∧
      (∀ i j, residueBaseAdj code i j = residueBaseAdj r (p i) (p j)) := by
  have hMem : code ∈ residuePathsCertificates.map Prod.fst := by
    rw [← residuePathsCodesComplete]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hBound, hGood⟩
  obtain ⟨⟨c, r, p⟩, hCert, hCode⟩ := List.mem_map.mp hMem
  change c = code at hCode
  subst c
  have hValid := of_decide_eq_true (List.all_eq_true.mp residuePathsCertificatesValid _ hCert)
  obtain ⟨hr, hInj, hPins, hEdges⟩ := hValid
  let q : Fin 6 ≃ Fin 6 := Equiv.ofBijective p ⟨hInj, Finite.surjective_of_injective hInj⟩
  exact ⟨r, hr, q, hPins, hEdges⟩

end Erdos151.Order67
