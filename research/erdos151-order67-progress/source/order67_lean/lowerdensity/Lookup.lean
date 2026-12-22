import order67_lean.pathrank.Seeds

namespace Erdos151.Order67.LowerDensity.Ten
open PathRank
set_option Elab.async false

private def lookup (m : Nat) := (0xa998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * m)) &&& 15

-- Splitting the finite proof bounds the kernel's peak memory per declaration.
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem check9_0 : ∀ m : Fin 128, lookup (m.val + 0) = bits 9 (m.val + 0) := by decide +kernel
private theorem check9_1 : ∀ m : Fin 128, lookup (m.val + 128) = bits 9 (m.val + 128) := by decide +kernel
private theorem check9_2 : ∀ m : Fin 128, lookup (m.val + 256) = bits 9 (m.val + 256) := by decide +kernel
private theorem check9_3 : ∀ m : Fin 128, lookup (m.val + 384) = bits 9 (m.val + 384) := by decide +kernel

private theorem verified9 (m : Fin 512) : lookup m.val = bits 9 m.val := by
  by_cases h0 : m.val < 128
  · have e := check9_0 ⟨m.val - 0,by omega⟩
    change lookup (m.val - 0 + 0) = bits 9 (m.val - 0 + 0) at e
    rwa [show m.val - 0 + 0 = m.val by omega] at e
  by_cases h1 : m.val < 256
  · have e := check9_1 ⟨m.val - 128,by omega⟩
    change lookup (m.val - 128 + 128) = bits 9 (m.val - 128 + 128) at e
    rwa [show m.val - 128 + 128 = m.val by omega] at e
  by_cases h2 : m.val < 384
  · have e := check9_2 ⟨m.val - 256,by omega⟩
    change lookup (m.val - 256 + 256) = bits 9 (m.val - 256 + 256) at e
    rwa [show m.val - 256 + 256 = m.val by omega] at e
  have e := check9_3 ⟨m.val - 384,by omega⟩
  change lookup (m.val - 384 + 384) = bits 9 (m.val - 384 + 384) at e
  rwa [show m.val - 384 + 384 = m.val by omega] at e

private theorem check10_0 : ∀ m : Fin 128, lookup (m.val + 0) = bits 10 (m.val + 0) := by decide +kernel
private theorem check10_1 : ∀ m : Fin 128, lookup (m.val + 128) = bits 10 (m.val + 128) := by decide +kernel
private theorem check10_2 : ∀ m : Fin 128, lookup (m.val + 256) = bits 10 (m.val + 256) := by decide +kernel
private theorem check10_3 : ∀ m : Fin 128, lookup (m.val + 384) = bits 10 (m.val + 384) := by decide +kernel
private theorem check10_4 : ∀ m : Fin 128, lookup (m.val + 512) = bits 10 (m.val + 512) := by decide +kernel
private theorem check10_5 : ∀ m : Fin 128, lookup (m.val + 640) = bits 10 (m.val + 640) := by decide +kernel
private theorem check10_6 : ∀ m : Fin 128, lookup (m.val + 768) = bits 10 (m.val + 768) := by decide +kernel
private theorem check10_7 : ∀ m : Fin 128, lookup (m.val + 896) = bits 10 (m.val + 896) := by decide +kernel

private theorem verified (m : Fin 1024) : lookup m.val = bits 10 m.val := by
  by_cases h0 : m.val < 128
  · have e := check10_0 ⟨m.val - 0,by omega⟩
    change lookup (m.val - 0 + 0) = bits 10 (m.val - 0 + 0) at e
    rwa [show m.val - 0 + 0 = m.val by omega] at e
  by_cases h1 : m.val < 256
  · have e := check10_1 ⟨m.val - 128,by omega⟩
    change lookup (m.val - 128 + 128) = bits 10 (m.val - 128 + 128) at e
    rwa [show m.val - 128 + 128 = m.val by omega] at e
  by_cases h2 : m.val < 384
  · have e := check10_2 ⟨m.val - 256,by omega⟩
    change lookup (m.val - 256 + 256) = bits 10 (m.val - 256 + 256) at e
    rwa [show m.val - 256 + 256 = m.val by omega] at e
  by_cases h3 : m.val < 512
  · have e := check10_3 ⟨m.val - 384,by omega⟩
    change lookup (m.val - 384 + 384) = bits 10 (m.val - 384 + 384) at e
    rwa [show m.val - 384 + 384 = m.val by omega] at e
  by_cases h4 : m.val < 640
  · have e := check10_4 ⟨m.val - 512,by omega⟩
    change lookup (m.val - 512 + 512) = bits 10 (m.val - 512 + 512) at e
    rwa [show m.val - 512 + 512 = m.val by omega] at e
  by_cases h5 : m.val < 768
  · have e := check10_5 ⟨m.val - 640,by omega⟩
    change lookup (m.val - 640 + 640) = bits 10 (m.val - 640 + 640) at e
    rwa [show m.val - 640 + 640 = m.val by omega] at e
  by_cases h6 : m.val < 896
  · have e := check10_6 ⟨m.val - 768,by omega⟩
    change lookup (m.val - 768 + 768) = bits 10 (m.val - 768 + 768) at e
    rwa [show m.val - 768 + 768 = m.val by omega] at e
  have e := check10_7 ⟨m.val - 896,by omega⟩
  change lookup (m.val - 896 + 896) = bits 10 (m.val - 896 + 896) at e
  rwa [show m.val - 896 + 896 = m.val by omega] at e

def size (n m : Nat) :=
  if n = 10 ∧ m < 1024 then lookup m else if n = 9 ∧ m < 512 then lookup m else bits n m

theorem size_eq (n m : Nat) : size n m = bits n m := by
  unfold size
  split
  · rename_i h
    rw [h.1]
    exact verified ⟨m,h.2⟩
  split
  · rename_i h
    rw [h.1]
    exact verified9 ⟨m,h.2⟩
  rfl

end Erdos151.Order67.LowerDensity.Ten
