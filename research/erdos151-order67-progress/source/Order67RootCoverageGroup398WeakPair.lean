import Order67RootCoverageGroup398ResidueData

/-! Root rejection when both degree-four outside columns have old attachments
and the regular outside side supplies all four chosen columns. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph

def weakPairUpper0 : DegreeSixLabel where
  mask i := #[8192, 8224, 8224, 9216, 10240, 4102, 7168, 7168, 7168, 7168, 968, 976, 992, 31][i.val]!
  spokes i := #[7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5][i.val]!

def weakPairUpper1 : DegreeSixLabel where
  mask i := #[8224, 8224, 8224, 9216, 10240, 4103, 7168, 7168, 7168, 7168, 968, 976, 992, 31][i.val]!
  spokes i := #[7, 7, 7, 7, 7, 5, 6, 6, 6, 6, 5, 5, 5, 5][i.val]!

def weakPairUpper (b : Bool) : DegreeSixLabel :=
  if b then weakPairUpper1 else weakPairUpper0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem weakPair_raw_0 : packedGradeRawCheck weakPairUpper0 13 10 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem weakPair_raw_1 : packedGradeRawCheck weakPairUpper1 13 10 = true := by decide +kernel

private theorem weakPair_caps : ∀ (b : Bool) (i : Fin 14),
    ((weakPairUpper b).neighbors i).card ≤ 5 ∧
      zeroMarkDegreeFiveSpokeCap ((weakPairUpper b).neighbors i).card = (weakPairUpper b).spokes i := by
  decide +kernel

theorem no_weakPair_ambient {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}
    {L : DegreeSixLabel} (b : Bool) (h : DegreeSixAmbient G e L) (hMask : L.mask = (weakPairUpper b).mask)
    (hGrade : ∀ i, L.grade i ≤ 10) (hSpokes : ∀ i, L.spokes i ≤ 7)
    (hNoTD : ∀ i, L.grade i = 10 → L.spokes i ≤ 5) (hRoot : L.grade 13 = 10) : False := by
  let U := weakPairUpper b
  have hAdj : U.neighbors = L.neighbors := by
    funext i
    ext j
    simp [U, DegreeSixLabel.neighbors, hMask]
  have hCaps (i : Fin 14) : L.spokes i ≤ U.spokes i := by
    have hh := weakPair_caps b i
    change (U.neighbors i).card ≤ 5 ∧ zeroMarkDegreeFiveSpokeCap (U.neighbors i).card = U.spokes i at hh
    rw [hAdj] at hh
    rw [← hh.2]
    exact zero_mark_degree_five_spokes_le_cap hh.1 (hGrade i) (hSpokes i) (hNoTD i)
  have hGradeU (i : Fin 14) : L.grade i ≤ U.grade i := by
    simp only [DegreeSixLabel.grade, hAdj]
    exact Nat.add_le_add_left (hCaps i) _
  have hCheck : packedGradeRawCheck U 13 10 = true := by
    cases b
    · exact weakPair_raw_0
    · exact weakPair_raw_1
  exact packedGradeRawCheck_no_center (U := U) (x := 13) (grade := 10)
    h hAdj hGradeU (fun i => (hSpokes i).trans (by decide)) (by decide) hCheck hRoot

end Erdos151.Order67.RootCoverageGroup398
