import Witness16.Masks

/-! The 68 canonical links. Small batches keep the kernel's live data bounded. -/
namespace Erdos151.Witness16
open Order67 Order67.LowerDensity Order67.Master
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

private theorem batch0 : [0,1,2,3].all testAt = true := by decide +kernel
private theorem batch1 : [4,5,6,7].all testAt = true := by decide +kernel
private theorem batch2 : [8,9,10,11].all testAt = true := by decide +kernel
private theorem batch3 : [12,13,14,15].all testAt = true := by decide +kernel
private theorem batch4 : [16,17,18,19].all testAt = true := by decide +kernel
private theorem batch5 : [20,21,22,23].all testAt = true := by decide +kernel
private theorem batch6 : [24,25,26,27].all testAt = true := by decide +kernel
private theorem batch7 : [28,29,30,31].all testAt = true := by decide +kernel
private theorem batch8 : [32,33,34,35].all testAt = true := by decide +kernel
private theorem batch9 : [36,37,38,39].all testAt = true := by decide +kernel
private theorem batch10 : [40,41,42,43].all testAt = true := by decide +kernel
private theorem batch11 : [44,45,46,47].all testAt = true := by decide +kernel
private theorem batch12 : [48,49,50,51].all testAt = true := by decide +kernel
private theorem batch13 : [52,53,54,55].all testAt = true := by decide +kernel
private theorem batch14 : [56,57,58,59].all testAt = true := by decide +kernel
private theorem batch15 : [60,61,62,63].all testAt = true := by decide +kernel
private theorem batch16 : [64,65,66,67].all testAt = true := by decide +kernel

private theorem all_links : (List.range Small.cases89.length).all testAt = true := by
  have split : List.range Small.cases89.length =
    [0,1,2,3] ++
    [4,5,6,7] ++
    [8,9,10,11] ++
    [12,13,14,15] ++
    [16,17,18,19] ++
    [20,21,22,23] ++
    [24,25,26,27] ++
    [28,29,30,31] ++
    [32,33,34,35] ++
    [36,37,38,39] ++
    [40,41,42,43] ++
    [44,45,46,47] ++
    [48,49,50,51] ++
    [52,53,54,55] ++
    [56,57,58,59] ++
    [60,61,62,63] ++
    [64,65,66,67] := by decide +kernel
  rw [split]
  simp only [List.all_append,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,Bool.and_self]

theorem screen_data {c : Small.Case} (hc : c ∈ Small.cases89) :
    ∃ d ∈ spokeData, passes c d = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  have h := List.all_eq_true.mp all_links i (List.mem_range.mpr hi)
  unfold testAt at h
  rw [List.getElem?_eq_getElem hi] at h
  cases eq : spokeData[i]? with
  | none => simp [eq] at h
  | some d =>
    rw [eq] at h
    exact ⟨d,List.mem_of_getElem? eq,h⟩

end Erdos151.Witness16
