import order67_lean.certificates.Example
import order67_lean.certificates.H38

namespace Erdos151.Order67.Certificates.Tests
open Example

example : check rows [2, 1] target = false := by decide
example : check rows [3, 1] ⟨pair 6 1, 15⟩ = false := by decide
example : check rows [3, 1] ⟨pair 6 0, 14⟩ = false := by decide
example : check rows [3] target = false := by decide
example : check rows [3, 1, 0] target = false := by decide

-- Without a sign guard the first test would pass with exactly matching coefficients and RHS.
example : check [⟨pair 1 0, 2⟩] [-1] ⟨pair (-1) 0, -2⟩ = false := by decide
example : check [⟨pair 1 0, 2⟩] [1] ⟨pair 0 0, 2⟩ = false := by decide
example : check [⟨pair 1 0, 2⟩, ⟨pair (-1) 0, 0⟩] [1,1] ⟨pair 0 0, 2⟩ = true := by decide

-- A different coefficient dimension cannot be supplied as the target.
example : True := by
  have _ok := check rows [3,1] (zeroRow 2)
  fail_if_success have _bad := check rows [3,1] (zeroRow 3)
  trivial

example : refute [zeroRow 2] [1] = false := by decide
example : refute [⟨pair 0 0, -1⟩] [1] = true := by decide
example : refute [⟨pair 1 0, -1⟩] [1] = false := by decide
example : (-1 : Int) / 20000000000000 = -1 := by decide

example : Sparse.signs 1 0 (fun _ => 1) = false := by decide
example : Sparse.signs 1 1 (fun _ => 1) = true := by decide
example : Sparse.fits 3 13 (1024*1048577 + 4) = false := by decide
example : Sparse.fits 3 13 (1 <<< 416) = false := by decide

open H38
def sparse : Record := ⟨38, 29, 28, 29, 28, 1, 4908323317043075676510836425228288⟩
example : sparse ∈ records := by decide +kernel
example : (sparse.mask.testBit 104 && sparse.mask.testBit 108) = true := by decide
example : covers [104,105,108] [sparse] (fun x r => r.mask.testBit x) = false := by decide
example : covers [104,108] [sparse] (fun x r => r.mask.testBit x) = true := by decide
example : covers [(sparse,105)] points joinKey = false := by decide +kernel

-- A price minimum raised by one fails on the real attaining column.
example : ({mixed22 with low := -290559} : Card).good mixed22.witness = false := by
  decide +kernel
example : ({mixed22 with upper := -752414082602496257} : Card).atPoint mixedPoint = false := by
  decide +kernel
example : refute mixedRows [1,1,290559,20000000000000,752414082602496256] = false := by
  decide +kernel

end Erdos151.Order67.Certificates.Tests
