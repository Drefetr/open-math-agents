import order67_lean.master.CnfApply38

/-! The internal bare count is even. Each strict improvement of a ceiling
is therefore an admissible starting bound for the next price. -/
namespace Erdos151.Order67.Master.Spend38
open Sloped.Conflict
variable {e w b : Int}

private theorem tighten {c : Int} (even : b%2 = 0) (bound : b < 2*c) :
    b ≤ 2*(c-1) := by omega

theorem prune38 (v : Feasible 29 38 e w b) (lo : 28 ≤ e)
    (r0 : Accepts 29 38 28 52 0 1742 28 80 11)
    (r1 : Accepts 29 38 28 52 0 1366 28 10 0)
    (r2 : Accepts 29 38 28 52 1388 1742 28 10 0)
    (r3 : Accepts 29 38 28 52 1368 1368 28 10 0)
    (r4 : Accepts 29 38 28 52 1372 1372 28 10 0)
    (r5 : Accepts 29 38 28 52 1376 1376 28 10 4)
    (r6 : Accepts 29 38 28 52 1376 1376 28 3 0)
    (r7 : Accepts 29 38 28 52 1380 1380 28 10 7)
    (r8 : Accepts 29 38 28 52 1380 1380 28 6 5)
    (r9 : Accepts 29 38 28 52 1380 1380 28 4 0)
    (r10 : Accepts 29 38 28 52 1384 1384 28 10 0)
    (r11 : Accepts 29 38 30 52 0 1376 30 10 0)
    (r12 : Accepts 29 38 30 52 1378 1382 30 10 0)
    (r13 : Accepts 29 38 30 52 1382 1742 30 10 0)
    : False := by
  have nz := v.nonneg
  have even := v.even
  have bottom := v.low
  have top := v.high
  have small := tighten even (v.step r0 lo bottom top v.cap)
  have forced : e = 28 := by
    by_contra ne
    have := v.parity
    have big : 30 ≤ e := by omega
    have partition : (0 ≤ w ∧ w ≤ 1376) ∨ (1378 ≤ w ∧ w ≤ 1382) ∨ (1382 ≤ w ∧ w ≤ 1742) := by
      have := v.residue
      omega
    rcases partition with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Int.not_lt_of_ge nz (v.step r11 big h₁ h₂ small)
    · exact Int.not_lt_of_ge nz (v.step r12 big h₁ h₂ small)
    · exact Int.not_lt_of_ge nz (v.step r13 big h₁ h₂ small)
  have partition : (0 ≤ w ∧ w ≤ 1366) ∨ (1368 ≤ w ∧ w ≤ 1368) ∨ (1372 ≤ w ∧ w ≤ 1372) ∨ (1376 ≤ w ∧ w ≤ 1376) ∨ (1380 ≤ w ∧ w ≤ 1380) ∨ (1384 ≤ w ∧ w ≤ 1384) ∨ (1388 ≤ w ∧ w ≤ 1742) := by
    have := v.residue
    omega
  rcases partition with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Int.not_lt_of_ge nz (v.step r1 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r3 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r4 lo h₁ h₂ small)
  · have t5 := tighten even (v.step r5 lo h₁ h₂ small)
    exact Int.not_lt_of_ge nz (v.step r6 lo h₁ h₂ t5)
  · have t7 := tighten even (v.step r7 lo h₁ h₂ small)
    have t8 := tighten even (v.step r8 lo h₁ h₂ t7)
    exact Int.not_lt_of_ge nz (v.step r9 lo h₁ h₂ t8)
  · exact Int.not_lt_of_ge nz (v.step r10 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r2 lo h₁ h₂ small)

theorem prune39 (v : Feasible 28 39 e w b) (lo : 30 ≤ e)
    (r0 : Accepts 28 39 30 52 0 1742 30 80 9)
    (r1 : Accepts 28 39 30 52 0 1368 30 8 0)
    (r2 : Accepts 28 39 30 52 1388 1742 30 8 0)
    (r3 : Accepts 28 39 30 52 1370 1370 30 8 0)
    (r4 : Accepts 28 39 30 52 1374 1374 30 8 0)
    (r5 : Accepts 28 39 30 52 1378 1378 30 8 4)
    (r6 : Accepts 28 39 30 52 1378 1378 30 3 0)
    (r7 : Accepts 28 39 30 52 1382 1382 30 8 5)
    (r8 : Accepts 28 39 30 52 1382 1382 30 4 0)
    (r9 : Accepts 28 39 30 52 1386 1386 30 8 0)
    (r10 : Accepts 28 39 32 52 0 1376 32 8 0)
    (r11 : Accepts 28 39 32 52 1378 1382 32 8 0)
    (r12 : Accepts 28 39 32 52 1382 1742 32 8 0)
    : False := by
  have nz := v.nonneg
  have even := v.even
  have bottom := v.low
  have top := v.high
  have small := tighten even (v.step r0 lo bottom top v.cap)
  have forced : e = 30 := by
    by_contra ne
    have := v.parity
    have big : 32 ≤ e := by omega
    have partition : (0 ≤ w ∧ w ≤ 1376) ∨ (1378 ≤ w ∧ w ≤ 1382) ∨ (1382 ≤ w ∧ w ≤ 1742) := by
      have := v.residue
      omega
    rcases partition with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Int.not_lt_of_ge nz (v.step r10 big h₁ h₂ small)
    · exact Int.not_lt_of_ge nz (v.step r11 big h₁ h₂ small)
    · exact Int.not_lt_of_ge nz (v.step r12 big h₁ h₂ small)
  have partition : (0 ≤ w ∧ w ≤ 1368) ∨ (1370 ≤ w ∧ w ≤ 1370) ∨ (1374 ≤ w ∧ w ≤ 1374) ∨ (1378 ≤ w ∧ w ≤ 1378) ∨ (1382 ≤ w ∧ w ≤ 1382) ∨ (1386 ≤ w ∧ w ≤ 1386) ∨ (1388 ≤ w ∧ w ≤ 1742) := by
    have := v.residue
    omega
  rcases partition with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Int.not_lt_of_ge nz (v.step r1 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r3 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r4 lo h₁ h₂ small)
  · have t5 := tighten even (v.step r5 lo h₁ h₂ small)
    exact Int.not_lt_of_ge nz (v.step r6 lo h₁ h₂ t5)
  · have t7 := tighten even (v.step r7 lo h₁ h₂ small)
    exact Int.not_lt_of_ge nz (v.step r8 lo h₁ h₂ t7)
  · exact Int.not_lt_of_ge nz (v.step r9 lo h₁ h₂ small)
  · exact Int.not_lt_of_ge nz (v.step r2 lo h₁ h₂ small)

end Erdos151.Order67.Master.Spend38
