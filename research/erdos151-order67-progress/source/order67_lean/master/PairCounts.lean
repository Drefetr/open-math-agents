import order67_lean.master.PairFrontier

/-! Exact size of the residual two-star domain, by row checks. -/
namespace Erdos151.Order67.Master.PairGame
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oneSize (l : List SpokeData) (i : Nat) : Nat :=
  ((l[i]?).map (fun d => (remaining d).length)).getD 0

private theorem c0 : oneSize spokeData 0 = 16 := by decide +kernel
private theorem c1 : oneSize spokeData 1 = 16 := by decide +kernel
private theorem c2 : oneSize spokeData 2 = 0 := by decide +kernel
private theorem c3 : oneSize spokeData 3 = 46 := by decide +kernel
private theorem c4 : oneSize spokeData 4 = 55 := by decide +kernel
private theorem c5 : oneSize spokeData 5 = 0 := by decide +kernel
private theorem c6 : oneSize spokeData 6 = 16 := by decide +kernel
private theorem c7 : oneSize spokeData 7 = 72 := by decide +kernel
private theorem c8 : oneSize spokeData 8 = 32 := by decide +kernel
private theorem c9 : oneSize spokeData 9 = 0 := by decide +kernel
private theorem c10 : oneSize spokeData 10 = 0 := by decide +kernel
private theorem c11 : oneSize spokeData 11 = 8 := by decide +kernel
private theorem c12 : oneSize spokeData 12 = 0 := by decide +kernel
private theorem c13 : oneSize spokeData 13 = 0 := by decide +kernel
private theorem c14 : oneSize spokeData 14 = 0 := by decide +kernel
private theorem c15 : oneSize spokeData 15 = 24 := by decide +kernel
private theorem c16 : oneSize spokeData 16 = 28 := by decide +kernel
private theorem c17 : oneSize spokeData 17 = 48 := by decide +kernel
private theorem c18 : oneSize spokeData 18 = 0 := by decide +kernel
private theorem c19 : oneSize spokeData 19 = 33 := by decide +kernel
private theorem c20 : oneSize spokeData 20 = 78 := by decide +kernel
private theorem c21 : oneSize spokeData 21 = 72 := by decide +kernel
private theorem c22 : oneSize spokeData 22 = 122 := by decide +kernel
private theorem c23 : oneSize spokeData 23 = 96 := by decide +kernel
private theorem c24 : oneSize spokeData 24 = 0 := by decide +kernel
private theorem c25 : oneSize spokeData 25 = 0 := by decide +kernel
private theorem c26 : oneSize spokeData 26 = 80 := by decide +kernel
private theorem c27 : oneSize spokeData 27 = 108 := by decide +kernel
private theorem c28 : oneSize spokeData 28 = 91 := by decide +kernel
private theorem c29 : oneSize spokeData 29 = 184 := by decide +kernel
private theorem c30 : oneSize spokeData 30 = 56 := by decide +kernel
private theorem c31 : oneSize spokeData 31 = 144 := by decide +kernel
private theorem c32 : oneSize spokeData 32 = 53 := by decide +kernel
private theorem c33 : oneSize spokeData 33 = 96 := by decide +kernel
private theorem c34 : oneSize spokeData 34 = 160 := by decide +kernel
private theorem c35 : oneSize spokeData 35 = 161 := by decide +kernel
private theorem c36 : oneSize spokeData 36 = 140 := by decide +kernel
private theorem c37 : oneSize spokeData 37 = 84 := by decide +kernel
private theorem c38 : oneSize spokeData 38 = 196 := by decide +kernel
private theorem c39 : oneSize spokeData 39 = 16 := by decide +kernel
private theorem c40 : oneSize spokeData 40 = 48 := by decide +kernel
private theorem c41 : oneSize spokeData 41 = 88 := by decide +kernel
private theorem c42 : oneSize spokeData 42 = 123 := by decide +kernel
private theorem c43 : oneSize spokeData 43 = 88 := by decide +kernel
private theorem c44 : oneSize spokeData 44 = 20 := by decide +kernel
private theorem c45 : oneSize spokeData 45 = 0 := by decide +kernel
private theorem c46 : oneSize spokeData 46 = 70 := by decide +kernel
private theorem c47 : oneSize spokeData 47 = 16 := by decide +kernel
private theorem c48 : oneSize spokeData 48 = 48 := by decide +kernel
private theorem c49 : oneSize spokeData 49 = 76 := by decide +kernel
private theorem c50 : oneSize spokeData 50 = 68 := by decide +kernel
private theorem c51 : oneSize spokeData 51 = 28 := by decide +kernel
private theorem c52 : oneSize spokeData 52 = 52 := by decide +kernel
private theorem c53 : oneSize spokeData 53 = 0 := by decide +kernel
private theorem c54 : oneSize spokeData 54 = 4 := by decide +kernel
private theorem c55 : oneSize spokeData 55 = 55 := by decide +kernel
private theorem c56 : oneSize spokeData 56 = 45 := by decide +kernel
private theorem c57 : oneSize spokeData 57 = 32 := by decide +kernel
private theorem c58 : oneSize spokeData 58 = 0 := by decide +kernel
private theorem c59 : oneSize spokeData 59 = 207 := by decide +kernel
private theorem c60 : oneSize spokeData 60 = 8 := by decide +kernel
private theorem c61 : oneSize spokeData 61 = 12 := by decide +kernel
private theorem c62 : oneSize spokeData 62 = 48 := by decide +kernel
private theorem c63 : oneSize spokeData 63 = 64 := by decide +kernel
private theorem c64 : oneSize spokeData 64 = 0 := by decide +kernel
private theorem c65 : oneSize spokeData 65 = 211 := by decide +kernel
private theorem c66 : oneSize spokeData 66 = 262 := by decide +kernel
private theorem c67 : oneSize spokeData 67 = 67 := by decide +kernel

theorem sizes : rounds.length = 133 ∧
    ((List.range spokeData.length).map (oneSize spokeData)).sum = 4071 := by
  constructor
  · rfl
  change [oneSize spokeData 0, oneSize spokeData 1, oneSize spokeData 2, oneSize spokeData 3, oneSize spokeData 4, oneSize spokeData 5, oneSize spokeData 6, oneSize spokeData 7, oneSize spokeData 8, oneSize spokeData 9, oneSize spokeData 10, oneSize spokeData 11, oneSize spokeData 12, oneSize spokeData 13, oneSize spokeData 14, oneSize spokeData 15, oneSize spokeData 16, oneSize spokeData 17, oneSize spokeData 18, oneSize spokeData 19, oneSize spokeData 20, oneSize spokeData 21, oneSize spokeData 22, oneSize spokeData 23, oneSize spokeData 24, oneSize spokeData 25, oneSize spokeData 26, oneSize spokeData 27, oneSize spokeData 28, oneSize spokeData 29, oneSize spokeData 30, oneSize spokeData 31, oneSize spokeData 32, oneSize spokeData 33, oneSize spokeData 34, oneSize spokeData 35, oneSize spokeData 36, oneSize spokeData 37, oneSize spokeData 38, oneSize spokeData 39, oneSize spokeData 40, oneSize spokeData 41, oneSize spokeData 42, oneSize spokeData 43, oneSize spokeData 44, oneSize spokeData 45, oneSize spokeData 46, oneSize spokeData 47, oneSize spokeData 48, oneSize spokeData 49, oneSize spokeData 50, oneSize spokeData 51, oneSize spokeData 52, oneSize spokeData 53, oneSize spokeData 54, oneSize spokeData 55, oneSize spokeData 56, oneSize spokeData 57, oneSize spokeData 58, oneSize spokeData 59, oneSize spokeData 60, oneSize spokeData 61, oneSize spokeData 62, oneSize spokeData 63, oneSize spokeData 64, oneSize spokeData 65, oneSize spokeData 66, oneSize spokeData 67].sum = _
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67]
  rfl

#print axioms PairRemainder.words
#print axioms PairRemainder.test

end Erdos151.Order67.Master.PairGame
