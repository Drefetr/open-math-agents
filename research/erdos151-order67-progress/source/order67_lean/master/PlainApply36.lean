import order67_lean.master.PlainUse36

/-! Apply comparison prices to the admissible residue class at each excess. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

set_option maxHeartbeats 2500000

private theorem cut28 {e d w : Int} (v : Viable e d w) (eq : e = 28)
    (z0 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1334 ∨ 1352 < w)
    (z1 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1354 ∨ 1362 < w)
    (z2 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1364 ∨ 1368 < w)
    (z3 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1370 ∨ 1372 < w)
    (z4 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1376 ∨ 1376 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4
  omega

private theorem cut30 {e d w : Int} (v : Viable e d w) (eq : e = 30)
    (z0 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1334 ∨ 1352 < w)
    (z1 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1354 ∨ 1362 < w)
    (z2 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1364 ∨ 1368 < w)
    (z3 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1370 ∨ 1372 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3
  omega

private theorem cut32 {e d w : Int} (v : Viable e d w) (eq : e = 32)
    (z0 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1334 ∨ 1352 < w)
    (z1 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1354 ∨ 1362 < w)
    (z2 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1364 ∨ 1368 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  omega

private theorem cut34 {e d w : Int} (v : Viable e d w) (eq : e = 34)
    (z0 : e < 34 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1338 ∨ 1358 < w)
    (z1 : e < 34 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1362 ∨ 1362 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1
  omega

private theorem cut36 {e d w : Int} (v : Viable e d w) (eq : e = 36)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1330 ∨ 1338 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1340 ∨ 1352 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1356 ∨ 1356 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  omega

private theorem cut38 {e d w : Int} (v : Viable e d w) (eq : e = 38)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1330 ∨ 1338 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1340 ∨ 1352 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1
  omega

private theorem cut40 {e d w : Int} (v : Viable e d w) (eq : e = 40)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1320 ∨ 1320 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1324 ∨ 1328 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1330 ∨ 1338 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1340 ∨ 1352 < w)
    (z4 : e < 40 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1308 ∨ 1312 < w)
    (z5 : e < 40 ∨ hitCap 3 < e ∨ missCap 4 < e ∨ w < 1316 ∨ 1316 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  omega

private theorem cut42 {e d w : Int} (v : Viable e d w) (eq : e = 42)
    (z0 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1304 ∨ 1316 < w)
    (z1 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1318 ∨ 1322 < w)
    (z2 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1324 ∨ 1326 < w)
    (z3 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1328 ∨ 1330 < w)
    (z4 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1334 ∨ 1334 < w)
    (z5 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1336 ∨ 1338 < w)
    (z6 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1342 ∨ 1342 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5 z6
  omega

private theorem cut44 {e d w : Int} (v : Viable e d w) (eq : e = 44)
    (z0 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1304 ∨ 1316 < w)
    (z1 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1318 ∨ 1322 < w)
    (z2 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1324 ∨ 1326 < w)
    (z3 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1328 ∨ 1330 < w)
    (z4 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1332 ∨ 1332 < w)
    (z5 : e < 42 ∨ hitCap 4 < e ∨ missCap 5 < e ∨ w < 1336 ∨ 1338 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  omega

private theorem cut46 {e d w : Int} (v : Viable e d w) (eq : e = 46)
    (z0 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1288 ∨ 1306 < w)
    (z1 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1308 ∨ 1318 < w)
    (z2 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1320 ∨ 1328 < w)
    (z3 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1330 ∨ 1330 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3
  omega

private theorem cut48 {e d w : Int} (v : Viable e d w) (eq : e = 48)
    (z0 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1288 ∨ 1306 < w)
    (z1 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1308 ∨ 1318 < w)
    (z2 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1320 ∨ 1328 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  omega

private theorem cut50 {e d w : Int} (v : Viable e d w) (eq : e = 50)
    (z0 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1288 ∨ 1306 < w)
    (z1 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1308 ∨ 1318 < w)
    (z2 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1320 ∨ 1328 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  omega

private theorem cut52 {e d w : Int} (v : Viable e d w) (eq : e = 52)
    (z0 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1288 ∨ 1306 < w)
    (z1 : e < 46 ∨ hitCap 4 < e ∨ missCap 4 < e ∨ w < 1308 ∨ 1318 < w)
    : False := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1
  omega

theorem apply_plain36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52)
    (c28_2_2_1334_1352 : Accepts 28 160 1334 1352 2 2)
    (c28_2_2_1354_1362 : Accepts 28 160 1354 1362 2 2)
    (c28_2_2_1364_1368 : Accepts 28 160 1364 1368 2 2)
    (c28_2_2_1370_1372 : Accepts 28 160 1370 1372 2 2)
    (c28_2_2_1376_1376 : Accepts 28 160 1376 1376 2 2)
    (c34_2_3_1338_1358 : Accepts 34 160 1338 1358 2 3)
    (c34_2_3_1362_1362 : Accepts 34 160 1362 1362 2 3)
    (c36_3_4_1320_1320 : Accepts 36 160 1320 1320 3 4)
    (c36_3_4_1324_1328 : Accepts 36 160 1324 1328 3 4)
    (c36_3_4_1330_1338 : Accepts 36 160 1330 1338 3 4)
    (c36_3_4_1340_1352 : Accepts 36 160 1340 1352 3 4)
    (c36_3_4_1356_1356 : Accepts 36 160 1356 1356 3 4)
    (c40_3_4_1308_1312 : Accepts 40 160 1308 1312 3 4)
    (c40_3_4_1316_1316 : Accepts 40 160 1316 1316 3 4)
    (c42_4_5_1304_1316 : Accepts 42 160 1304 1316 4 5)
    (c42_4_5_1318_1322 : Accepts 42 160 1318 1322 4 5)
    (c42_4_5_1324_1326 : Accepts 42 160 1324 1326 4 5)
    (c42_4_5_1328_1330 : Accepts 42 160 1328 1330 4 5)
    (c42_4_5_1332_1332 : Accepts 42 160 1332 1332 4 5)
    (c42_4_5_1334_1334 : Accepts 42 160 1334 1334 4 5)
    (c42_4_5_1336_1338 : Accepts 42 160 1336 1338 4 5)
    (c42_4_5_1342_1342 : Accepts 42 160 1342 1342 4 5)
    (c46_4_4_1288_1306 : Accepts 46 160 1288 1306 4 4)
    (c46_4_4_1308_1318 : Accepts 46 160 1308 1318 4 4)
    (c46_4_4_1320_1328 : Accepts 46 160 1320 1328 4 4)
    (c46_4_4_1330_1330 : Accepts 46 160 1330 1330 4 4) :
    Viable (exc (J G)) (debt G) (Selection.width G) ∧ exc (J G) ≤ 26 := by
  have v := viable36 l f stop done h p hi
  refine ⟨v,?_⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have no28 (eq : exc (J G) = 28) := cut28 v eq
    (skip36 l f stop done h fl p src.pure c28_2_2_1334_1352)
    (skip36 l f stop done h fl p src.pure c28_2_2_1354_1362)
    (skip36 l f stop done h fl p src.pure c28_2_2_1364_1368)
    (skip36 l f stop done h fl p src.pure c28_2_2_1370_1372)
    (skip36 l f stop done h fl p src.pure c28_2_2_1376_1376)
  have no30 (eq : exc (J G) = 30) := cut30 v eq
    (skip36 l f stop done h fl p src.pure c28_2_2_1334_1352)
    (skip36 l f stop done h fl p src.pure c28_2_2_1354_1362)
    (skip36 l f stop done h fl p src.pure c28_2_2_1364_1368)
    (skip36 l f stop done h fl p src.pure c28_2_2_1370_1372)
  have no32 (eq : exc (J G) = 32) := cut32 v eq
    (skip36 l f stop done h fl p src.pure c28_2_2_1334_1352)
    (skip36 l f stop done h fl p src.pure c28_2_2_1354_1362)
    (skip36 l f stop done h fl p src.pure c28_2_2_1364_1368)
  have no34 (eq : exc (J G) = 34) := cut34 v eq
    (skip36 l f stop done h fl p src.pure c34_2_3_1338_1358)
    (skip36 l f stop done h fl p src.pure c34_2_3_1362_1362)
  have no36 (eq : exc (J G) = 36) := cut36 v eq
    (skip36 l f stop done h fl p src.pure c36_3_4_1330_1338)
    (skip36 l f stop done h fl p src.pure c36_3_4_1340_1352)
    (skip36 l f stop done h fl p src.pure c36_3_4_1356_1356)
  have no38 (eq : exc (J G) = 38) := cut38 v eq
    (skip36 l f stop done h fl p src.pure c36_3_4_1330_1338)
    (skip36 l f stop done h fl p src.pure c36_3_4_1340_1352)
  have no40 (eq : exc (J G) = 40) := cut40 v eq
    (skip36 l f stop done h fl p src.pure c36_3_4_1320_1320)
    (skip36 l f stop done h fl p src.pure c36_3_4_1324_1328)
    (skip36 l f stop done h fl p src.pure c36_3_4_1330_1338)
    (skip36 l f stop done h fl p src.pure c36_3_4_1340_1352)
    (skip36 l f stop done h fl p src.pure c40_3_4_1308_1312)
    (skip36 l f stop done h fl p src.pure c40_3_4_1316_1316)
  have no42 (eq : exc (J G) = 42) := cut42 v eq
    (skip36 l f stop done h fl p src.pure c42_4_5_1304_1316)
    (skip36 l f stop done h fl p src.pure c42_4_5_1318_1322)
    (skip36 l f stop done h fl p src.pure c42_4_5_1324_1326)
    (skip36 l f stop done h fl p src.pure c42_4_5_1328_1330)
    (skip36 l f stop done h fl p src.pure c42_4_5_1334_1334)
    (skip36 l f stop done h fl p src.pure c42_4_5_1336_1338)
    (skip36 l f stop done h fl p src.pure c42_4_5_1342_1342)
  have no44 (eq : exc (J G) = 44) := cut44 v eq
    (skip36 l f stop done h fl p src.pure c42_4_5_1304_1316)
    (skip36 l f stop done h fl p src.pure c42_4_5_1318_1322)
    (skip36 l f stop done h fl p src.pure c42_4_5_1324_1326)
    (skip36 l f stop done h fl p src.pure c42_4_5_1328_1330)
    (skip36 l f stop done h fl p src.pure c42_4_5_1332_1332)
    (skip36 l f stop done h fl p src.pure c42_4_5_1336_1338)
  have no46 (eq : exc (J G) = 46) := cut46 v eq
    (skip36 l f stop done h fl p src.pure c46_4_4_1288_1306)
    (skip36 l f stop done h fl p src.pure c46_4_4_1308_1318)
    (skip36 l f stop done h fl p src.pure c46_4_4_1320_1328)
    (skip36 l f stop done h fl p src.pure c46_4_4_1330_1330)
  have no48 (eq : exc (J G) = 48) := cut48 v eq
    (skip36 l f stop done h fl p src.pure c46_4_4_1288_1306)
    (skip36 l f stop done h fl p src.pure c46_4_4_1308_1318)
    (skip36 l f stop done h fl p src.pure c46_4_4_1320_1328)
  have no50 (eq : exc (J G) = 50) := cut50 v eq
    (skip36 l f stop done h fl p src.pure c46_4_4_1288_1306)
    (skip36 l f stop done h fl p src.pure c46_4_4_1308_1318)
    (skip36 l f stop done h fl p src.pure c46_4_4_1320_1328)
  have no52 (eq : exc (J G) = 52) := cut52 v eq
    (skip36 l f stop done h fl p src.pure c46_4_4_1288_1306)
    (skip36 l f stop done h fl p src.pure c46_4_4_1308_1318)
  have := v.even
  by_cases low : exc (J G) ≤ 26
  · exact low
  have levels : exc (J G) = 28 ∨ exc (J G) = 30 ∨ exc (J G) = 32 ∨ exc (J G) = 34 ∨ exc (J G) = 36 ∨ exc (J G) = 38 ∨ exc (J G) = 40 ∨ exc (J G) = 42 ∨ exc (J G) = 44 ∨ exc (J G) = 46 ∨ exc (J G) = 48 ∨ exc (J G) = 50 ∨ exc (J G) = 52 := by omega
  rcases levels with he|he|he|he|he|he|he|he|he|he|he|he|he
  · exact False.elim (no28 he)
  · exact False.elim (no30 he)
  · exact False.elim (no32 he)
  · exact False.elim (no34 he)
  · exact False.elim (no36 he)
  · exact False.elim (no38 he)
  · exact False.elim (no40 he)
  · exact False.elim (no42 he)
  · exact False.elim (no44 he)
  · exact False.elim (no46 he)
  · exact False.elim (no48 he)
  · exact False.elim (no50 he)
  · exact False.elim (no52 he)

end Erdos151.Order67.Master.Spend36
