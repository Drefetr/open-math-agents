import PositiveScreen

/-! Cover every possible first score on the three exceptional branches.
    Split the combined count only when a score requires it. -/
namespace Erdos151.Cap21.Limit.PositiveScreen
open Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open LiveCell

set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem gap0 : p0.gap 0 := by decide +kernel
theorem gap1 : p1.gap 0 := by decide +kernel
theorem gap2 : p2.gap 37 := by decide +kernel
theorem gap3 : p3.gap 38 := by decide +kernel
theorem gap4 : p4.gap 0 := by decide +kernel
theorem gap5 : p5.gap 0 := by decide +kernel
theorem gap6 : p6.gap 0 := by decide +kernel
theorem gap7 : p7.gap 37 := by decide +kernel
theorem gap8 : p8.gap 38 := by decide +kernel
theorem gap9 : p9.gap 37 := by decide +kernel
theorem gap10 : p10.gap 38 := by decide +kernel
theorem gap11 : p11.gap 0 := by decide +kernel
theorem gap12 : p12.gap 0 := by decide +kernel
theorem gap13 : p13.gap 0 := by decide +kernel
theorem gap14 : p14.gap 0 := by decide +kernel

variable {h a X : ℕ} {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}

theorem diagonal
    (cert0 : Certified c0)
    (cert1 : Certified c1)
    (cert2 : Certified c2)
    (cert3 : Certified c3)
    (cert4 : Certified c4)
    (profile : jointBare ⟨10,10⟩ ⟨false,false⟩ h a X 177 D L U sharp) : X = 0 := by
  by_contra! ne
  have pos : 0 < X := Nat.pos_of_ne_zero ne
  obtain ⟨z,unit,lo,hi⟩ := firstScore profile
  by_cases s8 : initial z - 26 ≤ 8
  · exact cert0.exclude gap0
      ⟨show initial z - 26 ≤ 8 by omega,Or.inr (show -20 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s9 : initial z - 26 ≤ 9
  · exact cert1.exclude gap1
      ⟨show initial z - 26 ≤ 9 by omega,Or.inr (show 8 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s10 : initial z - 26 ≤ 10
  · by_cases small : h+a ≤ 37
    · exact cert2.exclude gap2
        ⟨show initial z - 26 ≤ 10 by omega,Or.inr (show 10 ≤ initial z - 26 by omega)⟩
        unit profile pos (by
          change (-2137671217:ℤ)*37 ≤ (-2137671217:ℤ)*((h:ℤ)+a)
          omega)
    · exact cert3.exclude gap3
        ⟨show initial z - 26 ≤ 10 by omega,Or.inr (show 10 ≤ initial z - 26 by omega)⟩
        unit profile pos (by
          change (1106944195:ℤ)*38 ≤ (1106944195:ℤ)*((h:ℤ)+a)
          omega)
  exact cert4.exclude gap4
    ⟨show initial z - 26 ≤ 11 by omega,Or.inr (show 11 ≤ initial z - 26 by omega)⟩
    unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)

theorem narrow
    (cert5 : Certified c5)
    (cert6 : Certified c6)
    (cert7 : Certified c7)
    (cert8 : Certified c8)
    (cert9 : Certified c9)
    (cert10 : Certified c10)
    (profile : jointBare ⟨1,8⟩ ⟨true,false⟩ h a X 177 D L U sharp) : X = 0 := by
  by_contra! ne
  have pos : 0 < X := Nat.pos_of_ne_zero ne
  obtain ⟨z,unit,lo,hi⟩ := firstScore profile
  by_cases s6 : initial z - 26 ≤ 6
  · exact cert5.exclude gap5
      ⟨show initial z - 26 ≤ 6 by omega,Or.inr (show -20 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s9 : initial z - 26 ≤ 9
  · exact cert6.exclude gap6
      ⟨show initial z - 26 ≤ 9 by omega,Or.inr (show 6 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s10 : initial z - 26 ≤ 10
  · by_cases small : h+a ≤ 37
    · exact cert7.exclude gap7
        ⟨show initial z - 26 ≤ 10 by omega,Or.inr (show 10 ≤ initial z - 26 by omega)⟩
        unit profile pos (by
          change (-2434603702:ℤ)*37 ≤ (-2434603702:ℤ)*((h:ℤ)+a)
          omega)
    · exact cert8.exclude gap8
        ⟨show initial z - 26 ≤ 10 by omega,Or.inr (show 10 ≤ initial z - 26 by omega)⟩
        unit profile pos (by
          change (3603258735:ℤ)*38 ≤ (3603258735:ℤ)*((h:ℤ)+a)
          omega)
  by_cases small : h+a ≤ 37
  · exact cert9.exclude gap9
      ⟨show initial z - 26 ≤ 11 by omega,Or.inr (show 11 ≤ initial z - 26 by omega)⟩
      unit profile pos (by
        change (-2526642341:ℤ)*37 ≤ (-2526642341:ℤ)*((h:ℤ)+a)
        omega)
  · exact cert10.exclude gap10
      ⟨show initial z - 26 ≤ 11 by omega,Or.inr (show 11 ≤ initial z - 26 by omega)⟩
      unit profile pos (by
        change (2427462497:ℤ)*38 ≤ (2427462497:ℤ)*((h:ℤ)+a)
        omega)

theorem wide
    (cert11 : Certified c11)
    (cert12 : Certified c12)
    (cert13 : Certified c13)
    (cert14 : Certified c14)
    (profile : jointBare ⟨4,10⟩ ⟨true,false⟩ h a X 177 D L U sharp) : X = 0 := by
  by_contra! ne
  have pos : 0 < X := Nat.pos_of_ne_zero ne
  obtain ⟨z,unit,lo,hi⟩ := firstScore profile
  by_cases s7 : initial z - 26 ≤ 7
  · exact cert11.exclude gap11
      ⟨show initial z - 26 ≤ 7 by omega,Or.inr (show -20 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s9 : initial z - 26 ≤ 9
  · exact cert12.exclude gap12
      ⟨show initial z - 26 ≤ 9 by omega,Or.inr (show 6 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  by_cases s10 : initial z - 26 ≤ 10
  · exact cert13.exclude gap13
      ⟨show initial z - 26 ≤ 10 by omega,Or.inr (show 10 ≤ initial z - 26 by omega)⟩
      unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)
  exact cert14.exclude gap14
    ⟨show initial z - 26 ≤ 11 by omega,Or.inr (show 11 ≤ initial z - 26 by omega)⟩
    unit profile pos (by change (0:ℤ)*0 ≤ 0*((h:ℤ)+a); simp)

#print axioms diagonal
#print axioms narrow
#print axioms wide
end Erdos151.Cap21.Limit.PositiveScreen
