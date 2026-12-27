import MaxLookup

/-! The simultaneous maximisers also supply legal counts for the nested
    checker. This follows from the profile conditions without assuming
    the minimum value of H or fixing H+A. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Role

theorem totalSelected (L : Profile) (U : Entries) :
    (supportMass L U).1 + eightMass L U ≤ count (terminalSide L (tags U) false) d1 := by
  change tally L U Fork.fringe + tally L U Eight.indicator ≤ _
  rw [← tally_add,count,terminalSide,At178.ws_append]
  simp [ws,tags,Function.comp_def]
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    apply add_le_add _ ih
    cases e : (stayRows L)[u.1.index]? with
    | none => simp
    | some y =>
      simpa using mul_le_mul_of_nonneg_left
        (Eight.disjoint y.2 ((u.1.left:ℤ)+u.1.right) u.2) (Int.natCast_nonneg u.1.count)

theorem jointBare.admissible {b : Layers.Branch} {f : Fork.Support} {h a X n D L U sharp}
    (profile : jointBare b f h a X n D L U sharp) : Eight.valid 94 35 b f h a := by
  have joint := profile.1.live.1.1.1
  have pos := joint.2.1.1
  have le := totalSelected L U
  rw [profile.1.1.2,profile.1.2,joint.2.2.2.2.2.1.2.1] at le
  have total : h+a ≤ 58 := by
    have := le_of_mul_le_mul_left (show D*((h:ℤ)+a) ≤ D*58 by linarith only [le]) pos
    omega
  have flag := profile.1.1.1.1.2.1.1
  rw [profile.1.1.2] at flag
  have hf : f.fringe = decide (0 < h) := by
    unfold Fork.passes at flag
    split at flag
    · rename_i yes
      have : h ≠ 0 := by intro e; simp [e] at flag; omega
      rw [yes,decide_eq_true (by omega : 0 < h)]
    · rename_i no
      have hz := (mul_eq_zero.mp flag).resolve_left (ne_of_gt pos)
      have : h = 0 := by omega
      simp [this,no]
  have tests := profile.1.1.1.1.1.2
  have lb := tests (.mass false)
  have z : sharedOver (.mass false) L = 0 := by simp [sharedOver,Shared.overflow,ws]
  simp only [sharedBalance,sharedBase,z,Shared.target,Shared.share,Nat.cast_zero,zero_mul,
    add_zero,sub_nonneg] at lb
  change D*(b.light:ℤ) ≤ eightMass L U at lb
  rw [profile.1.2] at lb
  have light : b.light ≤ a := by have := le_of_mul_le_mul_left lb pos; omega
  refine ⟨⟨hf,profile.1.1.lower,by omega⟩,light,⟨?_,by omega⟩,total⟩
  intro empty
  have ub := tests (.empty false)
  have zz : sharedOver (.empty false) L = 0 := by simp [sharedOver,Shared.overflow,ws]
  have neg (U : Entries) : tally L U (Shared.gain b (.empty false)) = -eightMass L U := by
    simp only [tally,eightMass,Shared.gain,Layers.Branch.count,Bool.false_eq_true,
      if_false,empty,if_true,Eight.indicator]
    clear ub zz
    induction U with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      cases e : (stayRows L)[u.1.index]? <;> simp
      ring
  simp only [sharedBalance,sharedBase,zz,neg,profile.1.2,Shared.target,Shared.share,
    Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero] at ub
  have := le_of_mul_le_mul_left (show D*(a:ℤ) ≤ D*0 by linarith only [ub]) pos
  omega

#print axioms totalSelected
#print axioms jointBare.admissible
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.Maximum
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support choices)

theorem attaining (lower : ∀ v ∈ points, v.attained)
    {b : Branch} {f : Support} (vb : b.valid 35) (ok : retained f b) :
    ∃ h a D L U, Eight.valid 94 35 b f h a ∧ firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f h a (maxCrossing f b) 177 D L U sharp := by
  unfold maxCrossing
  cases key : points.find? (hit f b) with
  | none =>
    obtain ⟨valid,D,L,U,unit,profile⟩ := bareProfile177 vb ok
    exact ⟨_,_,D,L,U,valid,unit,profile⟩
  | some v =>
    have hp := List.mem_of_find?_eq_some key
    have flags := List.find?_some key
    simp only [hit,Bool.and_eq_true,beq_iff_eq] at flags
    obtain ⟨rfl,rfl⟩ := flags
    obtain ⟨h,a,D,L,U,unit,all⟩ := lower v hp
    exact ⟨h,a,D,L,U,(all false).admissible,unit,all⟩

#print axioms attaining
end Erdos151.Cap21.Paired
