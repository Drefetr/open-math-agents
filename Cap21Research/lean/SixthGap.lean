import SixthBand

/-! A profile with five reserved states has exact preliminary score counts
    below five units. To clip counts at six, it suffices to exclude each
    open interval (5D, 6D). -/
namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial LiveCell

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r y : State} {g : ℤ}

def Gap (D : ℤ) (L : Profile) (g : ℤ) :=
  ws L (bandWeight g) ≤ 5*D ∨ 6*D ≤ ws L (bandWeight g)

def SixGaps (D : ℤ) (L : Profile) :=
  Gap D L 1 ∧ Gap D L 2 ∧ Gap D L 3 ∧ Gap D L 4 ∧ Gap D L 5 ∧ Gap D L 6

private theorem gap {i : ℕ} (pos : 0 < D) (p : Clip D (ws L (bandWeight g)) i) : Gap D L g := by
  by_cases h : i < 6
  · left
    rw [p.2 h,mul_comm]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  · right
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by omega : (6:ℤ) ≤ i) pos.le).trans p.1

theorem necessary (pos : 0 < D) (u : sixthUnit D L z v w t r y) : SixGaps D L := by
  obtain ⟨_,b⟩ := toBand u
  exact ⟨gap pos b.one,gap pos b.two,gap pos b.three,gap pos b.four,gap pos b.five,gap pos b.six⟩

private theorem clip_of_gap (u : fifthUnit D L z v w t r) (ok : Gap D L g) :
    ∃ i ≤ 6, Clip D (ws L (bandWeight g)) i := by
  rcases ok with low|high
  · rcases StepFive.threshold u g with le|⟨n,hn,eq⟩
    · exact ⟨5,by decide,by norm_num [Clip]; omega⟩
    · exact ⟨n,by omega,eq.ge,fun _ => eq⟩
  · exact ⟨6,le_rfl,by norm_num [Clip]; omega⟩

private theorem mono {a b : ℤ} {i j : ℕ} (pos : 0 < D)
    (h : a ≤ b) (top : j ≤ 6)
    (x : Clip D (ws L (bandWeight a)) i) (y : Clip D (ws L (bandWeight b)) j) : j ≤ i := by
  by_cases low : i < 6
  · have less : ws L (bandWeight b) ≤ ws L (bandWeight a) := by
      apply Seven.ws_mono
      intro u _
      unfold bandWeight
      split
      · rename_i f
        rw [if_pos ⟨f.1,h.trans f.2⟩]
      · split <;> decide
    rw [x.2 low] at less
    exact_mod_cast (le_of_mul_le_mul_left (y.1.trans less) pos)
  · omega

theorem ofGaps (pos : 0 < D) (u : fifthUnit D L z v w t r) (gaps : SixGaps D L) :
    ∃ i, Band D L i := by
  obtain ⟨a,b,c,d,e,f⟩ := gaps
  obtain ⟨i,hi,v₁⟩ := clip_of_gap u a
  obtain ⟨j,hj,v₂⟩ := clip_of_gap u b
  obtain ⟨k,hk,v₃⟩ := clip_of_gap u c
  obtain ⟨l,hl,v₄⟩ := clip_of_gap u d
  obtain ⟨m,hm,v₅⟩ := clip_of_gap u e
  obtain ⟨n,hn,v₆⟩ := clip_of_gap u f
  exact ⟨⟨i,j,k,l,m,n⟩,⟨hi,mono pos (by decide) hj v₁ v₂,mono pos (by decide) hk v₂ v₃,
    mono pos (by decide) hl v₃ v₄,mono pos (by decide) hm v₄ v₅,mono pos (by decide) hn v₅ v₆⟩,
    v₁,v₂,v₃,v₄,v₅,v₆⟩

#print axioms necessary
#print axioms ofGaps
end Erdos151.Cap21.Limit.StepSix
