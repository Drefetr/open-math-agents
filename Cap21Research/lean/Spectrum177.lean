import Maximum177
import SpectrumEnds
import SpectrumGrid
import SpectrumInterval

/-! Full-domain integral crossing spectra for the order-177 profile model
    at support 94, deletion index 35 and peak −20. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support}

theorem spectrumEnds177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a, Fixed b f h a 0 ∧ Fixed b f h a (maxCrossing f b) := by
  unfold maxCrossing
  cases key : points.find? (hit f b) with
  | none =>
    obtain ⟨_,zero⟩ := bareProfile177 vb ok
    exact ⟨_,_,zero,zero⟩
  | some v =>
    have hp := List.mem_of_find?_eq_some key
    have flags := List.find?_some key
    simp only [hit,Bool.and_eq_true,beq_iff_eq] at flags
    obtain ⟨rfl,rfl⟩ := flags
    exact allEnds v hp

/-- A fixed H, A, first host and positive denominator suffice for the whole
    interval. For each X one assignment passes both incidence tests. -/
theorem spectrumWitness177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      ∀ X ≤ maxCrossing f b, ∃ L U, firstUnit D L (First.root f) ∧
        ∀ sharp, jointBare b f h a X 177 D L U sharp := by
  obtain ⟨h,a,left,right⟩ := spectrumEnds177 vb ok
  obtain ⟨D,pos,all⟩ := Spectrum.common left right
  obtain ⟨_,_,_,_,zero⟩ := left
  refine ⟨h,a,D,(zero false).admissible,pos,?_⟩
  intro X le
  obtain ⟨L,U,first,both,cross⟩ := all X (Nat.zero_le _) le
  exact ⟨L,U,first,fun sharp => ⟨both sharp,cross⟩⟩

/-- No restriction on H, A, denominator or host choices in bareCounts. -/
theorem spectrum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    bareCounts f b sharp = Set.Icc 0 (maxCrossing f b) := by
  ext X
  constructor
  · exact fun mem => ⟨Nat.zero_le _,(maximum177 vb ok sharp).2 mem⟩
  · intro mem
    obtain ⟨h,a,D,_,_,all⟩ := spectrumWitness177 vb ok
    obtain ⟨L,U,_,both⟩ := all X mem.2
    exact ⟨h,a,D,L,U,both sharp⟩

/-- The earlier discarded first-host branch has empty spectrum. -/
theorem spectrumClassification177 (vb : b.valid 35) (region : First.region f b)
    (sharp : Bool) (X : ℕ) :
    X ∈ bareCounts f b sharp ↔ retained f b ∧ X ≤ maxCrossing f b := by
  constructor
  · rintro ⟨h,a,D,L,U,joint⟩
    have ok := (bareClassification177 vb region sharp).mp ⟨h,a,X,D,L,U,joint⟩
    exact ⟨ok,(maximum177 vb ok sharp).2 ⟨h,a,D,L,U,joint⟩⟩
  · rintro ⟨ok,le⟩
    rw [spectrum177 vb ok sharp]
    exact ⟨Nat.zero_le _,le⟩

/-- Together with spectrumSize177, a duplicate-free enumeration. -/
theorem spectrumTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ spectrumTable ↔ b.valid 35 ∧ retained f b ∧ X ∈ bareCounts f b sharp := by
  rw [spectrumLookup177]
  refine and_congr_right fun vb => and_congr_right fun ok => ?_
  rw [spectrum177 vb ok sharp,Set.mem_Icc]
  exact ⟨fun le => ⟨Nat.zero_le _,le⟩,And.right⟩

/-- Even a separate signed price at each X cannot exclude this branch
    of the current checker. -/
theorem spectrumObstruction177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a, Eight.valid 94 35 b f h a ∧ First.Candidate (problem 177) (-20) (First.root f) ∧
      ∀ X ≤ maxCrossing f b, X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee : ℤ) (l : Bounds) (c : ℕ),
          ¬ Bare.Fits b f h a X (First.root f) (problem 177)
            o w rate price fee 94 35 (-20) l c := by
  obtain ⟨h,a,D,valid,_,all⟩ := spectrumWitness177 vb ok
  refine ⟨h,a,valid,firstCandidate177 f,?_⟩
  intro X le
  obtain ⟨_,_,unit,both⟩ := all X le
  exact ⟨le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ => bareObstruction unit (both _)⟩

#print axioms spectrumEnds177
#print axioms spectrumWitness177
#print axioms spectrum177
#print axioms spectrumClassification177
#print axioms spectrumTable177
#print axioms spectrumObstruction177
end Erdos151.Cap21.Paired
