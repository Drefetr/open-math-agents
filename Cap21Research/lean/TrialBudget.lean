import Refinement20
import Profiles21

/-! Positive-part inequalities for inactive and initially active survivors.
    Both terminal degrees belong to the same initial vertex. -/
namespace Erdos151.Adaptive.Trial
open Finset Erdos151.GeneralLower.PaidDeletion.DirectBand

def gap (r d : ℤ) := max 0 (r-d)

theorem gap_pair {w d₀ d₁ : ℤ} (h : d₀ + d₁ ≤ w) (r : ℤ) :
    gap (2*r) w ≤ gap r d₀ + gap r d₁ := by
  unfold gap
  omega

/-- A pair of weighted histograms, retaining all initial survivor rows
    and pooling the two tagged terminal degrees. -/
structure Marginals where
  hosts : (CutRow → ℤ) → ℤ
  tags : (ℕ → ℤ) → ℤ

/-- An assignment with the prescribed histograms. Splitting a weight among
    several pairs is allowed. The positive common multiplier clears any
    further denominators. The two degrees can differ. Only the upper bound
    is required, so exclusion also rules out assignments with both bounds. -/
def Marginals.Matched (m : Marginals) : Prop :=
  ∃ (ι : Type) (A : Finset ι) (x : ι → CutRow) (d : Bool → ι → ℕ)
    (w : ι → ℕ) (D : ℤ), 0 < D ∧
    (∀ i ∈ A, (d false i : ℤ) + d true i ≤ (x i).width) ∧
    (∀ f, D * m.hosts f = ∑ i ∈ A, (w i : ℤ) * f (x i)) ∧
    (∀ g, D * m.tags g = ∑ i ∈ A, (w i : ℤ) * (g (d false i) + g (d true i)))

def Marginals.deficit (m : Marginals) (r : ℤ) : ℤ :=
  m.hosts (fun x => gap (2*r) x.width) - m.tags (fun d => gap r d)

theorem Marginals.Matched.cut {m : Marginals} (h : m.Matched) (r : ℤ) :
    m.deficit r ≤ 0 := by
  obtain ⟨ι,A,x,d,w,D,pos,fit,hosts,tags⟩ := h
  unfold deficit
  apply sub_nonpos.mpr
  apply le_of_mul_le_mul_left _ pos
  rw [hosts,tags]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (gap_pair (fit i hi) r) (Int.natCast_nonneg _)

variable {n s k : ℕ} {t : Trial n}

def activeRows (t : Trial n) : Marginals :=
  ⟨fun f => ∑ i ∈ t.tagged, f (t.row i),
   fun g => ∑ i ∈ t.tagged, (g (t.degree false i) + g (t.degree true i))⟩

theorem Ready.matched (h : t.Ready s k) : t.activeRows.Matched := by
  refine ⟨Fin n,t.tagged,t.row,t.degree,fun _ => 1,1,by decide,?_,?_,?_⟩
  · intro i hi
    have keep := (mem_sdiff.mp hi).2
    exact (h.survivorBounds i (fun e => keep (mem_insert_of_mem e))
      (fun e => keep (mem_insert.mpr (.inl e)))).2
  · intro f
    simp [activeRows]
  · intro g
    simp [activeRows]

theorem Ready.activeCut (h : t.Ready s k) (r : ℤ) :
    (∑ x ∈ t.tagged, gap (2*r) (t.row x).width) ≤
    ∑ x ∈ t.tagged, (gap r (t.degree false x) + gap r (t.degree true x)) :=
  sub_nonpos.mp (h.matched.cut r)

theorem Ready.cut (h : t.Ready s k) (r : ℤ) :
    (∑ x, if (t.row x).live then 0 else gap (2*r) (t.row x).width) ≤
    ∑ x, if (t.row x).live then 0 else
      gap r (t.degree false x) + gap r (t.degree true x) := by
  apply sum_le_sum
  intro x _
  cases hx : (t.row x).live
  · simpa using gap_pair (h.budget x hx) r
  · simp

/-- Difference of the two sides after grouping the inactive vertices
    and their comparison degrees. Each d0 entry represents one side. -/
def charge (r : ℤ) (idle degree : Bool) (x : CutRow) (d : ℕ) : ℤ :=
  (if idle then gap (2*r) x.width else 0) - (if degree then gap r d else 0)

#print axioms gap_pair
#print axioms Marginals.Matched.cut
#print axioms Ready.matched
#print axioms Ready.activeCut
#print axioms Ready.cut
end Erdos151.Adaptive.Trial

namespace Erdos151.Cap20.Limit
open Erdos151.Adaptive.Trial Role
def violation (L : Profile) : ℤ :=
  ws L fun y => charge 16 (decide (y.role = idle)) (decide (y.role = d0)) y.x y.d

theorem violations20 :
    violation profile160 = 26 ∧ violation profile161 = 44642 ∧
    violation integral160 = 36 ∧ violation integral161 = 48 := by decide +kernel

#print axioms violations20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Erdos151.Adaptive.Trial Role
def violation (L : Profile) : ℤ :=
  ws L fun y => charge 16 (decide (y.role = idle)) (decide (y.role = d0)) y.x y.d

theorem violations21 :
    violation profile173 = 29693 ∧ violation profile174 = 25519 ∧
    violation profile175 = 16211 ∧ violation profile176 = 22880 ∧
    violation profile177 = 23788 ∧ violation profile178 = 1642673 := by decide +kernel

#print axioms violations21
end Erdos151.Cap21.Limit
