import ZEnds177
import ZGrid177
import ZDual
import ZTrial
import ZGenerator

/-! Exact-Z classification of the entire order-177 crossing table.
    All witnesses work at the smallest Z compatible with their flag.
    No restriction on first host, denominator or row choices enters
    the upper implication. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (points hit)

variable {b : Branch} {f : Support}

/-- Arbitrary integral high-excess count, with all host weights free. -/
def zCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointZ b f h a X Z 177 D L U sharp}

theorem zEnds177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a, High.Fixed b f h a 0 (ZCount.least f) ∧
      High.Fixed b f h a (maxCrossing f b) (ZCount.least f) := by
  cases flag : f.high with
  | false =>
    obtain ⟨h,a,left,right⟩ := spectrumEnds177 vb ok
    simpa only [ZCount.least,flag,Bool.false_eq_true,if_false] using
      (show ∃ h a, High.Fixed b f h a 0 0 ∧ High.Fixed b f h a (maxCrossing f b) 0 from
        ⟨h,a,High.zero flag left,High.zero flag right⟩)
  | true =>
    have wet : dryOnly f b = false := by
      obtain ⟨c,d⟩ := f
      change d = true at flag
      subst d
      cases c <;> simp [dryOnly]
    have test := List.all_eq_true.mp (List.all_eq_true.mp Maximum.grid.2 f (Fork.mem_choices f))
      b (Layers.mem_branches.mpr vb)
    have some : (points.find? (hit f b)).isSome := by
      rw [List.find?_isSome,← List.any_eq_true,← beq_iff_eq.mp test]
      simp [positive,ok,wet]
    simp only [ZCount.least,flag,if_true,maxCrossing]
    cases key : points.find? (hit f b) with
    | none => simp [key] at some
    | some v =>
      have hp := List.mem_of_find?_eq_some key
      have flags := List.find?_some key
      simp only [hit,Bool.and_eq_true,beq_iff_eq] at flags
      obtain ⟨rfl,rfl⟩ := flags
      exact High.allHigh v (List.mem_filter.mpr ⟨hp,flag⟩)

/-- One choice of H, A, Z, first host and denominator per branch. -/
theorem zWitness177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      ∀ X ≤ maxCrossing f b, ∃ L U, firstUnit D L (First.root f) ∧
        ∀ sharp, jointZ b f h a X (ZCount.least f) 177 D L U sharp := by
  obtain ⟨h,a,left,right⟩ := zEnds177 vb ok
  obtain ⟨D,pos,all⟩ := High.common left right
  obtain ⟨_,_,_,_,zero⟩ := left
  exact ⟨h,a,D,(zero false).1.admissible,pos,fun X => all X (Nat.zero_le _)⟩

/-- One can require every high row to be the original, bare-free
    excess-13 first type. There is no need for any excess-12 row. -/
theorem zConcentration177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      ∀ X ≤ maxCrossing f b, ∃ L U, firstUnit D L (First.root f) ∧
        (∀ sharp, jointZ b f h a X (ZCount.least f) 177 D L U sharp) ∧
        ∀ y ∈ L, y.2.gone → 12 ≤ y.2.e →
          f.high = true ∧ y.2.role = Role.pre ∧ y.2.x = First.root f ∧ y.2.e = 13 ∧ y.2.B = 0 := by
  obtain ⟨h,a,D,valid,pos,all⟩ := zWitness177 vb ok
  refine ⟨h,a,D,valid,pos,?_⟩
  intro X le
  obtain ⟨L,U,first,both⟩ := all X le
  exact ⟨L,U,first,both,fun _ hy => (both true).concentrated first hy⟩

theorem zMinimum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool)
    {X : ℕ} (le : X ≤ maxCrossing f b) :
    IsLeast (zCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,D,_,_,all⟩ := zWitness177 vb ok
  obtain ⟨L,U,_,both⟩ := all X le
  refine ⟨⟨h,a,D,L,U,both sharp⟩,?_⟩
  rintro Z ⟨_,_,_,_,_,q⟩
  have support := q.support
  unfold ZCount.least
  split at support <;> simp_all only [if_true,if_false,Bool.false_eq_true] <;> omega

/-- Projecting integral Z leaves the original interval unchanged. -/
theorem zSpectrum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    {X | (zCounts f b sharp X).Nonempty} = Set.Icc 0 (maxCrossing f b) := by
  ext X
  constructor
  · rintro ⟨_,h,a,D,L,U,p⟩
    exact ⟨Nat.zero_le _,(maximum177 vb ok sharp).2 ⟨h,a,D,L,U,p.1⟩⟩
  · intro mem
    exact ⟨_,(zMinimum177 vb ok sharp mem.2).1⟩

/-- The 2,271 distinct pairs enumerated in spectrumTable still work.
    Conversely no additional pair can become feasible. -/
theorem zTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ spectrumTable ↔ b.valid 35 ∧ retained f b ∧
      (zCounts f b sharp X).Nonempty := by
  rw [spectrumLookup177]
  refine and_congr_right fun vb => and_congr_right fun ok => ?_
  change _ ↔ X ∈ {x | (zCounts f b sharp x).Nonempty}
  rw [zSpectrum177 vb ok sharp,Set.mem_Icc]
  exact ⟨fun h => ⟨Nat.zero_le _,h⟩,And.right⟩

theorem zObstruction177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) (First.root f) ∧
      ∀ X ≤ maxCrossing f b, X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : ℕ),
          ¬ ZCount.Fits b f h a X (ZCount.least f) (First.root f) (problem 177)
            o w rate price fee tax 94 35 (-20) l c := by
  obtain ⟨h,a,D,valid,_,all⟩ := zWitness177 vb ok
  refine ⟨h,a,valid,ZCount.least_valid _ _,firstCandidate177 f,?_⟩
  intro X le
  obtain ⟨_,_,unit,both⟩ := all X le
  exact ⟨le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => zObstruction unit (both _)⟩

theorem zCell177 : ¬ ZCount.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [ZCount.Cell,if_neg (by decide)] at cell
  let b : Branch := ⟨2,2⟩
  let f : Support := ⟨false,true⟩
  have vb : b.valid 35 := by unfold Branch.valid; decide
  have ok : retained f b := by decide
  obtain ⟨h,a,va,vz,first,all⟩ := zObstruction177 vb ok
  obtain ⟨bound,impossible⟩ := all _ le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ bound _ vz _ first
  exact impossible _ _ _ _ _ _ _ _ fit

theorem zCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (ds : List ZCount.Direction) :
    ZCount.checkCell (problem 177) old first prior eight bare ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => zCell177 (ZCount.checkCell_sound ok)

theorem zNotCovered177 : ¬ ZCount.Covered (problem 177) :=
  fun h => zCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem zCovered178 : ZCount.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact ZCount.inherit_cell (bareCovered178 s k lo hi m bot top)

#print axioms zEnds177
#print axioms zWitness177
#print axioms zConcentration177
#print axioms zMinimum177
#print axioms zSpectrum177
#print axioms zTable177
#print axioms zObstruction177
#print axioms zCell177
#print axioms zCheck177
#print axioms zNotCovered177
#print axioms zCovered178
end Erdos151.Cap21.Paired
