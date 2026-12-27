import SecondEnds177
import SecondExclusions
import SecondBridge
import SecondDual
import SecondGenerator
import Z177

/-! Complete projection of the two-deletion relaxation at (94,35,-20).
    The full-domain exclusions do not fix the first or second host, the
    denominator, the survivor counts or the high-deletion count. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)
open StepTwo (blocked)

variable {f : Support} {b : Branch} {X : ℕ}

def secondCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointSecond b f h a X Z 177 D L U sharp}

theorem secondCandidate177 {D L U z v} (unit : secondUnit D L z v)
    (live : jointLive 177 D L U) : Second.Candidate (problem 177) (-20) z v := by
  have pos := live.1.1.1.2.1.1
  have some : ∃ y ∈ L, y.2.role = Role.pre ∧ v.hit y.2.x y.2.e y.2.B := by
    by_contra! h
    have zero : ws L (stepWeight v) = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      simp only [stepWeight]
      split
      · rename_i test
        exact (h u hu test.1 test.2).elim
      · exact mul_zero _
    have le := unit.2.2.1
    rw [zero] at le
    split at le <;> omega
  obtain ⟨y,hy,pre,hx,he,hB⟩ := some
  have gr : y.2.graph := by simp [Sample.graph,pre]
  have on : y.2.onSet := Or.inr (Or.inl pre)
  have mem : y ∈ withTags L (tags U) := by simp [withTags,hy,gr]
  have ok := of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 y mem)
  obtain ⟨lo,up,left,right⟩ := ok.2.1 (Or.inl pre)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,unit.2.1⟩ <;>
    simp only [First.same_iff.mp hx,← he,← hB]
  · exact (ok.1 gr).1
  · exact (ok.1 gr).2.trans (decide_eq_true on)
  · exact of_decide_eq_true (List.all_eq_true.mp unit.1.2 y hy) on
  · exact lo
  · exact up
  · exact left
  · exact right
  · exact ok.2.2.1 pre

/-- One fixed ordered pair, denominator, H, A and least Z for the entire
    interval. Both incidence modes use the same profile at each count. -/
theorem secondWitness177 (hit : ((f,b),X) ∈ secondTable) :
    ∃ h a v D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      Second.Candidate (problem 177) (-20) (First.root f) v ∧
      ∀ x ≤ X, ∃ L U, secondUnit D L (First.root f) v ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := endFor177 hit
  obtain ⟨h,a,v,left,right⟩ := secondEnds177 _ mem
  obtain ⟨D,pos,all⟩ := StepTwo.common left right
  obtain ⟨_,_,_,first,zero⟩ := left
  exact ⟨h,a,v,D,(zero false).1.admissible,pos,secondCandidate177 first (zero false).1.1.live,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem secondMinimum177 (hit : ((f,b),X) ∈ secondTable) (sharp : Bool) :
    IsLeast (secondCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,v,D,_,_,_,all⟩ := secondWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp hit
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,unit⟩,?_⟩
  rintro Z ⟨_,_,_,_,_,p,_⟩
  exact (zMinimum177 vb ok sharp le).2 ⟨_,_,_,_,_,p⟩

theorem secondTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ secondTable ↔ b.valid 35 ∧ retained f b ∧
      (secondCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (secondLookup177 _ _ _).mp hit
    exact ⟨vb,ok,_,(secondMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    exact (secondLookup177 _ _ _).mpr ⟨vb,ok,
      (maximum177 vb ok sharp).2 ⟨h,a,D,L,U,p.1.1⟩,fun bad =>
        StepTwo.impossible (v:=⟨f,b,X⟩) bad p⟩

theorem secondClassification177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    (secondCounts f b sharp X).Nonempty ↔
      X ≤ maxCrossing f b ∧ (⟨f,b,X⟩ : Point) ∉ blocked := by
  simpa only [vb,ok,true_and] using
    (secondTable177 f b sharp X).symm.trans (secondLookup177 f b X)

/-- After projection to branch and X, one score split gives exactly
    the same answer as imposing the two ordered units and integral Z.
    The two existential witnesses may be different. -/
theorem secondBand177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    (secondCounts f b sharp X).Nonempty ↔
      ∃ h a D L U, jointBare b f h a X 177 D L U sharp ∧
        ∃ large, side L D (StepTwo.cutoff f) large := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,⟨prior,_⟩,z,v,unit⟩
    exact ⟨h,a,D,L,U,prior,unit.split prior.1.live.1.1.1.2.1.1 _⟩
  · rintro ⟨h,a,D,L,U,prior,large,regime⟩
    refine (secondClassification177 vb ok sharp).mpr
      ⟨(maximum177 vb ok sharp).2 ⟨h,a,D,L,U,prior⟩,?_⟩
    intro bad
    have gap := StepTwo.forcedGap (v:=⟨f,b,X⟩) bad prior
    cases large
    · exact (not_le_of_gt gap.1) regime
    · exact (not_le_of_gt gap.2) regime

theorem secondObstruction177 (hit : ((f,b),X) ∈ secondTable) :
    ∃ h a v, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) (First.root f) ∧
      Second.Candidate (problem 177) (-20) (First.root f) v ∧ X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : Second.Premium),
          ¬ Second.Fits b f h a X (ZCount.least f) (First.root f) v (problem 177)
            o w rate price fee tax 94 35 (-20) l c := by
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp hit
  obtain ⟨h,a,v,D,valid,_,candidate,all⟩ := secondWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  exact ⟨h,a,v,valid,ZCount.least_valid _ _,firstCandidate177 f,candidate,
    le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => secondObstruction unit (both _)⟩

theorem secondCell177 : ¬ Second.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [Second.Cell,if_neg (by decide)] at cell
  let f : Support := ⟨false,false⟩
  let b : Branch := ⟨1,1⟩
  have hit : ((f,b),0) ∈ secondTable := (secondLookup177 _ _ _).mpr (by unfold Branch.valid; decide +kernel)
  obtain ⟨h,a,v,va,vz,first,second,le,bad⟩ := secondObstruction177 hit
  obtain ⟨vb,_,_⟩ := (secondLookup177 _ _ _).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ le _ vz _ first v second
  exact bad _ _ _ _ _ _ _ _ fit

theorem secondCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (ds : List Second.Direction) :
    Second.checkCell (problem 177) old first prior eight bare high ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => secondCell177 (Second.checkCell_sound ok)

theorem secondNotCovered177 : ¬ Second.Covered (problem 177) :=
  fun h => secondCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem secondCovered178 : Second.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Second.inherit_cell (zCovered178 s k lo hi m bot top)

#print axioms secondCandidate177
#print axioms secondWitness177
#print axioms secondMinimum177
#print axioms secondTable177
#print axioms secondClassification177
#print axioms secondBand177
#print axioms secondObstruction177
#print axioms secondCell177
#print axioms secondCheck177
#print axioms secondNotCovered177
#print axioms secondCovered178
end Erdos151.Cap21.Paired
