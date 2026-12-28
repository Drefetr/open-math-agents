import FourthRanges177
import FourthEnds177
import FourthExclusions
import FourthGap
import FourthBridge
import FourthDual
import FourthGenerator
import Third177

/-! Complete projection of the four-deletion relaxation at (94,35,-20).
    The full-domain exclusions do not fix the first four hosts, the
    denominator, the survivor counts or the high-deletion count. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)
open StepFour (blocked)

variable {f : Support} {b : Branch} {X : ℕ}

def fourthCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointFourth b f h a X Z 177 D L U sharp}

theorem fourthCandidate177 {D L U z w u v} (unit : fourthUnit D L z w u v)
    (live : jointLive 177 D L U) : Fourth.Candidate (problem 177) (-20) z w u v := by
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
    unfold Fourth.copies Third.copies at le
    split at le <;> split at le <;> split at le <;> omega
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
  · exact of_decide_eq_true (List.all_eq_true.mp unit.1.1.1.2 y hy) on
  · exact lo
  · exact up
  · exact left
  · exact right
  · exact ok.2.2.1 pre

/-- The ordered quadruple, denominator, H, A and minimum Z can be fixed
    throughout an interval. Only the host and tag weights need vary. -/
theorem fourthWitness177 (hit : ((f,b),X) ∈ fourthTable) :
    ∃ h a z v w t D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      ∀ x ≤ X, ∃ L U, fourthUnit D L z v w t ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := fourthEndFor177 hit
  obtain ⟨h,a,z,v,w,t,left,right⟩ := fourthEnds177 _ mem
  obtain ⟨D,pos,all⟩ := StepFour.common left right
  obtain ⟨_,_,_,unit,zero⟩ := left
  have live := (zero false).1.1.live
  exact ⟨h,a,z,v,w,t,D,(zero false).1.admissible,pos,thirdFirst177 unit.1.1.1 live,
    secondCandidate177 unit.1.1 live,thirdCandidate177 unit.1 live,fourthCandidate177 unit live,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem fourthMinimum177 (hit : ((f,b),X) ∈ fourthTable) (sharp : Bool) :
    IsLeast (fourthCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,z,v,w,t,D,_,_,_,_,_,_,all⟩ := fourthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  have old := (fourthLookup177 _ _ _).mp hit
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,_,_,unit⟩,?_⟩
  rintro Z ⟨h',a',d,l,u,p⟩
  exact (thirdMinimum177 old.1 sharp).2 ⟨h',a',d,l,u,p.previous⟩

theorem fourthTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ fourthTable ↔ b.valid 35 ∧ retained f b ∧
      (fourthCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (thirdTable177 _ _ sharp _).mp ((fourthLookup177 _ _ _).mp hit).1
    exact ⟨vb,ok,_,(fourthMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    have old := (thirdTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,p.previous⟩
    refine (fourthLookup177 _ _ _).mpr ⟨old,?_⟩
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepFour.impossible bad hx p

theorem fourthRange177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    (b.valid 35 ∧ retained f b ∧ (fourthCounts f b sharp X).Nonempty) ↔
      ∃ hi, (⟨f,b,hi⟩ : Point) ∈ fourthEnds ∧ X ≤ hi :=
  (fourthTable177 f b sharp X).symm.trans (fourthIntervals177 f b X)

theorem fourthClassification177 (old : ((f,b),X) ∈ thirdTable) (sharp : Bool) :
    (fourthCounts f b sharp X).Nonempty ↔
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  obtain ⟨vb,ok,_⟩ := (thirdTable177 _ _ sharp _).mp old
  simpa only [vb,ok,old,true_and] using
    (fourthTable177 f b sharp X).symm.trans (fourthLookup177 f b X)

/-- Five score thresholds and a single tagged subcount suffice to
    recover the full four-state projection on the previous table. -/
theorem fourthBand177 (old : ((f,b),X) ∈ thirdTable) (sharp : Bool) :
    (fourthCounts f b sharp X).Nonempty ↔
      ∃ h a D L U i, jointBare b f h a X 177 D L U sharp ∧ StepFour.Band D L i := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,⟨prior,_⟩,z,v,w,t,unit⟩
    obtain ⟨i,ht⟩ := StepFour.toBand unit
    exact ⟨h,a,D,L,U,i,prior,ht⟩
  · rintro ⟨h,a,D,L,U,i,prior,ht⟩
    apply (fourthClassification177 old sharp).mpr
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepFour.barred bad hx prior ht

/-- Exact projection using only the previous relaxation and five tests
    that the score masses avoid the open interval (3D, 4D). The two
    existential witnesses need not have the same host weights. -/
theorem fourthGaps177 (old : ((f,b),X) ∈ thirdTable) (sharp : Bool) :
    (fourthCounts f b sharp X).Nonempty ↔
      ∃ h a Z D L U, jointThird b f h a X Z 177 D L U sharp ∧ StepFour.FiveGaps D L := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,p⟩
    have prior := p.previous
    obtain ⟨⟨base,_⟩,z,v,w,t,unit⟩ := p
    exact ⟨h,a,Z,D,L,U,prior,StepFour.necessary base.1.live.1.1.1.2.1.1 unit⟩
  · rintro ⟨h,a,Z,D,L,U,⟨⟨prior,_⟩,z,v,w,unit⟩,gaps⟩
    obtain ⟨i,band⟩ := StepFour.ofGaps unit gaps
    exact (fourthBand177 old sharp).mpr ⟨h,a,D,L,U,i,prior,band⟩

theorem fourthObstruction177 (hit : ((f,b),X) ∈ fourthTable) :
    ∃ h a z v w t, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧ X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (r : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : Fourth.Premium),
          ¬ Fourth.Fits b f h a X (ZCount.least f) z v w t (problem 177)
            o r rate price fee tax 94 35 (-20) l c := by
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp ((thirdLookup177 _ _ _).mp ((fourthLookup177 _ _ _).mp hit).1).1
  obtain ⟨h,a,z,v,w,t,D,valid,_,one,two,three,four,all⟩ := fourthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  exact ⟨h,a,z,v,w,t,valid,ZCount.least_valid _ _,one,two,three,four,
    le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => fourthObstruction unit (both _)⟩

theorem fourthCell177 : ¬ Fourth.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [Fourth.Cell,if_neg (by decide)] at cell
  let f : Support := ⟨false,false⟩
  let b : Branch := ⟨1,1⟩
  have hit : ((f,b),0) ∈ fourthTable := (fourthIntervals177 _ _ _).mpr
    ⟨22,by decide +kernel,by decide⟩
  obtain ⟨h,a,z,v,w,t,va,vz,first,two,three,four,le,bad⟩ := fourthObstruction177 hit
  obtain ⟨vb,_,_⟩ := (fourthTable177 _ _ false _).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ le _ vz _ first v two w three t four
  exact bad _ _ _ _ _ _ _ _ fit

theorem fourthCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (two : List Second.Direction) (three : List Third.Direction) (ds : List Fourth.Direction) :
    Fourth.checkCell (problem 177) old first prior eight bare high two three ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => fourthCell177 (Fourth.checkCell_sound ok)

theorem fourthNotCovered177 : ¬ Fourth.Covered (problem 177) :=
  fun h => fourthCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem fourthCovered178 : Fourth.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Fourth.inherit_cell (thirdCovered178 s k lo hi m bot top)

#print axioms fourthCandidate177
#print axioms fourthWitness177
#print axioms fourthMinimum177
#print axioms fourthTable177
#print axioms fourthRange177
#print axioms fourthClassification177
#print axioms fourthBand177
#print axioms fourthGaps177
#print axioms fourthObstruction177
#print axioms fourthCell177
#print axioms fourthCheck177
#print axioms fourthNotCovered177
#print axioms fourthCovered178
end Erdos151.Cap21.Paired
