import SixthRanges177
import SixthEnds177
import SixthExclusions
import SixthGap
import SixthBridge
import SixthDual
import SixthGenerator
import SixthContacts
import Fifth177

/-! Complete projection of the six-deletion relaxation at (94,35,-20).
    The full-domain exclusions do not fix the first six hosts, the
    denominator, the survivor counts or the high-deletion count. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)
open StepSix (blocked)

variable {f : Support} {b : Branch} {X : ℕ}

def sixthCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointSixth b f h a X Z 177 D L U sharp}

theorem sixthCandidate177 {D L U z t w u j v} (unit : sixthUnit D L z t w u j v)
    (live : jointLive 177 D L U) : Sixth.Candidate (problem 177) (-20) z t w u j v := by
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
    unfold Sixth.copies Fifth.copies Fourth.copies Third.copies at le
    split at le <;> split at le <;> split at le <;> split at le <;> split at le <;> omega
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
  · exact of_decide_eq_true (List.all_eq_true.mp unit.1.1.1.1.1.2 y hy) on
  · exact lo
  · exact up
  · exact left
  · exact right
  · exact ok.2.2.1 pre

/-- One sextuple per interval, with fixed states. All integer counts except X are fixed,
    and the same profile works for either incidence mode. -/
theorem sixthWitness177 (hit : ((f,b),X) ∈ sixthTable) :
    ∃ h a z v w t r y D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      Fifth.Candidate (problem 177) (-20) z v w t r ∧
      Sixth.Candidate (problem 177) (-20) z v w t r y ∧
      ∀ x ≤ X, ∃ L U, sixthUnit D L z v w t r y ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := sixthEndFor177 hit
  obtain ⟨h,a,z,v,w,t,r,y,left,right⟩ := sixthEnds177 _ mem
  obtain ⟨D,pos,all⟩ := StepSix.common left right
  obtain ⟨_,_,_,unit,zero⟩ := left
  have live := (zero false).1.1.live
  exact ⟨h,a,z,v,w,t,r,y,D,(zero false).1.admissible,pos,thirdFirst177 unit.1.1.1.1.1 live,
    secondCandidate177 unit.1.1.1.1 live,thirdCandidate177 unit.1.1.1 live,
    fourthCandidate177 unit.1.1 live,fifthCandidate177 unit.1 live,sixthCandidate177 unit live,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem sixthMinimum177 (hit : ((f,b),X) ∈ sixthTable) (sharp : Bool) :
    IsLeast (sixthCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,z,v,w,t,r,y,D,_,_,_,_,_,_,_,_,all⟩ := sixthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  have old := (sixthLookup177 _ _ _).mp hit
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,_,_,_,_,unit⟩,?_⟩
  rintro Z ⟨h',a',d,l,u,p⟩
  exact (fifthMinimum177 old.1 sharp).2 ⟨h',a',d,l,u,p.previous⟩

theorem sixthTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ sixthTable ↔ b.valid 35 ∧ retained f b ∧
      (sixthCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (fifthTable177 _ _ sharp _).mp ((sixthLookup177 _ _ _).mp hit).1
    exact ⟨vb,ok,_,(sixthMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    have old := (fifthTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,p.previous⟩
    refine (sixthLookup177 _ _ _).mpr ⟨old,?_⟩
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepSix.impossible bad hx p

theorem sixthProjection177 (sharp : Bool) :
    sixthTable.Nodup ∧ sixthTable.length = 1848 ∧
    ∀ f b X, ((f,b),X) ∈ sixthTable ↔ b.valid 35 ∧ retained f b ∧
      (sixthCounts f b sharp X).Nonempty :=
  ⟨sixthSize177.1,sixthSize177.2.1,fun f b => sixthTable177 f b sharp⟩

theorem sixthRange177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    (b.valid 35 ∧ retained f b ∧ (sixthCounts f b sharp X).Nonempty) ↔
      ∃ hi, (⟨f,b,hi⟩ : Point) ∈ sixthEnds ∧ X ≤ hi :=
  (sixthTable177 f b sharp X).symm.trans (sixthIntervals177 f b X)

theorem sixthClassification177 (old : ((f,b),X) ∈ fifthTable) (sharp : Bool) :
    (sixthCounts f b sharp X).Nonempty ↔
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  obtain ⟨vb,ok,_⟩ := (fifthTable177 _ _ sharp _).mp old
  change ((f,b),X) ∈ fourthTable at old
  simpa only [vb,ok,old,true_and] using
    (sixthTable177 f b sharp X).symm.trans (sixthLookup177 f b X)

/-- Six cumulative score thresholds suffice to
    recover the full six-state projection on the previous table. -/
theorem sixthBand177 (old : ((f,b),X) ∈ fifthTable) (sharp : Bool) :
    (sixthCounts f b sharp X).Nonempty ↔
      ∃ h a D L U i, jointBare b f h a X 177 D L U sharp ∧ StepSix.Band D L i := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,⟨prior,_⟩,z,v,w,t,r,y,unit⟩
    obtain ⟨i,ht⟩ := StepSix.toBand unit
    exact ⟨h,a,D,L,U,i,prior,ht⟩
  · rintro ⟨h,a,D,L,U,i,prior,ht⟩
    apply (sixthClassification177 old sharp).mpr
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepSix.barred bad hx prior ht

/-- Exact projection using only the previous relaxation and six tests
    that the score masses avoid the open interval (5D, 6D). The two
    existential witnesses need not have the same host weights. -/
theorem sixthGaps177 (old : ((f,b),X) ∈ fifthTable) (sharp : Bool) :
    (sixthCounts f b sharp X).Nonempty ↔
      ∃ h a Z D L U, jointFifth b f h a X Z 177 D L U sharp ∧ StepSix.SixGaps D L := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,p⟩
    have prior := p.previous
    obtain ⟨⟨base,_⟩,z,v,w,t,r,y,unit⟩ := p
    exact ⟨h,a,Z,D,L,U,prior,StepSix.necessary base.1.live.1.1.1.2.1.1 unit⟩
  · rintro ⟨h,a,Z,D,L,U,⟨⟨prior,_⟩,z,v,w,t,r,unit⟩,gaps⟩
    obtain ⟨i,band⟩ := StepSix.ofGaps prior.1.live.1.1.1.2.1.1 unit gaps
    exact (sixthBand177 old sharp).mpr ⟨h,a,D,L,U,i,prior,band⟩

theorem sixthObstruction177 (hit : ((f,b),X) ∈ sixthTable) :
    ∃ h a z v w t r y, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      Fifth.Candidate (problem 177) (-20) z v w t r ∧
      Sixth.Candidate (problem 177) (-20) z v w t r y ∧ X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (prices : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : Sixth.Premium),
          ¬ Sixth.Fits b f h a X (ZCount.least f) z v w t r y (problem 177)
            o prices rate price fee tax 94 35 (-20) l c := by
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp ((thirdLookup177 _ _ _).mp ((fourthLookup177 _ _ _).mp ((sixthLookup177 _ _ _).mp hit).1).1).1
  obtain ⟨h,a,z,v,w,t,r,y,D,valid,_,one,two,three,four,five,six,all⟩ := sixthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  exact ⟨h,a,z,v,w,t,r,y,valid,ZCount.least_valid _ _,one,two,three,four,five,six,
    le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => sixthObstruction unit (both _)⟩

theorem sixthCell177 : ¬ Sixth.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [Sixth.Cell,if_neg (by decide)] at cell
  let f : Support := ⟨false,false⟩
  let b : Branch := ⟨1,1⟩
  have hit : ((f,b),0) ∈ sixthTable := (sixthIntervals177 _ _ _).mpr
    ⟨22,by decide +kernel,by decide⟩
  obtain ⟨h,a,z,v,w,t,r,y,va,vz,first,two,three,four,five,six,le,bad⟩ := sixthObstruction177 hit
  obtain ⟨vb,_,_⟩ := (sixthTable177 _ _ false _).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ le _ vz _ first v two w three t four r five y six
  exact bad _ _ _ _ _ _ _ _ fit

theorem sixthCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (two : List Second.Direction) (three : List Third.Direction) (four : List Fourth.Direction)
    (five : List Fifth.Direction) (ds : List Sixth.Direction) :
    Sixth.checkCell (problem 177) old first prior eight bare high two three four five ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => sixthCell177 (Sixth.checkCell_sound ok)

theorem sixthNotCovered177 : ¬ Sixth.Covered (problem 177) :=
  fun h => sixthCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem sixthCovered178 : Sixth.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Sixth.inherit_cell (fifthCovered178 s k lo hi m bot top)

#print axioms sixthCandidate177
#print axioms sixthWitness177
#print axioms sixthMinimum177
#print axioms sixthTable177
#print axioms sixthProjection177
#print axioms sixthRange177
#print axioms sixthClassification177
#print axioms sixthBand177
#print axioms sixthGaps177
#print axioms sixthObstruction177
#print axioms sixthCell177
#print axioms sixthCheck177
#print axioms sixthNotCovered177
#print axioms sixthCovered178
end Erdos151.Cap21.Paired
