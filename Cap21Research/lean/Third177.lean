import ThirdRanges177
import ThirdEnds177
import ThirdExclusions
import ThirdBridge
import ThirdDual
import ThirdGenerator
import Second177

/-! Complete projection of the three-deletion relaxation at (94,35,-20).
    The full-domain exclusions do not fix the first three hosts, the
    denominator, the survivor counts or the high-deletion count. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)
open StepThree (blocked)

variable {f : Support} {b : Branch} {X : ℕ}

def thirdCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointThird b f h a X Z 177 D L U sharp}

theorem thirdFirst177 {D L U z} (unit : firstUnit D L z) (live : jointLive 177 D L U) :
    First.Candidate (problem 177) (-20) z := by
  obtain ⟨y,hy,pre,rfl,e,B⟩ := first_present live.1.1.1.2.1.1 unit
  have gr : y.2.graph := by simp [Sample.graph,pre]
  have on : y.2.onSet := Or.inr (Or.inl pre)
  have mem : y ∈ withTags L (tags U) := by simp [withTags,hy,gr]
  have ok := of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 y mem)
  exact ⟨(ok.1 gr).1,(ok.1 gr).2.trans (decide_eq_true on),by rw [← e,← B]; exact ok.2.2.1 pre⟩

theorem thirdCandidate177 {D L U z u v} (unit : thirdUnit D L z u v)
    (live : jointLive 177 D L U) : Third.Candidate (problem 177) (-20) z u v := by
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
    unfold Third.copies at le
    split at le <;> split at le <;> omega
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
  · exact of_decide_eq_true (List.all_eq_true.mp unit.1.1.2 y hy) on
  · exact lo
  · exact up
  · exact left
  · exact right
  · exact ok.2.2.1 pre

/-- The ordered triple, denominator, H, A and minimum Z can be fixed
    throughout an interval. Only the host and tag weights need vary. -/
theorem thirdWitness177 (hit : ((f,b),X) ∈ thirdTable) :
    ∃ h a z v w D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      ∀ x ≤ X, ∃ L U, thirdUnit D L z v w ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := thirdEndFor177 hit
  obtain ⟨h,a,z,v,w,left,right⟩ := thirdEnds177 _ mem
  obtain ⟨D,pos,all⟩ := StepThree.common left right
  obtain ⟨_,_,_,unit,zero⟩ := left
  have live := (zero false).1.1.live
  exact ⟨h,a,z,v,w,D,(zero false).1.admissible,pos,thirdFirst177 unit.1.1 live,
    secondCandidate177 unit.1 live,thirdCandidate177 unit live,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem thirdMinimum177 (hit : ((f,b),X) ∈ thirdTable) (sharp : Bool) :
    IsLeast (thirdCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,z,v,w,D,_,_,_,_,_,all⟩ := thirdWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  have old := (thirdLookup177 _ _ _).mp hit
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,_,unit⟩,?_⟩
  rintro Z ⟨h',a',d,l,u,p⟩
  exact (secondMinimum177 old.1 sharp).2 ⟨h',a',d,l,u,p.previous⟩

theorem thirdTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ thirdTable ↔ b.valid 35 ∧ retained f b ∧
      (thirdCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (secondLookup177 _ _ _).mp ((thirdLookup177 _ _ _).mp hit).1
    exact ⟨vb,ok,_,(thirdMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    have old := (secondTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,p.previous⟩
    refine (thirdLookup177 _ _ _).mpr ⟨old,?_⟩
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepThree.impossible bad hx p

theorem thirdRange177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    (b.valid 35 ∧ retained f b ∧ (thirdCounts f b sharp X).Nonempty) ↔
      ∃ hi, (⟨f,b,hi⟩ : Point) ∈ thirdEnds ∧ X ≤ hi :=
  (thirdTable177 f b sharp X).symm.trans (thirdIntervals177 f b X)

theorem thirdClassification177 (old : ((f,b),X) ∈ secondTable) (sharp : Bool) :
    (thirdCounts f b sharp X).Nonempty ↔
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  obtain ⟨vb,ok,_⟩ := (secondLookup177 _ _ _).mp old
  simpa only [vb,ok,old,true_and] using
    (thirdTable177 f b sharp X).symm.trans (thirdLookup177 f b X)

/-- For these prior pairs, the score buckets alone give the exact same
    projection as three whole states. The witnesses may be reweighted. -/
theorem thirdBand177 (old : ((f,b),X) ∈ secondTable) (sharp : Bool) :
    (thirdCounts f b sharp X).Nonempty ↔
      ∃ h a D L U, jointBare b f h a X 177 D L U sharp ∧
        (∃ large, side L D 4 large) ∧ ∃ t, StepThree.Band D L t := by
  constructor
  · rintro ⟨Z,h,a,D,L,U,⟨prior,_⟩,z,v,w,unit⟩
    have pos := prior.1.live.1.1.1.2.1.1
    exact ⟨h,a,D,L,U,prior,unit.1.split pos _,_,StepThree.toBand pos unit⟩
  · rintro ⟨h,a,D,L,U,prior,⟨large,regime⟩,t,ht⟩
    apply (thirdClassification177 old sharp).mpr
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => StepThree.barred bad hx prior regime ht

theorem thirdObstruction177 (hit : ((f,b),X) ∈ thirdTable) :
    ∃ h a z v w, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧ X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (r : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : Third.Premium),
          ¬ Third.Fits b f h a X (ZCount.least f) z v w (problem 177)
            o r rate price fee tax 94 35 (-20) l c := by
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp ((thirdLookup177 _ _ _).mp hit).1
  obtain ⟨h,a,z,v,w,D,valid,_,one,two,three,all⟩ := thirdWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  exact ⟨h,a,z,v,w,valid,ZCount.least_valid _ _,one,two,three,
    le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => thirdObstruction unit (both _)⟩

theorem thirdCell177 : ¬ Third.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [Third.Cell,if_neg (by decide)] at cell
  let f : Support := ⟨false,false⟩
  let b : Branch := ⟨1,1⟩
  have hit : ((f,b),0) ∈ thirdTable := by decide +kernel
  obtain ⟨h,a,z,v,w,va,vz,first,two,three,le,bad⟩ := thirdObstruction177 hit
  obtain ⟨vb,_,_⟩ := (thirdTable177 _ _ false _).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ le _ vz _ first v two w three
  exact bad _ _ _ _ _ _ _ _ fit

theorem thirdCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (two : List Second.Direction) (ds : List Third.Direction) :
    Third.checkCell (problem 177) old first prior eight bare high two ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => thirdCell177 (Third.checkCell_sound ok)

theorem thirdNotCovered177 : ¬ Third.Covered (problem 177) :=
  fun h => thirdCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem thirdCovered178 : Third.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Third.inherit_cell (secondCovered178 s k lo hi m bot top)

#print axioms thirdFirst177
#print axioms thirdCandidate177
#print axioms thirdWitness177
#print axioms thirdMinimum177
#print axioms thirdTable177
#print axioms thirdRange177
#print axioms thirdClassification177
#print axioms thirdBand177
#print axioms thirdObstruction177
#print axioms thirdCell177
#print axioms thirdCheck177
#print axioms thirdNotCovered177
#print axioms thirdCovered178
end Erdos151.Cap21.Paired
