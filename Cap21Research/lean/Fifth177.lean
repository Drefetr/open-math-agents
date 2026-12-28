import FifthEnds177
import FifthBridge
import FifthContacts
import FifthDual
import FifthGenerator
import FifthDiagnostics177
import Fourth177

/-! Exact projection of the five-deletion relaxation at (94,35,-20).
    Restricting to five whole ordered records preserves every branch/X
    pair. The lift is existential. Some old weights must change. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)

variable {f : Support} {b : Branch} {X : ℕ}

def fifthCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointFifth b f h a X Z 177 D L U sharp}

theorem fifthCandidate177 {D L U z t w u v} (unit : fifthUnit D L z t w u v)
    (live : jointLive 177 D L U) : Fifth.Candidate (problem 177) (-20) z t w u v := by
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
    unfold Fifth.copies Fourth.copies Third.copies at le
    split at le <;> split at le <;> split at le <;> split at le <;> omega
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
  · exact of_decide_eq_true (List.all_eq_true.mp unit.1.1.1.1.2 y hy) on
  · exact lo
  · exact up
  · exact left
  · exact right
  · exact ok.2.2.1 pre

/-- One quintuple per interval, with no initial excess or bare-degree
    losses at any selected state. All integer counts except X are fixed,
    and the same profile works for either incidence mode. -/
theorem fifthWitness177 (hit : ((f,b),X) ∈ fifthTable) :
    ∃ h a z v w t r D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      Fifth.Candidate (problem 177) (-20) z v w t r ∧ standardFive v w t r ∧
      ∀ x ≤ X, ∃ L U, fifthUnit D L z v w t r ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := fourthEndFor177 hit
  obtain ⟨h,a,z,v,w,t,r,_,_,left,right,shape⟩ := fifthEnds177 _ mem
  obtain ⟨D,pos,all⟩ := StepFive.common left right
  obtain ⟨_,_,_,unit,zero⟩ := left
  have live := (zero false).1.1.live
  exact ⟨h,a,z,v,w,t,r,D,(zero false).1.admissible,pos,thirdFirst177 unit.1.1.1.1 live,
    secondCandidate177 unit.1.1.1 live,thirdCandidate177 unit.1.1 live,
    fourthCandidate177 unit.1 live,fifthCandidate177 unit live,shape,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem fifthMinimum177 (hit : ((f,b),X) ∈ fifthTable) (sharp : Bool) :
    IsLeast (fifthCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,z,v,w,t,r,D,_,_,_,_,_,_,_,_,all⟩ := fifthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,_,_,_,unit⟩,?_⟩
  rintro Z ⟨h',a',d,l,u,p⟩
  exact (fourthMinimum177 hit sharp).2 ⟨h',a',d,l,u,p.previous⟩

/-- Reweighting is essential for these particular four-state mixtures.
    No reordering or alternative choice of five states suffices on the
    old weights. The same branch and crossing count still have a lift. -/
theorem fifthRecovery177 {s : Pinned.Segment} {x : ℕ} (h : (s,x) ∈ Pinned.cases177) :
    (¬ ∃ z v w t r, fifthUnit s.den (s.mix x) z v w t r) ∧
    ∀ sharp, ZCount.least s.endpoint.flags ∈
      fifthCounts s.endpoint.flags s.endpoint.pair sharp x := by
  obtain ⟨hit,_,bad⟩ := Pinned.rejection h
  exact ⟨bad,fun sharp => (fifthMinimum177 (f:=s.endpoint.flags) (b:=s.endpoint.pair)
    (X:=x) hit sharp).1⟩

theorem fifthTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ fifthTable ↔ b.valid 35 ∧ retained f b ∧
      (fifthCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (fourthTable177 _ _ sharp _).mp hit
    exact ⟨vb,ok,_,(fifthMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    exact (fourthTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,p.previous⟩

theorem fifthRange177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    (b.valid 35 ∧ retained f b ∧ (fifthCounts f b sharp X).Nonempty) ↔
      ∃ hi, (⟨f,b,hi⟩ : Point) ∈ fifthEnds ∧ X ≤ hi :=
  (fifthTable177 f b sharp X).symm.trans (fifthIntervals177 f b X)

/-- Same projection for arbitrary valid retained flags, layer counts and
    crossing counts, even when the incidence modes are chosen separately. -/
theorem fifthClassification177 (vb : b.valid 35) (ok : retained f b) (sharp prior : Bool) (X : ℕ) :
    (fifthCounts f b sharp X).Nonempty ↔ (fourthCounts f b prior X).Nonempty := by
  simpa only [vb,ok,true_and] using
    (fifthTable177 f b sharp X).symm.trans (fourthTable177 f b prior X)

theorem fifthProjection177 (sharp : Bool) :
    fifthTable.Nodup ∧ fifthTable.length = 1867 ∧
    ∀ f b X, ((f,b),X) ∈ fifthTable ↔ b.valid 35 ∧ retained f b ∧
      (fifthCounts f b sharp X).Nonempty :=
  ⟨fifthSize177.2.1,fifthSize177.2.2.1,fun f b => fifthTable177 f b sharp⟩

theorem fifthObstruction177 (hit : ((f,b),X) ∈ fifthTable) :
    ∃ h a z v w t g, Eight.valid 94 35 b f h a ∧ ZCount.valid 35 f (ZCount.least f) ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      Fifth.Candidate (problem 177) (-20) z v w t g ∧ X ≤ Bare.ceiling (problem 177) 35 ∧
        ∀ (o : PriceCheck.Paired.Offer) (r : Prices) (rate price fee tax : ℤ) (l : Bounds) (c : Fifth.Premium),
          ¬ Fifth.Fits b f h a X (ZCount.least f) z v w t g (problem 177)
            o r rate price fee tax 94 35 (-20) l c := by
  obtain ⟨vb,ok,le,_⟩ := (secondLookup177 _ _ _).mp ((thirdLookup177 _ _ _).mp ((fourthLookup177 _ _ _).mp hit).1).1
  obtain ⟨h,a,z,v,w,t,g,D,valid,_,one,two,three,four,five,_,all⟩ := fifthWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  exact ⟨h,a,z,v,w,t,g,valid,ZCount.least_valid _ _,one,two,three,four,five,
    le.trans ((maximumRange177 vb ok).1.trans (by decide)),
    fun _ _ _ _ _ _ _ _ => fifthObstruction unit (both _)⟩

theorem fifthCell177 : ¬ Fifth.Cell (problem 177) 94 35 (-20) := by
  intro cell
  rw [Fifth.Cell,if_neg (by decide)] at cell
  let f : Support := ⟨false,false⟩
  let b : Branch := ⟨1,1⟩
  have hit : ((f,b),0) ∈ fifthTable := (fifthIntervals177 _ _ _).mpr
    ⟨22,by decide +kernel,by decide⟩
  obtain ⟨h,a,z,v,w,t,g,va,vz,first,two,three,four,five,le,bad⟩ := fifthObstruction177 hit
  obtain ⟨vb,_,_⟩ := (fifthTable177 _ _ false _).mp hit
  obtain ⟨_,_,_,_,_,_,_,_,fit⟩ := cell b vb f h a va _ le _ vz _ first v two w three t four g five
  exact bad _ _ _ _ _ _ _ _ fit

theorem fifthCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (high : List ZCount.Direction)
    (two : List Second.Direction) (three : List Third.Direction) (four : List Fourth.Direction)
    (ds : List Fifth.Direction) :
    Fifth.checkCell (problem 177) old first prior eight bare high two three four ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => fifthCell177 (Fifth.checkCell_sound ok)

theorem fifthNotCovered177 : ¬ Fifth.Covered (problem 177) :=
  fun h => fifthCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem fifthCovered178 : Fifth.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Fifth.inherit_cell (fourthCovered178 s k lo hi m bot top)

#print axioms fifthCandidate177
#print axioms fifthWitness177
#print axioms fifthMinimum177
#print axioms fifthRecovery177
#print axioms fifthTable177
#print axioms fifthRange177
#print axioms fifthClassification177
#print axioms fifthProjection177
#print axioms fifthObstruction177
#print axioms fifthCell177
#print axioms fifthCheck177
#print axioms fifthNotCovered177
#print axioms fifthCovered178
end Erdos151.Cap21.Paired
