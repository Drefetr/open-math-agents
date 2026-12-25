import Prescription.Frame

/-!
A proposed head map is checked on an upper graph. If the actual
graph omits a head edge then that head reverts to its own vertex.
Every present edge keeps its colour. The only new risk is a missing
cross edge between two headed vertices. Each such case has a
previously verified upper graph for the reduced edge set.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

/-- A list of branches. Each entry contains a 100-bit set of edges
to be dropped followed by a relabelling and a destination. -/
def branches (a : Nat) : List Nat :=
  (List.range (a &&& 31)).map (fun i => a >>> (5+196*i))

def dropSet (a : Nat) : Nat := a &&& (2^100-1)

def legal (bank : Nat → Nat) (k u : Nat) (l : List Nat) : Bool :=
  l.all fun r => arrow bank k u (dropSet r) (r >>> 100)

def handles (l : List Nat) (m : Nat) : Bool :=
  l.any fun r => part (dropSet r) m

variable {K : Host} {W : Set67} {f : Frame W} {k u b p : Nat}
  {bank : Nat → Nat} {l : List Nat}

theorem handles.present (earlier : Before bank k) (h4 : K4Free K) (fits : Fits K f u)
    (bad : ¬ Classified K W) (cert : legal bank k u l) (use : handles l b) :
    ¬ blocked K f b := by
  intro miss
  obtain ⟨r,mem,sub⟩ := List.any_eq_true.mp use
  exact bad (follow earlier h4 fits (List.all_eq_true.mp cert r mem)
    (fun i j adj e => miss _ _ adj (part_cell sub e)))

def blue (p : Nat) (i j : Pos) : Bool := decide (atPos p i ≠ j ∧ atPos p j ≠ i)

def localRule (u p : Nat) (l : List Nat) (i j : Pos) : Bool :=
  !cell u i j ||
    (((List.finRange 10).all fun r =>
      !(cell u j r && cell u r i) ||
      !(blue p i j == blue p j r && blue p j r == blue p r i)) &&
    (!(blue p i j && decide (atPos p i ≠ i) && decide (atPos p j ≠ j)) ||
      decide (atPos p i = atPos p j) || handles l (pair i (atPos p j) ||| pair j (atPos p i))))

def headCheck (bank : Nat → Nat) (k u a : Nat) : Bool :=
  let l := branches (a >>> 40)
  legal bank k u l &&
    (List.finRange 10).all fun i => (List.finRange 10).all (localRule u (a &&& (2^40-1)) l i)

structure Correct (K : Host) (f : Frame W) (p : Nat) : Prop where
  good : ∀ i j r, K.adj (f.f i) (f.f j) → K.adj (f.f j) (f.f r) → K.adj (f.f r) (f.f i) →
    ¬ (blue p i j = blue p j r ∧ blue p j r = blue p r i)
  cross : ∀ i j, K.adj (f.f i) (f.f j) → blue p i j → atPos p i ≠ i → atPos p j ≠ j →
    atPos p i = atPos p j ∨ K.adj (f.f i) (f.f (atPos p j)) ∨ K.adj (f.f j) (f.f (atPos p i))

theorem correct_of_tests (earlier : Before bank k) (h4 : K4Free K) (fits : Fits K f u)
    (bad : ¬ Classified K W) (cert : headCheck bank k u p) : Correct K f (p &&& (2^40-1)) := by
  obtain ⟨ok,rules⟩ := Bool.and_eq_true_iff.mp cert
  have rule (i j : Pos) (adj : K.adj (f.f i) (f.f j)) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp rules i (List.mem_finRange _)) j
      (List.mem_finRange _)
    simp only [localRule,fits i j adj,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    exact h
  constructor
  · intro i j r ij jr ri mono
    have h := List.all_eq_true.mp (rule i j ij).1 r (List.mem_finRange _)
    rw [fits _ _ jr,fits _ _ ri,mono.1,mono.2] at h
    simp at h
  · intro i j ij col ni nj
    have h := (rule i j ij).2
    rw [col,decide_eq_true ni,decide_eq_true nj] at h
    rcases Bool.or_eq_true_iff.mp h with left|h
    · exact .inl (of_decide_eq_true (by simpa using left))
    right
    by_cases e : K.adj (f.f i) (f.f (atPos (p &&& (2^40-1)) j))
    · exact .inl e
    exact .inr (Classical.byContradiction fun a =>
      handles.present earlier h4 fits bad ok h ((block_pair e).union (block_pair a)))

/-- Restriction to the actual graph. -/
noncomputable def choose (K : Host) (f : Frame W) (p : Nat) (i : Pos) : Pos :=
  if K.adj (f.f i) (f.f (atPos p i)) then atPos p i else i

theorem chosen (i : Pos) (h : choose K f p i ≠ i) :
    choose K f p i = atPos p i ∧ K.adj (f.f i) (f.f (atPos p i)) := by
  unfold choose at *
  split <;> simp_all

theorem choose_eq {i j : Pos} (e : K.adj (f.f i) (f.f j)) :
    choose K f p i = j ↔ atPos p i = j := by
  constructor
  · intro h
    exact (chosen _ (fun eq => K.loopless _ (h.symm.trans eq ▸ K.symm e))).1.symm.trans h
  · intro h
    simp [choose,h,e]

theorem Correct.heads (ok : Correct K f p) : HasHeads K W := by
  let t := fun i => choose K f p i
  let a := fun x => if h : W x then f.f (t ((f.mem x).mp h).choose) else x
  have wi (i) := (f.mem (f.f i)).mpr ⟨i,rfl⟩
  have back (i) : a (f.f i) = f.f (t i) := by
    simp only [a,dif_pos (wi i)]
    rw [f.inj _ i ((f.mem (f.f i)).mp (wi i)).choose_spec]
  have inj (i j) : f.f i = f.f j ↔ i = j := ⟨f.inj _ _,congrArg _⟩
  have same (i j) (e : K.adj (f.f i) (f.f j)) : headPaint a (f.f i) (f.f j) = blue p i j := by
    simp only [headPaint,blue,back,ne_eq,inj,t,choose_eq e,choose_eq (K.symm e)]
  have real (i) (ne : a (f.f i) ≠ f.f i) :
      atPos p i ≠ i ∧ a (f.f i) = f.f (atPos p i) ∧ K.adj (f.f i) (f.f (atPos p i)) := by
    have d : t i ≠ i := fun h => ne ((back _).trans (congrArg _ h))
    obtain ⟨eq,e⟩ := chosen i d
    exact ⟨eq ▸ d,(back i).trans (congrArg _ eq),e⟩
  refine ⟨a,?_,⟨?_,?_⟩,?_⟩
  · intro x wx
    obtain ⟨i,rfl⟩ := (f.mem x).mp wx
    intro d
    rw [(real _ d).2.1]
    exact ⟨wi _,(real _ d).2.2⟩
  · intro i j
    simp [headPaint,Bool.and_comm]
  · rintro x y z ⟨e,hx,hy⟩ ⟨r,_,hz⟩ ⟨s,_,_⟩
    obtain ⟨i,rfl⟩ := (f.mem x).mp hx
    obtain ⟨j,rfl⟩ := (f.mem y).mp hy
    obtain ⟨k,rfl⟩ := (f.mem z).mp hz
    rw [same _ _ e,same _ _ r,same _ _ s]
    exact ok.good i j k e r s
  · intro x y hx hy e
    obtain ⟨i,rfl⟩ := (f.mem x).mp hx
    obtain ⟨j,rfl⟩ := (f.mem y).mp hy
    rw [same _ _ e]
    intro c di dj
    obtain ⟨ni,eqi,ei⟩ := real i di
    obtain ⟨nj,eqj,ej⟩ := real j dj
    rw [eqi,eqj]
    intro none
    have hit : K.adj (f.f i) (f.f (atPos p j)) ∨ K.adj (f.f j) (f.f (atPos p i)) := by
      rcases ok.cross i j e c ni nj with eq|h
      · exact .inl (eq ▸ ei)
      exact h
    rcases hit with a|a
    · exact none _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inr rfl)))
        ⟨e,ej,K.symm a⟩
    · exact none _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
        ⟨e,a,K.symm ei⟩

theorem head_sound {a : Nat} (earlier : Before bank k) (h : headCheck bank k u a) : Covered u := by
  intro K W h4 f fits
  apply Classical.byContradiction
  intro bad
  exact bad (.inl (correct_of_tests earlier h4 fits bad h).heads)

end Erdos151.Prescription
