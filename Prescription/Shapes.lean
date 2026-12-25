import Prescription.Heads

/-!
Two templates require an explicit graph shape. Label three classes
by the consecutive triples and reserve position nine as the extra
vertex. For the second shape, subdivide the edge joining 3 and 6
and join the new vertex to the first class.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

variable {K : Host} {W : Set67} {k u : Nat} {bank : Nat → Nat} {l : List Nat}

private def piece (f : Frame W) (a : Nat) : Set67 :=
  fun x => ∃ i, i.val / 3 = a ∧ f.f (i : Pos) = x

private theorem piece_size (f : Frame W) (a : Nat) (small : a < 3) :
    count (piece f a) = 3 := by
  let i : Pos := ⟨3*a,by omega⟩
  let j : Pos := ⟨3*a+1,by omega⟩
  let k : Pos := ⟨3*a+2,by omega⟩
  let A := fun x => x = f.f i
  let B := fun x => x = f.f j
  let C := fun x => x = f.f k
  let D := fun x => A x ∨ B x
  have cover (x) (h : piece f a x) : D x ∨ C x := by
    obtain ⟨r,m,rfl⟩ := h
    have e : r = i ∨ r = j ∨ r = k := by simp only [Fin.ext_iff,i,j,k]; omega
    rcases e with e|e|e
    · exact .inl (.inl (congrArg _ e))
    · exact .inl (.inr (congrArg _ e))
    · exact .inr (congrArg _ e)
  have two : count D = 2 := by
    have ub := count_cover_le (S := A) (T := B) (U := D) (fun _ h => h)
    have ne : f.f j ≠ f.f i := fun h => by
      have := congrArg Fin.val (f.inj j i h)
      simp [i,j] at this
    have lb := count_lt (S := A) (T := D) (fun _ h => .inl h)
      (.inr rfl : D (f.f j)) ne
    simp only [A,B,count_singleton] at ub lb
    omega
  have lt : count D < count (piece f a) := by
    apply count_lt (v := f.f k)
    · rintro _ (rfl|rfl)
      · exact ⟨i,by dsimp [i]; omega,rfl⟩
      · exact ⟨j,by dsimp [j]; omega,rfl⟩
    · exact ⟨k,by dsimp [k]; omega,rfl⟩
    · rintro (h|h)
      · have := congrArg Fin.val (f.inj _ _ h)
        simp [k,i] at this
      · have := congrArg Fin.val (f.inj _ _ h)
        simp [k,j] at this
  have upper := count_cover_le cover
  rw [show count C = 1 from count_singleton _] at upper
  omega

private theorem pieces (f : Frame W) (x : V) (h : W x) :
    piece f 0 x ∨ piece f 1 x ∨ piece f 2 x ∨ x = f.f 9 := by
  obtain ⟨i,rfl⟩ := (f.mem x).mp h
  have : i.val / 3 = 0 ∨ i.val / 3 = 1 ∨ i.val / 3 = 2 ∨ i = 9 := by simp only [Fin.ext_iff]; omega
  rcases this with h|h|h|rfl
  · exact .inl ⟨_,h,rfl⟩
  · exact .inr (.inl ⟨_,h,rfl⟩)
  · exact .inr (.inr (.inl ⟨_,h,rfl⟩))
  · exact .inr (.inr (.inr rfl))

def thirds (i j : Pos) : Bool :=
  decide (i.val < 9 ∧ j.val < 9 ∧ i.val / 3 ≠ j.val / 3)

def subdivided (i j : Pos) : Bool :=
  (thirds i j && !decide ((i.val = 3 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 3))) ||
  decide ((i.val = 9 ∧ (j.val < 3 ∨ j.val = 3 ∨ j.val = 6)) ∨
          (j.val = 9 ∧ (i.val < 3 ∨ i.val = 3 ∨ i.val = 6)))

private theorem joined_of_thirds {f : Frame W} {a b : Nat} (ha : a < 3) (hb : b < 3)
    (ne : a ≠ b) (given : ∀ i j, thirds i j → K.adj (f.f i) (f.f j)) :
    Joined K (piece f a) (piece f b) := by
  rintro _ _ ⟨i,si,rfl⟩ ⟨j,sj,rfl⟩
  exact given _ _ (decide_eq_true (by omega))

private theorem triple_case (f : Frame W)
    (given : ∀ i j, thirds i j → K.adj (f.f i) (f.f j)) : Classified K W := by
  have sub (a x) (h : piece f a x) : W x := by
    obtain ⟨i,_,rfl⟩ := h
    exact (f.mem _).mpr ⟨_,rfl⟩
  exact .inr (.inl ⟨piece f 0,piece f 1,piece f 2,f.f 9,sub _,sub _,sub _,
    (f.mem _).mpr ⟨_,rfl⟩,pieces f,
    joined_of_thirds (by decide) (by decide) (by decide) given,
    joined_of_thirds (by decide) (by decide) (by decide) given,
    joined_of_thirds (by decide) (by decide) (by decide) given,
    piece_size f _ (by decide),piece_size f _ (by decide),piece_size f _ (by decide)⟩)

private theorem jay_case (f : Frame W)
    (given : ∀ i j, K.adj (f.f i) (f.f j) ↔ subdivided i j) : Classified K W := by
  have independent (a) (s : a < 3) : ClassSet K (piece f a) := by
    rintro _ _ ⟨i,si,rfl⟩ ⟨j,sj,rfl⟩ e
    have h := (given i j).mp e
    simp only [subdivided,thirds,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    omega
  have joins (a) (s : a = 1 ∨ a = 2) : Joined K (piece f 0) (piece f a) := by
    rintro _ _ ⟨i,si,rfl⟩ ⟨j,sj,rfl⟩
    rw [given]
    simp only [subdivided,thirds,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  refine .inr (.inr ⟨piece f 0,piece f 1,piece f 2,f.f 3,f.f 6,f.f 9,pieces f,
    independent _ (by decide),independent _ (by decide),independent _ (by decide),
    joins _ (.inl rfl),joins _ (.inr rfl),?_,?_,?_,?_,
    ⟨3,rfl,rfl⟩,⟨6,rfl,rfl⟩,fun h => (by decide : (3 : Pos) ≠ 6) (f.inj _ _ h),
    (given _ _).mpr (by decide),(given _ _).mpr (by decide)⟩)
  · rintro _ ⟨i,hi,rfl⟩
    exact (given _ _).mpr (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (by omega))))
  · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    rw [given]
    simp only [subdivided,thirds,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not]
    intro h
    exact ⟨congrArg _ (Fin.ext (by omega) : i = 3),congrArg _ (Fin.ext (by omega) : j = 6)⟩
  · rintro _ ⟨i,h,rfl⟩
    rw [given]
    simp only [subdivided,thirds,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    intro e
    exact congrArg _ (Fin.ext (by omega) : i = 3)
  · rintro _ ⟨i,h,rfl⟩
    rw [given]
    simp only [subdivided,thirds,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    intro e
    exact congrArg _ (Fin.ext (by omega) : i = 6)

def shape (bank : Nat → Nat) (k u a : Nat) (jay : Bool) : Bool :=
  let l := branches a
  legal bank k u l &&
  (List.finRange 10).all (fun i =>
    (List.finRange 10).all fun j =>
      (!(if jay then subdivided i j else thirds i j) || handles l (pair i j)) &&
      (!jay || !cell u i j || subdivided i j))

theorem shape_sound {a : Nat} {jay : Bool} (earlier : Before bank k)
    (h : shape bank k u a jay) : Covered u := by
  intro K W h4 f fits
  apply Classical.byContradiction
  intro bad
  obtain ⟨ok,tests⟩ := Bool.and_eq_true_iff.mp h
  have rule (i j : Pos) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tests i (List.mem_finRange _)) j (List.mem_finRange _))
  have found (i j : Pos) (e : (if jay then subdivided i j else thirds i j) = true) :
      K.adj (f.f i) (f.f j) := by
    have q := (rule i j).1
    rw [e,Bool.not_true,Bool.false_or] at q
    exact Classical.byContradiction fun miss =>
      handles.present earlier h4 fits bad ok q (block_pair miss)
  cases jay with
  | false => exact bad (triple_case f found)
  | true =>
    apply bad
    apply jay_case f
    intro i j
    refine ⟨fun e => ?_,found i j⟩
    have q := (rule i j).2
    rwa [fits i j e,Bool.not_true,Bool.false_or,Bool.false_or] at q

end Erdos151.Prescription
