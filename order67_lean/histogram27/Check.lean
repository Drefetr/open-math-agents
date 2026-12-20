import order67_lean.histogram27.Bridge

/-! For each occupied class the verifier can use a different short list
of excluded residuals. The proof field of each entry is mandatory. -/
namespace Erdos151.Order67.Weighted27

variable {s w i : Nat} {p r : Row}

structure Ban (s w : Nat) where
  pop : Row
  proof : ¬ Real s w pop

def ban (no : ¬ Real s w p) : Ban s w := ⟨p,no⟩

def dominated (q p : Row) : Bool :=
  q.a ≤ p.a && q.a+q.b ≤ p.a+p.b &&
    q.a+q.b+q.c ≤ p.a+p.b+p.c && q.size ≤ p.size

def blocked (l : List (Ban s w)) (p : Row) : Bool :=
  l.any fun x => dominated x.pop p

theorem blocked_ok {l : List (Ban s w)} (h : blocked l p = true) : ¬ Real s w p := by
  obtain ⟨x,_,d⟩ := List.any_eq_true.mp h
  simp only [dominated,Bool.and_eq_true,decide_eq_true_eq] at d
  exact fun g => x.proof (g.weaken ⟨d.1.1.1,d.1.1.2,d.1.2,d.2⟩)

def uptoN (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && uptoN f n

theorem uptoN_ok {n : Nat} {f : Nat → Bool} (h : uptoN f n = true)
    (le : i ≤ n) : f i = true := by
  induction n with
  | zero => simpa [uptoN,show i = 0 by omega] using h
  | succ n ih =>
    rw [uptoN,Bool.and_eq_true] at h
    by_cases e : i = n+1
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

/-- Four nested inclusive ranges clipped by the unused size budget. -/
def box (q : Row) (n : Nat) (f : Row → Bool) : Bool :=
  uptoN (fun a =>
    uptoN (fun b =>
      uptoN (fun c =>
        uptoN (fun d => f ⟨a,b,c,d⟩) (min q.d (n-a-b-c)))
        (min q.c (n-a-b)))
      (min q.b (n-a)))
    (min q.a n)

theorem box_ok {n : Nat} {f : Row → Bool} (h : box p n f = true)
    (fit : r.fits p) (le : r.size ≤ n) : f r = true := by
  unfold box at h
  unfold Row.fits at fit
  unfold Row.size at le
  have a := uptoN_ok (i := r.a) h (by omega)
  have b := uptoN_ok (i := r.b) a (by omega)
  have c := uptoN_ok (i := r.c) b (by omega)
  exact uptoN_ok (i := r.d) c (by omega)

def passes (s w : Nat) (r : Row) : Bool :=
  (5 < s || s+r.size < 5 || 8 ≤ w+r.cheap (5-s)) &&
  (6 < s || s+r.size < 6 || 13 ≤ w+r.cheap (6-s))

theorem passes_ok (h : Allowed s w r) : passes s w r = true := by
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  unfold Allowed at h
  omega

def checkRow (s w : Nat) (p : Row) (i : Nat) (f : Row → Bool)
    (l : List (Ban (s+1) (w+i))) : Bool :=
  let q := p.drop i
  p.get i == 0 || box q (13-s) fun r => f r || !passes s w r || blocked l (q.sub r)

theorem checkRow_ok {f : Row → Bool} (l : List (Ban (s+1) (w+i)))
    (h : checkRow s w p i f l = true) (v : Visit s w p i r) : f r = true := by
  obtain ⟨pos,fit,a,next⟩ := v
  simp only [checkRow,Bool.or_eq_true,beq_iff_eq,Nat.ne_of_gt pos,false_or] at h
  have b := a.1
  have := box_ok h fit (by omega)
  simp only [passes_ok a,Bool.not_true,Bool.or_false,Bool.or_eq_true] at this
  exact this.resolve_right (fun e => blocked_ok e next)

/-- Four independent tests, each equipped with its own proved exclusions. -/
structure Lists (s w : Nat) where
  a : List (Ban (s+1) (w+0))
  b : List (Ban (s+1) (w+1))
  c : List (Ban (s+1) (w+2))
  d : List (Ban (s+1) (w+3))

def checkClasses (s w : Nat) (p : Row) (f : Nat → Row → Bool) (l : Lists s w) : Bool :=
  checkRow s w p 0 (f 0) l.a && checkRow s w p 1 (f 1) l.b &&
  checkRow s w p 2 (f 2) l.c && checkRow s w p 3 (f 3) l.d

theorem classes_ok {f : Nat → Row → Bool} {l : Lists s w}
    (h : checkClasses s w p f l = true) (hi : i ≤ 3) (v : Visit s w p i r) :
    f i r = true := by
  simp only [checkClasses,Bool.and_eq_true] at h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact checkRow_ok _ h.1.1.1 v
  · exact checkRow_ok _ h.1.1.2 v
  · exact checkRow_ok _ h.1.2 v
  · exact checkRow_ok _ h.2 v

def insideTest (m lo : Row) (i : Nat) (r : Row) : Bool :=
  lo.get i == 0 || (m.get i == 1 && lo.get i ≤ r.dot m)

def crossTest (m b : Row) (i : Nat) (r : Row) : Bool :=
  if m.get i == 1 then decide (b.get i ≤ r.dot m.rev) else decide (r.dot m ≤ b.get i)

def insideCheck (s w : Nat) (p m lo : Row) (l : Lists s w) : Bool :=
  (m.a ≤ 1 && m.b ≤ 1 && m.c ≤ 1 && m.d ≤ 1) &&
  p.dot m * p.dot m < 2 * p.dot lo && checkClasses s w p (insideTest m lo) l

def crossCheck (s w : Nat) (p m b : Row) (l : Lists s w) : Bool :=
  (m.a ≤ 1 && m.b ≤ 1 && m.c ≤ 1 && m.d ≤ 1) &&
  p.dot (b.mul m.rev) < p.dot (b.mul m) && checkClasses s w p (crossTest m b) l

theorem rejectInside (m lo : Row) (l : Lists s w)
    (h : insideCheck s w p m lo l = true) : ¬ Real s w p := by
  rintro ⟨F,P,k,v,rfl⟩
  simp only [insideCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,lt⟩,check⟩ := h
  apply Nat.not_le_of_lt lt
  apply internal (F := F) v.tf v.small ⟨a,b,c,d⟩
  intro x hx
  have := classes_ok check (v.small x hx) (visit v x hx)
  simp only [insideTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at this
  omega

theorem rejectCross (m b : Row) (l : Lists s w)
    (h : crossCheck s w p m b l = true) : ¬ Real s w p := by
  rintro ⟨F,P,k,v,rfl⟩
  simp only [crossCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,e⟩,c⟩,d⟩,lt⟩,check⟩ := h
  apply Nat.not_le_of_lt lt
  apply crossing (F := F) v.small ⟨a,e,c,d⟩
  intro x hx
  have := classes_ok check (v.small x hx) (visit v x hx)
  constructor <;> intro bit <;> simpa [crossTest,bit] using this

end Erdos151.Order67.Weighted27
