import order67_lean.histogram27.Bounds

/-! Necessary conditions of the original Weight27 recursion, including
the degree test that is deliberately omitted by the smaller certificate.
Depth counts calls, including the recursive test without threes. -/
namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

def Row.noThree (p : Row) : Row := ⟨p.a,p.b,p.c,0⟩

/-- Ramsey test for each of the two targets. The subtraction in the source
is written as an addition on the other side. -/
def PrefixOK (s w : Nat) (p : Row) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 6 → ramsey j ≤ p.size →
    (s+j = 5 → 8 + p.cheap (ramsey j-j) ≤ w + p.cheap (ramsey j)) ∧
    (s+j = 6 → 13 + p.cheap (ramsey j-j) ≤ w + p.cheap (ramsey j))

theorem prefix_ok {s w : Nat} {p : Row} (h : Real s w p) : PrefixOK s w p := by
  intro j a b n
  let m := ramsey j
  let q : Row := ⟨m - (m-p.a), (m-p.a) - (m-p.a-p.b), (m-p.a-p.b) - (m-p.a-p.b-p.c),
    m-p.a-p.b-p.c⟩
  have size : q.size = m := by simp only [q,Row.size]; omega
  have cost : q.cost = p.cheap m := by simp only [q,Row.cost,Row.cheap]; omega
  have diff : q.cheap (m-j) = p.cheap (m-j) := by simp only [q,Row.cheap]; omega
  have le : q.under p := by
    change m ≤ p.size at n
    simp only [Row.under,size,q]
    omega
  have g := h.weaken le
  have no : ¬ ((s+j = 5 ∧ w+q.cost < 8+q.cheap (q.size-j)) ∨
       (s+j = 6 ∧ w+q.cost < 13+q.cheap (q.size-j))) :=
    fun bad => rejectPrefix j ⟨a,b,Nat.le_of_eq size.symm,bad⟩ g
  rw [size,cost,diff] at no
  unfold m at no
  omega

abbrev Test := Nat → Nat → Row → Prop

/-- A row uses a residual at the enlarged fixed independent set.
There is no reverse matching test. -/
def OptionOK (next : Test) (s w : Nat) (p : Row) (i : Nat) (r : Row) : Prop :=
  0 < p.get i ∧ r.fits (p.drop i) ∧ Allowed s w r ∧ r.size + i ≤ 13 ∧
    next (s+1) (w+i) ((p.drop i).sub r)

/-- Quantifying over every valid lower and upper bound includes, in
particular, the class extrema used for the 15 masks in verify(). -/
structure Checks (next : Test) (s w : Nat) (p : Row) : Prop where
  cheap : PrefixOK s w p
  fewer : 0 < p.d → next s w p.noThree
  occupied : ∀ i, i ≤ 3 → 0 < p.get i → ∃ r, OptionOK next s w p i r
  inside : ∀ m lo : Row, m.mask →
    (∀ i r, i ≤ 3 → OptionOK next s w p i r →
      lo.get i ≤ r.dot m ∧ (m.get i = 0 → lo.get i = 0)) →
    2 * p.dot lo ≤ p.dot m * p.dot m
  cross : ∀ m lo hi : Row, m.mask →
    (∀ i r, i ≤ 3 → OptionOK next s w p i r →
      (m.get i = 1 → lo.get i ≤ r.dot m.rev) ∧ (m.get i = 0 → r.dot m ≤ hi.get i)) →
    p.dot (lo.mul m) ≤ p.dot (hi.mul m.rev)

def replay : Nat → Test
  | 0 => fun _ _ _ => True
  | d+1 => fun s w p => Floors s w ∧ (s < 6 → Checks (replay d) s w p)

def DegreeOK (F : Host) (P : Set67) (k : V → Nat) : Prop :=
  ∀ x, P x → into F P x + k x ≤ 13

variable {F G : Host} {P : Set67} {k : V → Nat} {s w : Nat}

theorem DegreeOK.subset {U : Set67} (h : DegreeOK F P k) (sub : ∀ x, U x → P x) :
    DegreeOK F U k := by
  intro x hx
  have le : into F U x ≤ into F P x := count_mono (fun _ t => ⟨sub _ t.1,t.2⟩)
  exact Nat.le_trans (Nat.add_le_add_right le _) (h x (sub x hx))

theorem Valid.subset {U : Set67} (v : Valid F P k s w) (sub : ∀ x, U x → P x) :
    Valid F U k s w :=
  ⟨v.tf,fun x h => v.small x (sub x h),fun A inc => v.good A (fun x h => sub x (inc x h))⟩

theorem hist_rest (G : Host) (k : V → Nat) (x : V) (hx : P x) :
    hist k (rest G P x) = ((hist k P).drop (k x)).sub (hist k (nbr G P x)) := by
  have a := partition_bin G k x hx 0
  have b := partition_bin G k x hx 1
  have c := partition_bin G k x hx 2
  have d := partition_bin G k x hx 3
  simp only [Row.drop,Row.sub,hist]
  congr 1 <;> omega

theorem occupied_bin {i : Nat} (h : i ≤ 3) (pos : 0 < (hist k P).get i) :
    ∃ x, P x ∧ k x = i := by
  have eq : (hist k P).get i = count (bin k P i) := by
    have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases a with rfl|rfl|rfl|rfl <;> rfl
  rw [eq] at pos
  exact Ramsey.member pos

theorem replay_ok (d : Nat) (v : Valid F P k s w) (deg : DegreeOK F P k) :
    replay d s w (hist k P) := by
  induction d generalizing P s w with
  | zero => trivial
  | succ d ih =>
    have g : Real s w (hist k P) := ⟨F,P,k,v,rfl⟩
    have opt (x : V) (hx : P x) :
        OptionOK (replay d) s w (hist k P) (k x) (hist k (nbr F P x)) := by
      obtain ⟨a,b,c,_⟩ := visit v x hx
      refine ⟨a,b,c,?_,?_⟩
      · rw [size_eq (fun _ e => v.small _ e.1)]
        exact deg x hx
      · rw [← hist_rest F k x hx]
        exact ih (valid_rest v hx (fun _ _ e => e)) (deg.subset (fun _ e => e.1))
    refine ⟨terminal g,fun _ => ⟨prefix_ok g,?_,?_,?_,?_⟩⟩
    · intro _
      let U := fun x => P x ∧ k x ≠ 3
      have sub : ∀ x, U x → P x := fun _ e => e.1
      have eq : hist k U = (hist k P).noThree := by
        have same (i : Nat) (ne : i ≠ 3) : bin k U i = bin k P i := by
          funext x
          apply propext
          exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun a => ne (e.2.symm.trans a)⟩,e.2⟩⟩
        have z : count (bin k U 3) = 0 := count_empty (fun _ a => a.1.2 a.2)
        simp only [hist,Row.noThree,same 0 (by decide),same 1 (by decide),same 2 (by decide),z]
      rw [← eq]
      exact ih (v.subset sub) (deg.subset sub)
    · intro i hi pos
      obtain ⟨x,hx,rfl⟩ := occupied_bin hi pos
      exact ⟨_,opt x hx⟩
    · intro m lo mask bound
      exact internal (F := F) v.tf v.small mask (fun x hx => bound _ _ (v.small x hx) (opt x hx))
    · intro m lo hi mask bound
      exact crossing (F := F) v.small mask (fun x hx => bound _ _ (v.small x hx) (opt x hx))


/-- With the true weights, degree into any exterior population is
bounded by 13 minus the weight. The ambient row obeys this as well. -/
theorem degree_ok {S : Set67} (h : Local27 G S) (sub : Sub F G)
    (inc : ∀ x, P x → ¬ S x) : DegreeOK F P (into G S) := by
  intro x _
  apply Nat.le_trans _ (degree_le h.four h.cap x)
  exact count_disjoint_le (fun _ a => sub a.2) (fun _ a => a.2)
    (fun _ a b => inc _ a.1 b.1)

/-- Even the original, stronger row tests apply to an ambient row. The
restricted call uses the comparison graph and never an ambient cut. -/
theorem option_super (d : Nat) (v : Valid F P k s w) (sub : Sub F G)
    (deg : DegreeOK G P k) (x : V) (hx : P x) (a : Allowed s w (hist k (nbr G P x))) :
    OptionOK (replay d) s w (hist k P) (k x) (hist k (nbr G P x)) := by
  obtain ⟨pos,fit,ok,_⟩ := visit_super v x hx sub a
  refine ⟨pos,fit,ok,?_,?_⟩
  · rw [size_eq (fun _ e => v.small _ e.1)]
    exact deg x hx
  · rw [← hist_rest G k x hx]
    apply replay_ok d (valid_rest v hx sub)
    intro y hy
    have le : into F (rest G P x) y ≤ into G P y :=
      count_mono fun _ e => ⟨e.1.1,sub e.2⟩
    exact Nat.le_trans (Nat.add_le_add_right le _) (deg y hy.1)

/-- A call on the same fixed set drops all threes. A call with a new
root increases s by one and deletes at least the root. Thus size+1
levels suffice to encounter every terminal or empty call. -/
theorem call_smaller {d i : Nat} {p r : Row} (hi : i ≤ 3)
    (a : OptionOK (replay d) s w p i r) : ((p.drop i).sub r).size < p.size := by
  have h := a.1
  have t : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases t with rfl|rfl|rfl|rfl <;>
    simp [Row.size,Row.drop,Row.sub,Row.get] at h ⊢ <;> omega

theorem fewer_smaller (p : Row) (h : 0 < p.d) : p.noThree.size < p.size := by
  simp only [Row.size,Row.noThree]
  omega

end Erdos151.Order67.Weighted27
