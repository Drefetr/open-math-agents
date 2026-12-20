import order67_lean.lowerdensity.Lookup
import order67_lean.lowerdensity.Prices

/-! Branch only on a required heavy position in each clause. For positions
still unmarked the checker uses the maximum fee over all larger values of j.
The test includes assignments with any number of heavy neighbours. -/
namespace Erdos151.Order67.LowerDensity.Ten
open Reduction Exterior41 PathRank
set_option Elab.async false

structure Case where
  rows : List Nat
  clauses : List (List Nat)

def Hits (m : Nat) (clauses : List (List Nat)) : Prop :=
  ∀ s ∈ clauses, ∃ i ∈ s, m.testBit i = true

def Contains (a b : Nat) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

def envelope (p j : Nat) : Nat :=
  if p = 2 then (if j ≤ 1 then 77 else 44)
  else if p = 3 then
    (if j = 0 then 210 else if j = 1 then 170 else if j = 2 then 142 else 108)
  else if p = 4 then
    (if j = 0 then 276 else if j = 1 then 254 else if j = 2 then 232 else if j = 3 then 194 else 144)
  else 0

theorem upper {p j k : Nat} (h : j ≤ k) : tenPrice p k ≤ (envelope p j : Int) := by
  unfold tenPrice envelope
  split <;> repeat' first | omega | split

private def posValue (n m x i : Nat) :=
  let p := size n x
  52 * p + if m.testBit i then 0 else envelope p (size n (x &&& m))

private def sumAt (n m : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => posValue n m x i + sumAt n m xs (i+1)

def limit (rows : List Nat) (m : Nat) : Nat := sumAt rows.length m rows 0

private theorem sumAt_eq (n m : Nat) (rows : List Nat) (i : Nat) :
    sumAt n m rows i =
      ((List.finRange rows.length).map fun j => posValue n m (rows.get j) (i+j.val)).sum := by
  induction rows generalizing i with
  | nil => simp [sumAt]
  | cons x xs ih =>
    rw [sumAt,ih,show List.finRange (x :: xs).length =
      0 :: (List.finRange xs.length).map Fin.succ from List.finRange_succ,List.map_cons,
      List.sum_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_zero,Nat.add_zero,List.get_cons_zero,Fin.val_succ,
      Nat.add_assoc, Nat.add_comm 1]
    rfl

def branch (rows : List Nat) (m : Nat) : List (List Nat) → Bool
  | [] => decide (limit rows m < 3776)
  | s :: ss => decide (limit rows m < 3776) ||
      (if s.any m.testBit then branch rows m ss
       else s.all fun i => branch rows (m ||| 2^i) ss)

def Case.forced (c : Case) (s : List Nat) :=
  (List.finRange c.rows.length).any fun i =>
    decide (i.val ∈ s ∧ 4 < bits c.rows.length (c.rows.get i))

def Case.check (c : Case) :=
  branch c.rows 0 c.clauses &&
    c.clauses.all (fun s => decide (2 ≤ s.length) || c.forced s)

theorem branch_sound (rows : List Nat) {s : List (List Nat)} {m b : Nat}
    (ok : branch rows m s = true) (hs : Hits b s) (sub : Contains m b) :
    ∃ u, Contains u b ∧ limit rows u < 3776 := by
  induction s generalizing m with
  | nil =>
    rw [branch,decide_eq_true_eq] at ok
    exact ⟨m,sub,ok⟩
  | cons a s ih =>
    rw [branch,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with h|h
    · exact ⟨m,sub,h⟩
    have rest : Hits b s := fun q hq => hs _ (List.mem_cons_of_mem _ hq)
    split at h
    · exact ih h rest sub
    obtain ⟨i,ai,bi⟩ := hs _ List.mem_cons_self
    apply ih (List.all_eq_true.mp h i ai) rest
    intro j hj
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with e|rfl
    · exact sub j e
    exact bi

private theorem perm_sum {s t : List Int} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y _ => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem sum_le {n : Nat} {f : Fin n → Int} {g : Fin n → Nat}
    (h : ∀ i, f i ≤ (g i : Int)) (l : List (Fin n)) :
    (l.map f).sum ≤ ((l.map g).sum : Int) := by
  induction l with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    exact Int.add_le_add (h i) ih

variable {Q : Host} {v : V} {c : Case} {m : Nat}

def Case.group (c : Case) : Group := ⟨c.rows,[],[]⟩

/-- The same numbering transports the common-neighbour counts, the
heavy mask and the original signed price in the graph. -/
theorem transfer (a : Chart Q v c.group m) (lo : MinEight Q) (d : degree Q v ≠ 8)
    {u : Nat} (sub : Contains u m) : score Q v ≤ (limit c.group.rows u : Int) := by
  let X : Set67 := fun _ => False
  let f := fun t => 52 * (into Q (Q.adj v) t : Int) - tenSigned Q X v t
  have rep : score Q v = ((List.finRange c.group.rows.length).map (f ∘ a.f)).sum := by
    have h := perm_sum (a.allPerm.map f)
    rw [List.map_map] at h
    rw [h,score,link_into]
    unfold tenAdjustment neighbours Exterior41.total
    induction List.finRange 67 with
    | nil => simp
    | cons y ys ih =>
      by_cases e : Q.adj v y <;> simp [f,X,e,keep] at ih ⊢ <;> omega
  rw [rep,limit,sumAt_eq]
  apply sum_le
  intro i
  let p := bits c.group.rows.length (c.group.rows.get i)
  let j := bits c.group.rows.length (c.group.rows.get i &&& u)
  let b := bits c.group.rows.length (c.group.rows.get i &&& m)
  have jb : j ≤ b := by
    apply List.countP_mono_left
    intro t _ h
    simp only [Nat.testBit_and,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,sub _ h.2⟩
  have pv : p = into Q (Q.adj v) (a.f i) := by
    simpa only [p,joint,and_true,into] using a.codegree i
  have cost : tenFee Q X v (a.f i) = tenPrice p b := by
    have eq : b = joint Q v (a.f i) (fun z => degree Q z ≠ 8) := a.commonHeavy lo i
    rw [eq,pv]
    simp [tenFee,joint,X,outsideLight]
  have large : ¬ outsideLight Q X v := by simp [outsideLight,d]
  have yes : u.testBit i.val = true → ¬ outsideLight Q X (a.f i) :=
    fun e => (a.mark (fun y hy => lo y hy.1) i).mp (sub i.val e)
  have line : tenFee Q X v (a.f i) ≤ (envelope p j : Int) := by rw [cost]; exact upper jb
  simp only [posValue,size_eq,Nat.zero_add]
  change 52 * (into Q (Q.adj v) (a.f i) : Int) - tenSigned Q X v (a.f i) ≤
    ((52 * p + if u.testBit i.val then 0 else envelope p j : Nat) : Int)
  by_cases e : u.testBit i.val = true
  · simp [tenSigned,keep,large,yes e,e,pv]
  by_cases t : outsideLight Q X (a.f i) <;>
    simp [tenSigned,keep,large,e,t] <;>
    omega

theorem score_lt (a : Chart Q v c.group m) (lo : MinEight Q) (d : degree Q v = 10)
    (ok : c.check = true) (hm : Hits m c.clauses) : score Q v < 3776 := by
  rw [Case.check,Bool.and_eq_true] at ok
  have good := ok.1
  obtain ⟨u,sub,small⟩ := branch_sound c.rows good hm (by simp [Contains])
  have : score Q v ≤ (limit c.rows u : Int) := transfer a lo (by omega) sub
  omega

end Erdos151.Order67.LowerDensity.Ten
