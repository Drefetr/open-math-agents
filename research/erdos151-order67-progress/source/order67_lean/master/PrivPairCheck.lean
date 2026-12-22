import order67_lean.master.PrivPairRup

/-! A labelled presentation of the four-mask test at eleven points.
Edges between two groups denote mask compatibility. Only triangles with
a base point are forbidden in this enlarged relation. The last variables
are the two degree indicators and the double-hit words. -/
namespace Erdos151.Order67.Master.Priv.Pair

def start (j : Nat) := (j * (j-1)) / 2
def pair (a b : Nat) := start (max a b) + min a b
def flag (r x : Nat) := 351 + 11*r + x
def low (x : Nat) := 395+x
def high (x : Nat) := 406+x
def symbol (v x : Nat) := if v < 27 then pair v x else flag (v-27) x
def slot (r j : Nat) := 11 + 4*r + j
def grp (a : Nat) := (a-11)/4
def same (a b : Nat) := 11 ≤ a ∧ 11 ≤ b ∧ grp a = grp b
def fit (a b : Nat) := a < b ∧ (b < 11 ∨ (same a b ∧ b < 27) ∨ (27 ≤ a ∧ b < 31))
def large (I S : List Nat) := I.Nodup ∧ I.length ≤ 2 ∧ I.all (fun i => decide (i < 4)) = true ∧
  S.Nodup ∧ S.all (fun v => decide (v < 27 ∧ (11 ≤ v → grp v ∈ I))) = true ∧
  4 + I.length < S.length
def allowed (a b : Nat) := a+3=b ∨ a+1=b ∨ b+1=a ∨ b+3=a

instance (a b : Nat) : Decidable (same a b) := by unfold same; infer_instance
instance (a b : Nat) : Decidable (fit a b) := by unfold fit; infer_instance
instance (I S : List Nat) : Decidable (large I S) := by unfold large; infer_instance
instance (a b : Nat) : Decidable (allowed a b) := by unfold allowed; infer_instance

def hits (r x : Nat) := (List.range 4).map fun j => pair x (slot r j)
def used (x : Nat) := (List.range 4).map fun i => flag i x
def row (x : Nat) := ((List.range 11).filter fun y => y != x).map (pair x)
def deg (p : Nat → Bool) (x : Nat) := (row x).countP p

structure Model (p : Nat → Bool) : Prop where
  neg : ∀ i, p (opp i) = !p i
  degrees : ∀ x, x < 11 → 2 ≤ deg p x ∧ deg p x ≤ 4
  left : ∀ x, x < 11 → (p (low x) = true ↔ deg p x = 2)
  right : ∀ x, x < 11 → (p (high x) = true ↔ deg p x = 4)
  band : ∃ a b, allowed a b ∧ (∀ x, x < 11 → (p (low x) = true ↔ x < a)) ∧
    (∀ x, x < 11 → (p (high x) = true ↔ 11 < x+1+b)) ∧ a ≤ 11 ∧ b ≤ 11
  sorted : ∀ x y, x < y → y < 11 → deg p x ≤ deg p y
  room : ∀ x, x < 11 → (used x).countP p + deg p x ≤ 4
  double : ∀ x r, x < 11 → r < 4 →
    (p (flag r x) = true ↔ 2 ≤ (hits r x).countP p)
  tri : ∀ a b z, a < 11 → a < b → b < z → z < 27 → p (pair a b) = true →
    p (pair a z) = true → p (pair b z) = true → False
  apart : ∀ a b, a < b → b < 27 → same a b → p (pair a b) = false
  lex : ∀ a b, fit a b → (b < 11 → deg p a = deg p b) → ∀ t, t ≠ a → t ≠ b → t < 11 →
    p (symbol a t) = true → p (symbol b t) = false →
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ p (symbol a j) = false ∧ p (symbol b j) = true
  alpha : ∀ I S, large I S → (∀ a ∈ S, ∀ b ∈ S, a < b → p (pair a b) = false) → False

inductive Reason
  | degree (x k : Nat)
  | orderD (x y : Nat) (hi : Bool)
  | exclusive (x : Nat)
  | census (a b : Nat)
  | room (x k : Nat)
  | double (x r : Nat) (sg : Bool)
  | tri (a b z : Nat)
  | order (a b t : Nat)
  | alpha (I S : List Nat)

def yes (m i : Nat) := m.testBit (opp i)
def no (m i : Nat) := m.testBit i
def lower (m : Nat) (L : List Nat) := L.countP (yes m)
def upper (m : Nat) (L : List Nat) := L.countP fun i => !(no m i)
def marked (m a b : Nat) := decide (11 ≤ b) || yes m (low b) || yes m (high a) ||
  (no m (low a) && no m (high b))

def legal (m : Nat) : Reason → Bool
  | .degree x k => decide (x < 11) &&
      (match k with
      | 0 => decide (upper m (row x) < 2)
      | 1 => decide (4 < lower m (row x))
      | 2 => yes m (low x) && decide (2 < lower m (row x))
      | 3 => no m (low x) && decide (upper m (row x) < 3)
      | 4 => no m (high x) && decide (3 < lower m (row x))
      | _ => yes m (high x) && decide (upper m (row x) < 4))
  | .orderD x y hi => decide (x < y ∧ y < 11) &&
      (if hi then yes m (high x) && no m (high y) else no m (low x) && yes m (low y))
  | .exclusive x => decide (x < 11) && yes m (low x) && yes m (high x)
  | .census a b => decide (a ≤ 11 ∧ b ≤ 11 ∧ ¬allowed a b) &&
      (decide (a = 0) || yes m (low (a-1))) && (decide (a = 11) || no m (low a)) &&
      (decide (b = 0) || yes m (high (11-b))) && (decide (b = 11) || no m (high (10-b)))
  | .room x k => decide (x < 11) &&
      (match k with
      | 0 => decide (2 < lower m (used x))
      | 1 => no m (low x) && decide (1 < lower m (used x))
      | _ => yes m (high x) && decide (0 < lower m (used x)))
  | .double x r false => decide (x < 11 ∧ r < 4 ∧ 1 < lower m (hits r x)) && no m (flag r x)
  | .double x r true => decide (x < 11 ∧ r < 4 ∧ upper m (hits r x) < 2) && yes m (flag r x)
  | .tri a b z => decide (a < 11 ∧ a < b ∧ b < z ∧ z < 27) &&
      yes m (pair a b) && yes m (pair a z) && yes m (pair b z)
  | .order a b t => decide (fit a b ∧ t ≠ a ∧ t ≠ b ∧ t < 11) && marked m a b &&
      yes m (symbol a t) && no m (symbol b t) &&
      (List.range t).all fun j => decide (j = a ∨ j = b) || yes m (symbol a j) || no m (symbol b j)
  | .alpha I S => decide (large I S) &&
      (S.all fun a => S.all fun b => !(decide (a < b)) || decide (same a b) || no m (pair a b))

variable {p : Nat → Bool}

theorem Model.sound (d : Model p) {m : Nat} {s : Reason} (ok : legal m s = true) :
    Holds (fun i => p i = true) m := by
  apply Classical.byContradiction
  intro reject
  have off (i : Nat) (hit : no m i = true) : p i = false :=
    Bool.eq_false_iff.mpr fun e => reject ⟨i,hit,e⟩
  have on' (i : Nat) (hit : yes m i = true) : p i = true := by
    have := off (opp i) hit
    simpa [d.neg] using this
  have lo (L : List Nat) : lower m L ≤ L.countP p :=
    List.countP_mono_left fun i _ hi => on' i hi
  have up (L : List Nat) : L.countP p ≤ upper m L := by
    apply List.countP_mono_left
    intro v _ hi
    cases e : no m v
    · rfl
    · simp [off _ e] at hi
  have notLow (x) (hx : x < 11) (v : no m (low x) = true) : deg p x ≠ 2 :=
    fun e => Bool.false_ne_true ((off _ v).symm.trans ((d.left _ hx).mpr e))
  have notHigh (x) (hx : x < 11) (v : no m (high x) = true) : deg p x ≠ 4 :=
    fun e => Bool.false_ne_true ((off _ v).symm.trans ((d.right _ hx).mpr e))
  cases s with
  | degree x k =>
    have hx : x < 11 := by
      rcases k with _|(_|(_|(_|(_|k)))) <;> simp [legal] at ok <;> exact ok.1
    have lowD : lower m (row x) ≤ deg p x := lo _
    have highD : deg p x ≤ upper m (row x) := up _
    have := d.degrees x hx
    rcases k with _|(_|(_|(_|(_|k)))) <;> simp [legal,hx] at ok
    · omega
    · omega
    · have := (d.left x hx).mp (on' _ ok.1); omega
    · have := notLow x hx ok.1; omega
    · have := notHigh x hx ok.1; omega
    · have := (d.right x hx).mp (on' _ ok.1); omega
  | orderD x y hi =>
    rw [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨xy,hy⟩,ok⟩ := ok
    have hx := Nat.lt_trans xy hy
    have := d.degrees x hx
    have := d.degrees y hy
    have := d.sorted x y xy hy
    split at ok <;> rw [Bool.and_eq_true] at ok
    · have := (d.right _ hx).mp (on' _ ok.1)
      have := notHigh y hy ok.2
      omega
    · have := (d.left _ hy).mp (on' _ ok.2)
      have := notLow x hx ok.1
      omega
  | exclusive x =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    have := (d.left x ok.1.1).mp (on' _ ok.1.2)
    have := (d.right x ok.1.1).mp (on' _ ok.2)
    omega
  | census a b =>
    simp only [legal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨ha,hb,bad⟩,la⟩,ua⟩,lb⟩,ub⟩ := ok
    obtain ⟨i,j,valid,left,right,il,jl⟩ := d.band
    have ea : a ≤ i := by
      rcases la with z|v
      · omega
      have := (left (a-1) (by omega)).mp (on' _ v)
      omega
    have eb : b ≤ j := by
      rcases lb with z|v
      · omega
      by_cases h : b = 0
      · omega
      have := (right (11-b) (by omega)).mp (on' _ v)
      omega
    have ia : i ≤ a := by
      rcases ua with z|v
      · omega
      by_cases l : a < i
      · have := (left a (by omega)).mpr l
        rw [off _ v] at this
        contradiction
      omega
    have jb : j ≤ b := by
      rcases ub with z|v
      · omega
      by_cases l : b < j
      · have := (right (10-b) (by omega)).mpr (by omega)
        rw [off _ v] at this
        contradiction
      omega
    exact bad (by rwa [Nat.le_antisymm ea ia,Nat.le_antisymm eb jb])
  | room x k =>
    have hx : x < 11 := by
      rcases k with _|(_|k) <;> simp [legal] at ok <;> exact ok.1
    have := d.room x hx
    have := d.degrees x hx
    have := lo (used x)
    rcases k with _|(_|k) <;> simp [legal,hx] at ok
    · omega
    · have := notLow x hx ok.1; omega
    · have := (d.right x hx).mp (on' _ ok.1); omega
  | double x r sg =>
    cases sg
    · simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := (d.double x r ok.1.1 ok.1.2.1).mpr (Nat.le_trans ok.1.2.2 (lo _))
      rw [off _ ok.2] at h
      contradiction
    · simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := (d.double x r ok.1.1 ok.1.2.1).mp (on' _ ok.2)
      have := up (hits r x)
      omega
  | tri a b z =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨w,a,b,z⟩,i⟩,j⟩,l⟩ := ok
    exact d.tri _ _ _ w a b z (on' _ i) (on' _ j) (on' _ l)
  | order a b t =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨ab,na,nb,lt⟩,guarded⟩,h⟩,l⟩,more⟩ := ok
    have equal (hb : b < 11) : deg p a = deg p b := by
      have ha := Nat.lt_trans ab.1 hb
      have := d.degrees a ha
      have := d.degrees b hb
      have := d.sorted a b ab.1 hb
      simp only [marked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at guarded
      rcases guarded with ((v|v)|v)|⟨v,w⟩
      · omega
      · have := (d.left b hb).mp (on' _ v); omega
      · have := (d.right a ha).mp (on' _ v); omega
      · have := notLow a ha v
        have := notHigh b hb w
        omega
    obtain ⟨j,jl,ja,jb,x,y⟩ := d.lex a b ab equal t na nb lt (on' _ h) (off _ l)
    rcases more j (List.mem_range.mpr jl) with ((e|e)|e)|e
    · exact ja e
    · exact jb e
    · simp [on' _ e] at x
    · simp [off _ e] at y
  | alpha I S =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at ok
    apply d.alpha I S ok.1
    intro a ha b hb lt
    rcases ok.2 a ha b hb with (h|h)|h
    · exact (h lt).elim
    · have q := of_decide_eq_true (List.all_eq_true.mp ok.1.2.2.2.2.1 b hb)
      exact d.apart a b lt q.1 h
    · exact off _ h

end Erdos151.Order67.Master.Priv.Pair
