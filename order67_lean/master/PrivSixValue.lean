import order67_lean.master.PrivSixPack

/-! Disjoint address spaces for the edge relation and the extra indicators. -/
namespace Erdos151.Order67.Master.Priv.Six
open Reduction Exterior41 Private41
open scoped Classical

theorem start_step (i : Nat) : start (i+1) = start i + i := by
  have e : (i+1)*i = i*(i-1) + 2*i := by
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.succ_sub_one,Nat.mul_comm (i+1+1) (i+1),Nat.mul_add,Nat.mul_add,
        Nat.mul_one]
      omega
  unfold start
  rw [Nat.add_sub_cancel,e]
  omega

theorem monotone {i j : Nat} (le : i ≤ j) : start i ≤ start j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start_step];omega

theorem boundPair {a b : Nat} (ab : a < b) (hb : b < 29) : pair a b < 406 := by
  have h := monotone (i := b+1) (j := 29) hb
  rw [start_step,show start 29 = 406 by decide] at h
  unfold pair
  rw [Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab)]
  omega

theorem unique {a b i j : Nat} (ab : a < b) (ij : i < j) (e : pair a b = pair i j) :
    a = i ∧ b = j := by
  unfold pair at e
  rw [Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab),
    Nat.max_eq_right (Nat.le_of_lt ij),Nat.min_eq_left (Nat.le_of_lt ij)] at e
  rcases Nat.lt_trichotomy b j with lt|rfl|gt
  · have h := monotone (i := b+1) (j := j) lt
    rw [start_step] at h
    omega
  · omega
  · have h := monotone (i := j+1) (j := b) gt
    rw [start_step] at h
    omega

noncomputable def positive (M : Host) (A W : Set67) (D : V → Set67) (u r : Nat → V)
    (q : Nat → Nat → V) (i : Nat) :=
  if i < 406 then decide (∃ a b, a < b ∧ b < 29 ∧ pair a b = i ∧
    M.adj (vertex u q a) (vertex u q b))
  else if i < 436 then heavy M D u (r ((i-406)/5)) ((i-406)%5)
  else decide (∃ a b, a < b ∧ b < 29 ∧ pair a b = i - 436 ∧
    possible M A W D (vertex u q a) (vertex u q b))

noncomputable def value (M : Host) (A W : Set67) (D : V → Set67) (u r : Nat → V)
    (q : Nat → Nat → V) (i : Nat) := positive M A W D u r q (i%1024) ^^ i.testBit 10

variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}
  {a b : Nat}

theorem neg (i : Nat) : value M A W D u r q (opp i) = !value M A W D u r q i := by
  have h : (i ^^^ 1024) % 1024 = i % 1024 := by
    rw [show 1024 = 2^10 from rfl,Nat.xor_mod_two_pow]
    simp
  simp only [value,opp,h,Nat.testBit_xor,show (1024 : Nat).testBit 10 = true from rfl]
  simp

theorem pos {i} (hi : i < 1024) : value M A W D u r q i = positive M A W D u r q i := by
  simp [value,Nat.mod_eq_of_lt hi,Nat.testBit_lt_two_pow (i := 10) hi]

theorem bitFlag (ha : a < 6) (hb : b < 5) :
    value M A W D u r q (flag a b) = heavy M D u (r a) b := by
  rw [pos (by unfold flag; omega)]
  rw [positive,if_neg (by unfold flag;omega),if_pos (by unfold flag;omega),
    show (flag a b-406)/5 = a by unfold flag; omega,
    show (flag a b-406)%5 = b by unfold flag; omega]

theorem extraEdge (ab : a < b) (hb : b < 29) :
    value M A W D u r q (extra a b) = true ↔ possible M A W D (vertex u q a) (vertex u q b) := by
  have bound := boundPair ab hb
  rw [pos (by unfold extra; omega),positive,if_neg (by unfold extra;omega),
    if_neg (by unfold extra;omega),show extra a b-436 = pair a b by unfold extra;omega]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,ij,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := unique ij ab e
    exact h
  · exact fun h => ⟨a,b,ab,hb,rfl,h⟩

theorem pairLt (ab : a < b) (hb : b < 29) :
    value M A W D u r q (pair a b) = true ↔ M.adj (vertex u q a) (vertex u q b) := by
  have bound := boundPair ab hb
  rw [pos (by omega)]
  simp only [positive,if_pos bound,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,ij,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := unique ij ab e
    exact h
  · exact fun h => ⟨a,b,ab,hb,rfl,h⟩

theorem pairEdge (ha : a < 29) (hb : b < 29) (ne : a ≠ b) :
    value M A W D u r q (pair a b) = true ↔ M.adj (vertex u q a) (vertex u q b) := by
  by_cases lt : a < b
  · exact pairLt lt hb
  rw [show pair a b = pair b a by simp [pair,Nat.min_comm,Nat.max_comm],pairLt (by omega) ha]
  exact ⟨M.symm,M.symm⟩

theorem symbolEdge (ha : a < 29) (hb : b < 5) (ne : b ≠ a) :
    value M A W D u r q (symbol a b) = digit M u (vertex u q a) b := by
  apply Bool.eq_iff_iff.mpr
  simp [symbol,ha,pairEdge ha (show b < 29 by omega) (Ne.symm ne),baseVertex hb,digit]

theorem symbolW (ha : a < 5) (hb : b < 5) (ne : b ≠ a) :
    value M A W D u r q (symbol a b) = Lay.adj M u a b := by
  rw [symbolEdge (by omega) hb ne,baseVertex ha]
  rfl

theorem symbolQuad (la : 5 ≤ a) (ha : a < 29) (hb : b < 5) :
    value M A W D u r q (symbol a b) = digit M u (q (grp a) (idx a)) b := by
  rw [symbolEdge ha hb (by omega),rowVertex la]

theorem symbolMark (la : 29 ≤ a) (ha : a < 35) (hb : b < 5) :
    value M A W D u r q (symbol a b) = heavy M D u (r (a-29)) b := by
  rw [symbol,if_neg (Nat.not_lt.mpr la),bitFlag (by omega) hb]

def view (M : Host) (A W : Set67) (D : V → Set67) (J : List Nat) (x y : V) :=
  if J.length ≤ 2 then M.adj x y else possible M A W D x y

theorem viewSymm {x y : V} {J} (h : view M A W D J x y) : view M A W D J y x := by
  unfold view at h ⊢
  split
  · rename_i l; rw [if_pos l] at h; exact M.symm h
  rename_i l
  rw [if_neg l] at h
  rcases h with h|⟨a,b,nc,xs,ys,dis⟩
  · exact .inl (M.symm h)
  · exact .inr ⟨b,a,fun ⟨z,u,v⟩ => nc ⟨z,v,u⟩,ys,xs,fun i ai yi xi => dis i ai xi yi⟩

theorem viewWithin {x y : V} {J : List Nat} (wx : W x) :
    view M A W D J x y ↔ M.adj x y := by
  unfold view
  split
  · exact Iff.rfl
  exact ⟨fun p => p.elim id (fun h => (h.1 wx).elim),Or.inl⟩

theorem viewGroup (f : Candidate M A W D) {x y i : V} (J : List Nat)
    (a : A i) (dx : D i x) (dy : D i y) : ¬view M A W D J x y := by
  unfold view
  split
  · exact f.ind _ a _ _ dx dy
  · exact fun p => p.elim (f.ind _ a _ _ dx dy) (fun h => h.2.2.2.2.2 i a dx dy)

theorem Pack.visibleEdge (w : Pack M W I D u r q) (J : List Nat) (ab : a < b) (hb : b < 29) :
    value M A W D u r q (visible J a b) = true ↔ view M A W D J (vertex u q a) (vertex u q b) := by
  by_cases small : J.length ≤ 2
  · simp [visible,small,view,pairLt ab hb]
  by_cases ha : a < 5
  · have wa : W (vertex u q a) := by rw [baseVertex ha]; exact w.base.mem a ha
    rw [visible,if_pos (.inr (.inl ha)),pairLt ab hb,viewWithin wa]
  rw [visible,if_neg (by omega),extraEdge ab hb,view,if_neg small]

end Erdos151.Order67.Master.Priv.Six
