import order67_lean.master.PrivPairBase

/-! Order W by degree and then lexicographically within each degree.
Order the groups by double-hit words, and order the positions in each
group by their masks on W. -/
namespace Erdos151.Order67.Master.Priv.Pair
open Reduction Exterior41 Private41
open scoped Classical

def word : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => (if f 0 then 2^n else 0) + word n (fun j => f (j+1))

theorem word_lt (n : Nat) (f : Nat → Bool) : word n f < 2^n := by
  induction n generalizing f with
  | zero => rw [word]; decide
  | succ n ih =>
    have := ih (fun j => f (j+1))
    rw [word,Nat.pow_succ]
    split <;> omega

theorem lexical {n : Nat} {f d : Nat → Bool} {i : Nat} (h : word n f ≤ word n d)
    (hi : i < n) (fi : f i = true) (di : d i = false) :
    ∃ j, j < i ∧ f j = false ∧ d j = true := by
  induction n generalizing f d i with
  | zero => omega
  | succ n ih =>
    rw [word,word] at h
    by_cases eq : f 0 = d 0
    · rw [eq] at h
      have le := Nat.le_of_add_le_add_left h
      cases i with
      | zero => rw [fi,di] at eq; contradiction
      | succ i =>
        obtain ⟨j,l,u,v⟩ := ih le (by omega) fi di
        exact ⟨j+1,by omega,u,v⟩
    have := word_lt n (fun j => d (j+1))
    cases f0 : f 0 <;> cases d0 : d 0
    · exact (eq (f0.trans d0.symm)).elim
    · refine ⟨0,?_,f0,d0⟩
      cases i
      · rw [fi] at f0; contradiction
      · omega
    · simp [f0,d0] at h; omega
    · exact (eq (f0.trans d0.symm)).elim

def Ordered (M : Host) (W : Set67) (u : Nat → V) : Prop :=
  Labels W 11 u ∧ ∀ a b, a < b → b < 11 → into M W (u a) ≤ into M W (u b)

noncomputable def heavy (M : Host) (D : V → Set67) (u : Nat → V) (x : V) (i : Nat) :=
  decide (2 ≤ into M (D x) (u i))

structure Pack (M : Host) (W I : Set67) (D : V → Set67) (u r : Nat → V)
    (q : Nat → Nat → V) : Prop where
  base : Labels W 11 u
  sorted : ∀ a b, a < b → b < 11 → into M W (u a) ≤ into M W (u b)
  groups : Labels I 4 r
  row : ∀ i, i < 4 → Labels (D (r i)) 4 (q i)
  canonical : ∀ a b, a < b → b < 11 → into M W (u a) = into M W (u b) →
    Lay.Lex (Lay.matrix (Lay.adj M u)) (Lay.matrix (Lay.move (Lay.adj M u) a b)) 289
  outer : ∀ i j, i < j → j < 4 → word 11 (heavy M D u (r i)) ≤ word 11 (heavy M D u (r j))
  inner : ∀ i, i < 4 → ∀ a b, a < b → b < 4 →
    word 11 (digit M u (q i a)) ≤ word 11 (digit M u (q i b))

variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}

theorem permute (w : Ordered M W u) {a b : Nat} (ab : a < b) (hb : b < 11)
    (eq : into M W (u a) = into M W (u b)) :
    Ordered M W (fun x => u (Lay.swap a b x)) := by
  have l (x : Nat) (hx : x < 11) : Lay.swap a b x < 11 := by
    unfold Lay.swap; split; assumption; split <;> omega
  have inv (x : Nat) : Lay.swap a b (Lay.swap a b x) = x := by
    by_cases h : x = a
    · rw [h,Lay.swap_left,Lay.swap_right]
    by_cases j : x = b
    · rw [j,Lay.swap_right,Lay.swap_left]
    rw [Lay.fixed h j,Lay.fixed h j]
  have deg (x) : into M W (u (Lay.swap a b x)) = into M W (u x) := by
    unfold Lay.swap
    split
    · rename_i e; rw [e,eq]
    split
    · rename_i e; rw [e,eq]
    · rfl
  refine ⟨⟨fun _ hx => w.1.mem _ (l _ hx),?_⟩,?_⟩
  · intro x y hx hy e
    have h := w.1.inj _ _ (l _ hx) (l _ hy) e
    rw [← inv x,h,inv]
  · intro x y xy hy
    rw [deg,deg]
    exact w.2 x y xy hy

theorem Base.assign (h : Base M A W I D) : ∃ u r q, Pack M W I D u r q := by
  obtain ⟨f,fl,fo⟩ := labels _ _ h.eleven (into M W)
  obtain ⟨u,ul,lo⟩ := Lay.minimize 289 (Ordered M W)
    (fun u => Lay.matrix (Lay.adj M u)) ⟨f,fl,fo⟩
  obtain ⟨r,rl,ord⟩ := labels _ _ h.four (fun x => word 11 (heavy M D u x))
  have ex (i : Nat) (hi : i < 4) := labels _ _ (h.quads _ (rl.mem _ hi))
    (fun x => word 11 (digit M u x))
  let q (i : Nat) := if hi : i < 4 then Classical.choose (ex i hi) else u
  have spec (i) (hi : i < 4) : Labels (D (r i)) 4 (q i) ∧
      ∀ a b, a < b → b < 4 → word 11 (digit M u (q i a)) ≤ word 11 (digit M u (q i b)) := by
    unfold q
    rw [dif_pos hi]
    exact Classical.choose_spec (ex i hi)
  exact ⟨u,r,q,ul.1,ul.2,rl,fun i hi => (spec i hi).1,
    fun _ _ ab hb eq => lo _ (permute ul ab hb eq),ord,fun i hi => (spec i hi).2⟩

def idx (a : Nat) := (a-11)%4
def vertex (u : Nat → V) (q : Nat → Nat → V) (a : Nat) :=
  if a < 11 then u a else q (grp a) (idx a)

theorem index {a} (ha : a < 27) : grp a < 4 := by unfold grp; omega
theorem localIndex (a) : idx a < 4 := by unfold idx; omega
theorem owner {a} (lo : 11 ≤ a) : slot (grp a) (idx a) = a := by
  unfold slot grp idx
  omega
theorem baseVertex {a} (ha : a < 11) : vertex u q a = u a := if_pos ha
theorem rowVertex {a} (ha : 11 ≤ a) : vertex u q a = q (grp a) (idx a) :=
  if_neg (Nat.not_lt.mpr ha)
theorem entryVertex (i j) (hj : j < 4) : vertex u q (slot i j) = q i j := by
  rw [rowVertex (by unfold slot; omega)]
  have h : grp (slot i j) = i := by unfold grp slot; omega
  have e : idx (slot i j) = j := by unfold idx slot; omega
  rw [h,e]

namespace Pack
variable (w : Pack M W I D u r q)
include w

theorem assigned {a} (lo : 11 ≤ a) (hi : a < 27) :
    D (r (grp a)) (vertex u q a) := by
  rw [rowVertex lo]
  exact (w.row _ (index hi)).mem _ (localIndex _)

theorem all (h : Base M A W I D) : Labels (zone W I D) 27 (vertex u q) := by
  have active (a) (hi : a < 27) := h.sub _ (w.groups.mem (grp a) (index hi))
  constructor
  · intro a hi
    by_cases l : a < 11
    · exact .inl (by rw [baseVertex l]; exact w.base.mem a l)
    · exact .inr ⟨_,w.groups.mem _ (index hi),w.assigned (by omega) hi⟩
  intro a b ha hb e
  by_cases l : a < 11
  · by_cases t : b < 11
    · rw [baseVertex l,baseVertex t] at e
      exact w.base.inj _ _ l t e
    · have d := h.dis _ _ (active b hb) (w.assigned (by omega) hb)
      rw [← e,baseVertex l] at d
      exact (d (w.base.mem a l)).elim
  by_cases t : b < 11
  · have d := h.dis _ _ (active a ha) (w.assigned (by omega) ha)
    rw [e,baseVertex t] at d
    exact (d (w.base.mem b t)).elim
  have ea := w.assigned (show 11 ≤ a by omega) ha
  rw [e] at ea
  have same := h.unique _ _ _ (active a ha) (active b hb) ea (w.assigned (by omega) hb)
  have eq := w.groups.inj _ _ (index ha) (index hb) same
  rw [rowVertex (by omega),rowVertex (by omega),eq] at e
  have j := (w.row _ (index hb)).inj _ _ (localIndex a) (localIndex b) e
  exact (owner (show 11 ≤ a by omega)).symm.trans (by rw [eq,j,owner (show 11 ≤ b by omega)])

end Pack
end Erdos151.Order67.Master.Priv.Pair
