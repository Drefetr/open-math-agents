import Budget

/- Adapt the independent-set recurrence of JointRepair/Fifteen.lean to
the 18 sites in Surrogates §2. The row masks are the complete adjacency
data. All shape and profile assertions are checked by the kernel. -/
namespace Erdos151.Closure127.Mixed.Sites
open Erdos151.Return78 Erdos151.JointRepair

abbrev Site := Fin 18
private def row : Nat → Nat
  | 0 => 55362
  | 1 => 67457
  | 2 => 152712
  | 3 => 107268
  | 4 => 117024
  | 5 => 143888
  | 6 => 205825
  | 7 => 43014
  | 8 => 135194
  | 9 => 18474
  | 10 => 32838
  | 11 => 131729
  | 12 => 65829
  | 13 => 16616
  | 14 => 8725
  | 15 => 1177
  | 16 => 4186
  | 17 => 2404
  | _ => 0

private def edge (i j : Site) : Bool := (row i.val).testBit j.val

def tag (i : Site) : Nat :=
  if i.val < 6 then 0 else if i.val < 10 then 1 else if i.val < 14 then 2 else 3

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem shape : ∀ i j : Site,
    edge i i = false ∧ edge i j = edge j i ∧
    (edge i j = true →
      (tag i = tag j → tag i = 0) ∧ (∀ k : Site, edge i k = true → edge j k = false)) := by
  decide +kernel

def net : Graph Site where
  adj i j := edge i j = true
  symm := by
    intro i j h
    exact (shape i j).2.1.symm.trans h
  loopless := by
    intro i h
    exact Bool.false_ne_true ((shape i i).1.symm.trans h)

theorem tri : ∀ a b c, ¬ Triangle net a b c := by
  rintro a b c ⟨ab, ac, bc⟩
  exact Bool.false_ne_true (((shape a b).2.2 ab).2 c ac |>.symm.trans bc)

theorem sep (i j : Site) : net.adj i j → tag i = tag j → tag i = 0 := by
  intro ij
  exact ((shape i j).2.2 ij).1

structure Valid (b : List Site) : Prop where
  nd : b.Nodup
  ind : ∀ s t, s ∈ b → t ∈ b → ¬ net.adj s t

def Avoid (b : List Site) (g : Nat) := ∀ i ∈ b, tag i ≠ g

/-- Branch on taking the first site. At zero fuel the number of remaining
    candidates is always an upper bound. -/
private def bound : Nat → List Site → Nat
  | 0, xs => xs.length
  | _+1, [] => 0
  | n+1, x :: xs => max (bound n xs) (bound n (xs.filter (fun y => !edge x y)) + 1)

private theorem sound {b : List Site} (h : Valid b) (n : Nat) (xs : List Site)
    (sub : b ⊆ xs) : b.length ≤ bound n xs := by
  induction n generalizing b xs with
  | zero => exact h.nd.length_le_of_subset sub
  | succ n ih =>
    cases xs with
    | nil => exact h.nd.length_le_of_subset sub
    | cons x xs =>
      rw [bound]
      by_cases hx : x ∈ b
      · have ok : Valid (b.erase x) :=
          ⟨h.nd.erase x, fun s t hs ht =>
            h.ind s t (List.mem_of_mem_erase hs) (List.mem_of_mem_erase ht)⟩
        have lt : b.erase x ⊆ xs.filter (fun y => !edge x y) := by
          intro y hy
          have ys := List.mem_of_mem_erase hy
          apply List.mem_filter.mpr
          constructor
          · exact (List.mem_cons.mp (sub ys)).resolve_left
              (fun e => h.nd.not_mem_erase (e ▸ hy))
          · have ne : edge x y = false := (Bool.not_eq_true _).mp (h.ind x y hx ys)
            simp [ne]
        have k := ih ok _ lt
        rw [List.length_erase_of_mem hx] at k
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        omega
      · refine Nat.le_trans (ih h xs ?_) (Nat.le_max_left _ _)
        intro y hy
        exact (List.mem_cons.mp (sub hy)).resolve_left (fun e => hx (e ▸ hy))

private def domain (ban : List Nat) : List Site :=
  (List.finRange 18).filter (fun i => !(tag i ∈ ban))

private theorem restricted {b : List Site} (h : Valid b) (ban : List Nat)
    (avoid : ∀ g ∈ ban, Avoid b g) : b.length ≤ bound 18 (domain ban) := by
  apply sound h
  intro i hi
  apply List.mem_filter.mpr
  have k : tag i ∉ ban := fun e => avoid _ e i hi rfl
  exact ⟨List.mem_finRange i, by simp [k]⟩



variable {V : Type} {G : Graph V} {P : V → Prop} {l : List V} {n C : Nat}
open Classical in
noncomputable def skipRoot (b : List Site) (i : Nat) (x : V) :=
  if Avoid b i then [x] else []

theorem profile {b : List Site} (h : Valid b) (x y z : V) :
    b.length + 0 + (skipRoot b 1 x ++ skipRoot b 2 y ++ skipRoot b 3 z).length ≤ 6 := by
  classical
  by_cases h1 : Avoid b 1 <;> by_cases h2 : Avoid b 2 <;> by_cases h3 : Avoid b 3
  · have cap : b.length ≤ 3 := Nat.le_trans
      (restricted h [1,2,3] (by simp [h1,h2,h3])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 4 := Nat.le_trans
      (restricted h [1,2] (by simp [h1,h2])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 4 := Nat.le_trans
      (restricted h [1,3] (by simp [h1,h3])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 5 := Nat.le_trans
      (restricted h [1] (by simp [h1])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 4 := Nat.le_trans
      (restricted h [2,3] (by simp [h2,h3])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 5 := Nat.le_trans
      (restricted h [2] (by simp [h2])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 5 := Nat.le_trans
      (restricted h [3] (by simp [h3])) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega
  · have cap : b.length ≤ 6 := Nat.le_trans
      (restricted h [] (by simp)) (by decide +kernel)
    simp [skipRoot,h1,h2,h3]
    omega

private theorem selected {b : List Site} {i : Nat} {x : V} (miss : x ∉ skipRoot b i x) :
    ∃ s ∈ b, tag s = i := by
  apply Classical.byContradiction
  intro no
  have a : Avoid b i := fun s hs eq => no ⟨s,hs,eq⟩
  exact miss (by simp [skipRoot,a])

/-- Each of three disjoint classes guards the root assigned to it. -/
theorem eighteen (h : Failure G n C) (c : Cut G P l) (len : l.length = 6)
    {a b e : V} (ha : a ∈ l) (hb : b ∈ l) (he : e ∈ l)
    (A B E : V → Prop)
    (sa : ∀ z, A z → G.adj a z) (sb : ∀ z, B z → G.adj b z) (se : ∀ z, E z → G.adj e z)
    (ab : ∀ z, A z → B z → False) (ae : ∀ z, A z → E z → False)
    (be : ∀ z, B z → E z → False)
    (hit : ∀ x ∈ l, ∀ y ∈ l, ∀ z, ¬ P z → Triangle G x y z →
      (A z ∧ (a = x ∨ a = y)) ∨ (B z ∧ (b = x ∨ b = y)) ∨ (E z ∧ (e = x ∨ e = y))) :
    AtLeast P 19 := by
  let U := fun (i : Site) z => (tag i = 1 ∧ A z) ∨ (tag i = 2 ∧ B z) ∨ (tag i = 3 ∧ E z)
  apply price h c (F := net) (U := U) (d := 0) _ (.inl rfl)
  constructor
  · refine ⟨tri,?_,?_⟩
    · intro i x y dx dy ix iy xy
      rcases ix with ⟨t,u⟩|⟨t,u⟩|⟨t,u⟩ <;> rcases iy with ⟨s,v⟩|⟨s,v⟩|⟨s,v⟩
      all_goals first
        | exact c.clean a ha x y dx dy ⟨sa x u,sa y v,xy⟩
        | exact c.clean b hb x y dx dy ⟨sb x u,sb y v,xy⟩
        | exact c.clean e he x y dx dy ⟨se x u,se y v,xy⟩
        | omega
    · intro i j z ij _ ix jx
      have neq := sep i j ij
      have dab := ab z
      have dae := ae z
      have dbe := be z
      unfold U at ix jx
      grind
  · intro xs nd ind
    refine ⟨skipRoot xs 1 a ++ skipRoot xs 2 b ++ skipRoot xs 3 e,?_,?_⟩
    · rw [len]
      exact profile ⟨nd,fun i j hi hj => ind i hi j hj⟩ a b e
    · intro x hx y hy z dz t
      simp only [List.mem_append]
      rcases hit x hx y hy z dz t with ⟨u,m⟩|⟨u,m⟩|⟨u,m⟩
      · by_cases miss : a ∈ skipRoot xs 1 a
        · grind
        obtain ⟨s,hs,k⟩ := selected miss
        exact .inr (.inr ⟨s,hs,.inl ⟨k,u⟩⟩)
      · by_cases miss : b ∈ skipRoot xs 2 b
        · grind
        obtain ⟨s,hs,k⟩ := selected miss
        exact .inr (.inr ⟨s,hs,.inr (.inl ⟨k,u⟩)⟩)
      · by_cases miss : e ∈ skipRoot xs 3 e
        · grind
        obtain ⟨s,hs,k⟩ := selected miss
        exact .inr (.inr ⟨s,hs,.inr (.inr ⟨k,u⟩)⟩)

#print axioms profile
#print axioms eighteen
end Erdos151.Closure127.Mixed.Sites
