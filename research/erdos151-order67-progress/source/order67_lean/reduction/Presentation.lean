import order67_lean.reduction.Host

/-! Source-facing statements expressed using adjacency and membership. These need no
project imports. The README records the remaining Mathlib instantiations. -/

namespace Erdos151.Order67.Reduction

open scoped Classical

variable {V W : Type} {G : Graph V} {x y z : V} {n : Nat}

theorem common_iff : Common G x y ↔ ∃ w, G.adj x w ∧ G.adj y w :=
  ⟨fun ⟨w,a,b⟩ => ⟨w,G.symm a,G.symm b⟩,fun ⟨w,a,b⟩ => ⟨w,G.symm a,G.symm b⟩⟩

theorem marked_iff : (marked G).adj x y ↔ G.adj x y ∧ ¬ Bare G x y :=
  ⟨fun e => ⟨e.1,fun h => h.2 e.2⟩,
   fun e => ⟨e.1,Classical.byContradiction (fun no => e.2 ⟨e.1,no⟩)⟩⟩

/-- Restrict a graph without recomputing its edge labels. -/
def pull (G : Graph V) (f : W → V) : Graph W where
  adj i j := G.adj (f i) (f j)
  symm := fun h => G.symm h
  loopless := fun i => G.loopless (f i)

/-- Matches the ambient witness in Residual.nonbareGraph for any embedding f. -/
theorem inherited_iff (f : W → V) (i j : W) :
    (pull (marked G) f).adj i j ↔
      G.adj (f i) (f j) ∧ ∃ w, G.adj (f i) w ∧ G.adj (f j) w :=
  and_congr_right fun _ => common_iff

theorem recomputed_sub_inherited (G : Graph V) (f : W → V) :
    Sub (marked (pull G f)) (pull (marked G) f) := by
  rintro i j ⟨e,k,ki,kj⟩
  exact ⟨e,f k,ki,kj⟩

theorem tri_iff : Tri G x y z ↔ G.adj x y ∧ G.adj x z ∧ G.adj y z :=
  ⟨fun t => ⟨t.1,G.symm t.2.2,t.2.1⟩,fun t => ⟨t.1,t.2.2,G.symm t.2.1⟩⟩

theorem safe_iff (S : V → Prop) : Safe G S ↔
    (∀ a, S a → ∀ b, S b → ∀ c, S c → ¬ (G.adj a b ∧ G.adj a c ∧ G.adj b c)) ∧
    ∀ a, S a → ∀ b, S b → ¬ (G.adj a b ∧ ¬ ∃ w, G.adj w a ∧ G.adj w b) := by
  simp only [Safe,tri_iff,Bare,Common]

theorem complete_iff : Complete G ↔
    ∀ a b, a ≠ b → ¬ G.adj a b → ∃ w, G.adj a w ∧ G.adj b w := by
  simp only [Complete,common_iff]

theorem count_eq_length {S : Fin n → Prop} (l : List (Fin n)) (nd : l.Nodup)
    (mem : ∀ i, i ∈ l ↔ S i) : count S = l.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange n)) nd).mpr
  simp [mem]

/-- The cap with a finite-set API. Instantiate elements with Finset.toList and
collect with the filter of univ. -/
theorem cap_iff {G : Graph (Fin n)} {F : Type}
    (mem : F → Fin n → Prop) (card : F → Nat) (elements : F → List (Fin n))
    (nd : ∀ T, (elements T).Nodup) (size : ∀ T, (elements T).length = card T)
    (spec : ∀ T i, i ∈ elements T ↔ mem T i)
    (collect : ∀ S : Fin n → Prop, ∃ T, ∀ i, mem T i ↔ S i) :
    Cap G ↔ ∀ T, Safe G (mem T) → card T ≤ 13 := by
  have c (T) := (count_eq_length _ (nd T) (spec T)).trans (size T)
  constructor
  · intro h T hs
    rw [← c]
    exact h _ hs
  · intro h S hs
    obtain ⟨T,e⟩ := collect S
    have eq : mem T = S := funext fun i => propext (e i)
    subst S
    rw [c]
    exact h T hs

def CliqueOn (G : Graph V) (S : V → Prop) : Prop :=
  ∀ ⦃i j⦄, S i → S j → i ≠ j → G.adj i j

private theorem pairwise_iff_clique (l : List V) :
    l.Pairwise G.adj ↔ l.Nodup ∧ CliqueOn G (fun x => x ∈ l) := by
  induction l with
  | nil => simp [CliqueOn]
  | cons i l ih =>
    rw [List.pairwise_cons,ih,List.nodup_cons]
    constructor
    · rintro ⟨a,nd,k⟩
      refine ⟨⟨fun h => G.loopless i (a i h),nd⟩,?_⟩
      intro x y hx hy ne
      rcases List.mem_cons.mp hx with rfl|mx <;> rcases List.mem_cons.mp hy with rfl|my
      · exact (ne rfl).elim
      · exact a _ my
      · exact G.symm (a _ mx)
      · exact k mx my ne
    · rintro ⟨⟨h,nd⟩,k⟩
      exact ⟨fun j hj => k (List.mem_cons_self ..) (List.mem_cons_of_mem _ hj)
        (fun e => h (e.symm ▸ hj)),nd,
        fun _ _ hx hy => k (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)⟩

theorem k4free_iff {G : Graph (Fin n)} :
    K4Free G ↔ ∀ S, count S = 4 → ¬ CliqueOn G S := by
  constructor
  · intro h S c k
    let l := (List.finRange n).filter fun x => decide (S x)
    have me : (fun i => i ∈ l) = S := by funext i; simp [l]
    have p : l.Pairwise G.adj :=
      (pairwise_iff_clique l).mpr ⟨List.Nodup.sublist List.filter_sublist (List.nodup_finRange _),
        by rw [me]; exact k⟩
    have len : l.length = 4 := c
    have split {xs : List (Fin n)} {d : Nat} (e : xs.length = d + 1) :
        ∃ i ys, xs = i :: ys ∧ ys.length = d := by
      cases xs with
      | nil => simp at e
      | cons i ys => exact ⟨i,ys,rfl,Nat.succ.inj e⟩
    obtain ⟨v,l₁,e₁,c₁⟩ := split len
    obtain ⟨x,l₂,e₂,c₂⟩ := split c₁
    obtain ⟨y,l₃,e₃,c₃⟩ := split c₂
    obtain ⟨z,e₄⟩ := List.length_eq_one_iff.mp c₃
    rw [e₁,e₂,e₃,e₄] at p
    simp [List.pairwise_cons] at p
    exact h v x y z p.1.1 p.1.2.1 p.1.2.2 (tri_iff.mpr ⟨p.2.1.1,p.2.1.2,p.2.2⟩)
  · intro h v x y z vx vy vz t
    have p : [v,x,y,z].Pairwise G.adj := by
      simp [List.pairwise_cons,vx,vy,vz,t.1,t.2.1,G.symm t.2.2]
    obtain ⟨nd,k⟩ := (pairwise_iff_clique _).mp p
    exact h (fun i => i ∈ [v,x,y,z]) (count_eq_length _ nd (fun _ => Iff.rfl)) k

end Erdos151.Order67.Reduction
