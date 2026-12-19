import order67_lean.reduction.Basic

/-! Counting with predicates on `Fin n`. The diameter estimate counts an
immediate neighbour and all its continuations except the return to the root. -/

namespace Erdos151.Order67.Reduction

open scoped Classical

variable {n : Nat} {S T U : Fin n → Prop} {G H : Graph (Fin n)}

noncomputable def count (S : Fin n → Prop) : Nat :=
  ((List.finRange n).filter fun x => decide (S x)).length

noncomputable def degree (G : Graph (Fin n)) (v : Fin n) : Nat := count (G.adj v)

noncomputable def bareDegree (G : Graph (Fin n)) (v : Fin n) : Nat := count (Bare G v)

noncomputable def highCount (G : Graph (Fin n)) : Nat :=
  count (fun v => 6 ≤ bareDegree G v)

def Cap (G : Graph (Fin n)) : Prop := ∀ S, Safe G S → count S ≤ 13

theorem count_all (n : Nat) : count (fun _ : Fin n => True) = n := by
  unfold count
  rw [List.filter_eq_self.mpr (by simp), List.length_finRange]

theorem count_empty (h : ∀ x, ¬ S x) : count S = 0 := by
  unfold count
  rw [List.filter_eq_nil_iff.mpr (by intro x _ he; exact h x (of_decide_eq_true he))]
  rfl

theorem count_singleton (v : Fin n) : count (fun x => x = v) = 1 := by
  unfold count
  have eq : (fun x => @decide (x = v) (Classical.propDecidable _)) =
      (fun x => decide (x = v)) := by funext x; simp
  rw [eq]
  suffices ∀ l : List (Fin n), l.Nodup → v ∈ l →
      (l.filter fun x => decide (x = v)).length = 1 from
    this _ (List.nodup_finRange _) (List.mem_finRange _)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro nd hv
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    by_cases e : a = v
    · subst a
      have empty : (l.filter fun x => decide (x = v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx he
        exact ha ((of_decide_eq_true he : x = v) ▸ hx)
      simp [empty]
    · simp [e,ih hl ((List.mem_cons.mp hv).resolve_left (Ne.symm e))]

theorem count_mono (h : ∀ x, S x → T x) : count S ≤ count T := by
  simp only [count, ← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hx : S x
    · simp [hx,h x hx,ih]
    · simp only [List.countP_cons,decide_eq_true_eq,hx,if_false]
      omega

theorem count_disjoint_le (hS : ∀ x, S x → U x) (hT : ∀ x, T x → U x)
    (hd : ∀ x, S x → ¬ T x) : count S + count T ≤ count U := by
  simp only [count, ← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hs : S x
    · simp only [List.countP_cons,decide_eq_true_eq,hs,hd x hs,hS x hs,if_true,if_false]
      omega
    · by_cases ht : T x
      · simp only [List.countP_cons,decide_eq_true_eq,hs,ht,hT x ht,if_true,if_false]
        omega
      · simp only [List.countP_cons,decide_eq_true_eq,hs,ht,if_false]
        omega

theorem count_cover_le (h : ∀ x, U x → S x ∨ T x) : count U ≤ count S + count T := by
  simp only [count, ← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hu : U x
    · rcases h x hu with hs | ht
      · simp only [List.countP_cons,decide_eq_true_eq,hu,hs,if_true]
        omega
      · simp only [List.countP_cons,decide_eq_true_eq,hu,ht,if_true]
        omega
    · simp only [List.countP_cons,decide_eq_true_eq,hu,if_false]
      omega

theorem count_lt (h : ∀ x, S x → T x) {v : Fin n} (hv : T v) (hs : ¬ S v) :
    count S < count T := by
  have hi := count_disjoint_le (T := fun x => x = v) h
    (fun x e => e.symm ▸ hv) (fun x hx e => hs (e ▸ hx))
  rw [count_singleton] at hi
  exact hi

theorem count_covered {ι : Type} (l : List ι) (P : ι → Fin n → Prop) (d : Nat)
    (hc : ∀ x, S x → ∃ i ∈ l, P i x)
    (hb : ∀ i ∈ l, count (P i) ≤ d) : count S ≤ d * l.length := by
  induction l generalizing S with
  | nil =>
    rw [count_empty (by intro x hx; obtain ⟨i,hi,_⟩ := hc x hx; cases hi)]
    exact Nat.zero_le _
  | cons i l ih =>
    let T := fun x => ∃ j ∈ l, P j x
    have cover : ∀ x, S x → P i x ∨ T x := by
      intro x hx
      obtain ⟨j,hj,hp⟩ := hc x hx
      rcases List.mem_cons.mp hj with e | hm
      · exact Or.inl (e ▸ hp)
      · exact Or.inr ⟨j,hm,hp⟩
    have bound := ih (S := T) (fun _ h => h)
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have head := hb i (List.mem_cons_self ..)
    rw [List.length_cons,Nat.mul_succ]
    have union := count_cover_le cover
    omega

theorem safe_neighbourhood {V : Type} {G : Graph V} (h4 : K4Free G) (v : V) :
    Safe G (G.adj v) :=
  ⟨fun x hx y hy z hz => h4 v x y z hx hy hz,
   fun _ hx _ hy hb => hb.2 ⟨v,hx,hy⟩⟩

theorem degree_le (h4 : K4Free G) (cap : Cap G) (v : Fin n) : degree G v ≤ 13 :=
  cap _ (safe_neighbourhood h4 v)

theorem degree_mono (s : Sub G H) (v : Fin n) : degree G v ≤ degree H v :=
  count_mono (fun _ h => s h)

/-- Recompute both labels at this host before counting. -/
theorem degree_split (G : Graph (Fin n)) (v : Fin n) :
    degree (marked G) v + bareDegree G v = degree G v := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.1) (fun _ h b => b.2 h.2)
  · apply count_cover_le
    intro y h
    by_cases c : Common G v y
    · exact Or.inl ⟨h,c⟩
    · exact Or.inr ⟨h,c⟩

theorem bareDegree_mono (b : ∀ ⦃x y⦄, Bare G x y → Bare H x y) (v : Fin n) :
    bareDegree G v ≤ bareDegree H v :=
  count_mono (fun _ h => b h)

theorem high_mono (b : ∀ ⦃x y⦄, Bare G x y → Bare H x y) {v : Fin n}
    (h : 6 ≤ bareDegree G v) : 6 ≤ bareDegree H v :=
  Nat.le_trans h (bareDegree_mono b v)

theorem highCount_mono (b : ∀ ⦃x y⦄, Bare G x y → Bare H x y) : highCount G ≤ highCount H :=
  count_mono (fun _ h => high_mono b h)

/-- The radius-two ball around `v` has size at most one plus the product
of its degree and any uniform degree bound. -/
theorem moore_bound (hc : Complete G) {d : Nat} (hd : ∀ x, degree G x ≤ d) (v : Fin n) :
    n ≤ 1 + d * degree G v := by
  let N := (List.finRange n).filter fun i => decide (G.adj v i)
  have mem (i : Fin n) : i ∈ N ↔ G.adj v i := by simp [N]
  let P := fun i x => x = i ∨ (x ≠ v ∧ G.adj i x)
  have cover (x : Fin n) (hx : x ≠ v) : ∃ i ∈ N, P i x := by
    by_cases e : G.adj v x
    · exact ⟨x,(mem x).mpr e,Or.inl rfl⟩
    obtain ⟨i,hi,hix⟩ := hc v x (Ne.symm hx) e
    exact ⟨i,(mem i).mpr (G.symm hi),Or.inr ⟨hx,hix⟩⟩
  have bound (i : Fin n) (hi : i ∈ N) : count (P i) ≤ d := by
    have sub := count_disjoint_le (S := fun x => x = v) (T := fun x => x ≠ v ∧ G.adj i x)
      (U := G.adj i) (fun _ e => e.symm ▸ G.symm ((mem i).mp hi))
      (fun _ h => h.2) (fun _ e h => h.1 e)
    have add := count_cover_le (U := P i) (S := fun x => x = i)
      (T := fun x => x ≠ v ∧ G.adj i x) (fun _ h => h)
    rw [count_singleton] at sub add
    exact Nat.le_trans add (Nat.le_trans sub (hd i))
  have split := count_cover_le (U := fun _ => True) (S := fun x => x = v)
    (T := fun x => x ≠ v) (fun x _ => Classical.em (x = v))
  rw [count_all,count_singleton] at split
  exact Nat.le_trans split (Nat.add_le_add_left (count_covered N P d cover bound) 1)

theorem diameter_bound {G : Graph (Fin 67)} (h4 : K4Free G) (cap : Cap G)
    (hc : Complete G) (v : Fin 67) : 66 ≤ 13 * degree G v := by
  have h := moore_bound hc (degree_le h4 cap) v
  omega

theorem degree_ge {G : Graph (Fin 67)} (h4 : K4Free G) (cap : Cap G)
    (hc : Complete G) (v : Fin 67) : 6 ≤ degree G v := by
  have h := diameter_bound h4 cap hc v
  omega

end Erdos151.Order67.Reduction
