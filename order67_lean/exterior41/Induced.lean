import order67_lean.exterior41.Transfer

/-! Local counts for I27. The set S is independent of the support
of the critical union. Both labels are inherited from G. -/

namespace Erdos151.Order67.Exterior41
open Reduction
open scoped Classical

def complement (S : Set67) : Set67 := fun x => ¬ S x
noncomputable def mass (G : Host) (S T : Set67) : Int :=
  total fun v => keep (S v) (into G T v : Int)

theorem mass_symm (G : Host) (S T : Set67) : mass G S T = mass G T S := by
  unfold mass into
  simp only [← indicator,take_out]
  rw [transpose]
  refine total_congr fun x => total_congr fun y => ?_
  have eq := propext (show G.adj y x ↔ G.adj x y from ⟨fun e => G.symm e,fun e => G.symm e⟩)
  by_cases h : S y <;> by_cases k : T x <;> simp [keep,h,k,eq]

theorem twice_mono {G Q : Host} (sub : Sub Q G) : twice Q ≤ twice G := by
  rw [← sum_degree,← sum_degree]
  exact total_le fun x => Int.ofNat_le.mpr (degree_mono sub x)

theorem inside_degree {G : Host} {S : Set67} {x : V} (hx : S x) :
    degree (cut G S) x = into G S x :=
  Nat.le_antisymm (count_mono (fun _ e => ⟨e.2.2,e.1⟩))
    (count_mono fun _ e => ⟨e.2,hx,e.1⟩)

theorem partition_degree (G : Host) (S : Set67) (x : V) :
    into G S x + into G (complement S) x = degree G x := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.2) (fun _ h => h.2) (fun _ h k => k.1 h.1)
  · apply count_cover_le
    intro y e
    by_cases h : S y
    · exact .inl ⟨h,e⟩
    · exact .inr ⟨h,e⟩

noncomputable def shortfall (G : Host) (S : Set67) :=
  total fun x => keep (S x) (13 - (degree G x : Int))
noncomputable def markedPairs (G : Host) (S : Set67) := twice (inherited G S)
noncomputable def barePairs (G : Host) (S : Set67) :=
  twice (cut G S) - markedPairs G S

theorem bare_nonneg (G : Host) (S : Set67) : 0 ≤ barePairs G S := by
  have sub : Sub (inherited G S) (cut G S) := fun _ _ e => ⟨e.1.1,e.2⟩
  exact Int.sub_nonneg_of_le (twice_mono sub)

theorem short_nonneg {G : Host} (h4 : K4Free G) (cap : Cap G) (S : Set67) :
    0 ≤ shortfall G S := by
  apply Int.le_trans (Int.le_of_eq total_zero.symm)
  apply total_le
  intro x
  have := degree_le h4 cap x
  unfold keep
  split <;> omega

theorem cross_mass (G : Host) (S : Set67) :
    mass G (complement S) S + markedPairs G S + barePairs G S + shortfall G S =
      (count S : Int)*13 := by
  unfold barePairs
  rw [mass_symm,← total_keep]
  suffices mass G S (complement S) + twice (cut G S) + shortfall G S =
      total (fun x => keep (S x) 13) by omega
  unfold mass shortfall
  rw [← sum_degree,← total_add,← total_add]
  apply total_congr
  intro x
  by_cases hx : S x
  · have := partition_degree G S x
    simp only [keep,hx,if_true,inside_degree hx]
    omega
  · have off : degree (cut G S) x = 0 := count_empty (fun _ e => hx e.2.1)
    simp [keep,hx,off]

def near (G : Host) (S : Set67) (y x : V) : Prop := ¬ S x ∧ G.adj y x

/-- A weight-one exterior vertex y sees a unique inner r. Every vertex
of S missing the exterior neighbours of y, other than r, lies in N(r). -/
theorem singleton_bound {G : Host} {S : Set67} {y : V} (h4 : K4Free G)
    (cap : Cap G) (diam : Complete G) (size : count S = 27)
    (out : ¬ S y) (single : into G S y = 1) :
    13 + (count (near G S y) : Int) ≤ mass G (near G S y) S := by
  let T := near G S y
  have exists_r : ∃ r, S r ∧ G.adj y r := by
    apply Classical.byContradiction
    intro no
    have z : into G S y = 0 := count_empty (fun i h => no ⟨i,h⟩)
    omega
  obtain ⟨r,sr,yr⟩ := exists_r
  have unique (i) (si : S i) (yi : G.adj y i) : i = r :=
    one (A := fun x => S x ∧ G.adj y x) (Nat.le_of_eq single) ⟨si,yi⟩ ⟨sr,yr⟩
  let R := fun i => S i ∧ i ≠ r ∧ ∀ t, T t → ¬ G.adj i t
  have inner (i) (h : R i) : G.adj r i := by
    obtain ⟨t,ty,ti⟩ := diam y i (fun e => out (e.symm ▸ h.1))
      (fun e => h.2.1 (unique i h.1 e))
    by_cases st : S t
    · exact (unique t st (G.symm ty)) ▸ ti
    · exact (h.2.2 t ⟨st,G.symm ty⟩ (G.symm ti)).elim
  have dis (i) (hi : R i) (j) (hj : T j) : ¬ G.adj i j := hi.2.2 j hj
  have safe : Safe G (fun x => R x ∨ T x) := by
    constructor
    · rintro i (hi|hi) j (hj|hj) k (hk|hk) t
      · exact h4 r i j k (inner i hi) (inner j hj) (inner k hk) t
      · exact dis j hj k hk t.2.1
      · exact dis i hi j hj t.1
      · exact dis i hi j hj t.1
      · exact dis k hk i hi t.2.2
      · exact dis j hj k hk t.2.1
      · exact dis k hk i hi t.2.2
      · exact h4 y i j k hi.2 hj.2 hk.2 t
    · rintro i (hi|hi) j (hj|hj) b
      · exact b.2 ⟨r,inner i hi,inner j hj⟩
      · exact dis i hi j hj b.1
      · exact dis j hj i hi (G.symm b.1)
      · exact b.2 ⟨y,hi.2,hj.2⟩
  have add := count_disjoint_le (S := R) (T := T) (U := fun x => R x ∨ T x)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h k => k.1 h.1)
  have combined := Nat.le_trans add (cap _ safe)
  have cover : (count S : Int) ≤ (count R : Int) + (count (fun i => i = r) : Int) + mass G S T := by
    unfold mass
    rw [← indicator,← indicator,← indicator,← total_add,← total_add]
    apply total_le
    intro i
    have yes (si : S i) (ne : i ≠ r) (no : ¬ R i) : 1 ≤ into G T i := by
      by_cases meet : ∃ t, T t ∧ G.adj i t
      · obtain ⟨t,ht⟩ := meet
        have le : count (fun j => j = t) ≤ into G T i :=
          count_mono fun _ e => e.symm ▸ ht
        rw [count_singleton] at le
        exact le
      · exact (no ⟨si,ne,fun t h e => meet ⟨t,h,e⟩⟩).elim
    unfold keep
    split <;> split <;> split <;> try omega
    have := yes (by assumption) (by assumption) (by assumption)
    omega
  rw [count_singleton,size] at cover
  change 13 + (count T : Int) ≤ mass G T S
  rw [mass_symm]
  omega

end Erdos151.Order67.Exterior41
