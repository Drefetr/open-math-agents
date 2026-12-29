import CubeHomes
import CubeMajority

/-! An actual grouped index for every finite budget. The empty label
does not need a strict majority and must be treated separately when
passing from a support avoiding zero to a support containing zero. -/

namespace Price58
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {k h : ℕ}

theorem majority_avoid {X : Finset (Finset α)} {v : Finset α}
    (hv : v.card = 2*k)
    (maj : ∀ j ∈ X, j.Nonempty → j.card < 2 * (v ∩ j).card) :
    Disjoint (cubeN k v) X ∧
    (∅ ∉ X → ∀ a ∉ v, Disjoint (cubeN k (insert a v)) X) := by
  have gap (j : Finset α) (hj : j ∈ X) (ne : j.Nonempty) : dist j v < 2*k := by
    have := dist_count j v
    rw [inter_comm] at this
    have := maj j hj ne
    omega
  constructor
  · apply disjoint_left.mpr
    intro j inj hx
    by_cases he : j = ∅
    · simp [he, mem_N, dist_comm (∅ : Finset α) v, hv] at inj
    exact (not_lt_of_ge (gap j hx (nonempty_iff_ne_empty.mpr he)).le) (mem_N.mp inj)
  · intro nz a ha
    apply disjoint_left.mpr
    intro j inj hx
    have ne : j.Nonempty := nonempty_iff_ne_empty.mpr fun eq => nz (eq ▸ hx)
    have ht := dist_tri j v (insert a v)
    have hd := dist_sub (subset_insert a v)
    rw [card_insert_of_notMem ha] at hd
    have := gap j hx ne
    exact (not_lt_of_ge (by omega : dist j (insert a v) ≤ 2*k)) (mem_N.mp inj)

/-- The support predicates describe all neighbourhoods, split by zero. -/
structure IsCube (k : ℕ) (D : Design (Finset α) h) : Prop where
  dim : Fintype.card α = 3*k+1
  big : 2 ≤ k
  zero : D.zero = ∅
  S : D.S = cubeN k ∅
  neigh : D.N = cubeN k
  supp : ∀ t, D.A t ∨ D.B t ↔ ∃ v, t = cubeN k v

/-- Every sufficiently large radius works for the given edit budget. -/
theorem grouped_cube_at (h k : ℕ) (size : 2^(32*(2*h+1)) ≤ k) :
    h < k ∧ ∃ D : Design (Finset (Fin (3*k+1))) h, IsCube k D := by
  have big := lt_of_lt_of_le Nat.lt_two_pow_self size
  have hk : h < k := by omega
  have ck : 2 ≤ k := by omega
  obtain ⟨V,cv,wt,maj⟩ := Majority.exact_list (2*h+1) (by omega) k size
  let α := Fin (3*k+1)
  have dim : Fintype.card α = 3*k+1 := Fintype.card_fin _
  obtain ⟨f,homes,hit,one⟩ := cube_homes dim (by omega) cv wt
  let A := fun t : Finset (Finset α) => ∃ v : Finset α, v.card ≤ 2*k ∧ t = cubeN k v
  let B := fun t : Finset (Finset α) => ∃ v : Finset α, 2*k < v.card ∧ t = cubeN k v
  have supp (t : Finset (Finset α)) : A t ∨ B t ↔ ∃ v, t = cubeN k v := by
    constructor
    · rintro (⟨v,_,e⟩ | ⟨v,_,e⟩) <;> exact ⟨v,e⟩
    · rintro ⟨v,rfl⟩
      exact (le_or_gt v.card (2*k)).imp (fun p => ⟨v,p,rfl⟩) (fun p => ⟨v,p,rfl⟩)
  have bz (t : Finset (Finset α)) (p : B t) : ∅ ∈ t := by
    obtain ⟨v,w,rfl⟩ := p
    exact (N_symm _ _ _).mpr ((N_zero v).mpr w)
  have ind (t : Finset (Finset α)) (p : A t ∨ B t) :
      ∀ i ∈ t, Disjoint (cubeN k i) t := by
    obtain ⟨v,rfl⟩ := (supp t).mp p
    intro i hi
    exact disjoint_left.mpr fun j hj hj' => (not_lt_of_ge (N_free dim hj' hi)) (mem_N.mp hj)
  have bd (t : Finset (Finset α)) (p : B t) : Disjoint t (cubeN k ∅) :=
    (ind t (.inr p) _ (bz _ p)).symm
  have sz (t : Finset (Finset α)) (p : A t ∨ B t) :
      t.card = (cubeN k (∅ : Finset α)).card := by
    obtain ⟨v,rfl⟩ := (supp t).mp p
    exact (N_card dim v).trans (N_card dim ∅).symm
  refine ⟨hk,{
    zero := ∅
    S := cubeN k ∅
    home := f
    N := cubeN k
    A := A
    B := B
    large := hk.trans (N_large dim (by omega))
    not_zero := by simp [N_zero]
    origin := rfl
    homes := homes
    star := fun j hj => ⟨j, le_of_not_gt (mt (N_zero _).mpr hj), rfl⟩
    hit := ?_
    avoid := ?_
    near := ?_
    a_card := fun t p => sz t (.inl p)
    b_card := fun t p => sz t (.inr p)
    a_zero := ?_
    b_zero := bz
    b_disj := bd
    independent := ind
    symmetric := N_symm k
  }, ⟨dim, ck, rfl, rfl, rfl, supp⟩⟩
  · rintro _ ⟨v,w,rfl⟩
    exact hit v w
  · intro X hx
    obtain ⟨v,hv,p⟩ := maj X (by omega)
    exact ⟨cubeN k v, ⟨v,(wt _ hv).le,rfl⟩,
      (majority_avoid (wt _ hv) p).1, one v hv⟩
  · intro X hx zero
    obtain ⟨v,hv,p⟩ := maj X (by omega)
    obtain ⟨a,-,ha⟩ := exists_mem_notMem_of_card_lt_card
      (show v.card < (univ : Finset α).card by rw [card_univ, dim, wt _ hv]; omega)
    have bt : B (cubeN k (insert a v)) :=
      ⟨_, by rw [card_insert_of_notMem ha, wt _ hv]; omega, rfl⟩
    exact ⟨_,bt,(majority_avoid (wt _ hv) p).2 zero a ha,bd _ bt⟩
  · rintro _ ⟨v,w,rfl⟩
    rw [N_symm, N_zero]
    exact not_lt_of_ge w

theorem grouped_cube (h : ℕ) :
    ∃ k : ℕ, h < k ∧ ∃ D : Design (Finset (Fin (3*k+1))) h, IsCube k D :=
  ⟨_,grouped_cube_at h _ le_rfl⟩

end Price58
