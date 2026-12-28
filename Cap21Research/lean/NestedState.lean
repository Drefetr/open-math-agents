import NestedLimit

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27
open scoped Classical


structure State where
  q : ℕ
  d : ℕ
  E : ℤ
  u : ℕ

structure Possible (s k : ℕ) (t : State) : Prop where
  q9 : 9 ≤ t.q
  qd : t.q ≤ t.d
  d21 : t.d ≤ 21
  u173 : t.u ≤ 173
  low : base179 k ≤ t.E
  high : t.E ≤ s*((t.q:ℤ)-8)
  parity : t.E % 2 = 0
  small : ∀ p : ℕ, p ≤ 5 → (p = 0 ∨ limit (p-1) < t.q) →
    s+p ≤ 20+t.q → t.E ≤ ceiling s t.d 0 t.q 0 p
  equal : ∀ p : ℕ, 1 ≤ p → p ≤ 3 → s+p = 21+t.q →
    t.E ≤ ceiling s t.d 0 t.q 0 p ∨
      8*(t.q:ℤ) ≤ (20-(p:ℤ))*((t.q:ℤ)-8) ∧
      176+2*(t.q:ℤ)+16*((t.q:ℤ)-p)+16 ≤ t.E+8*(s:ℤ)

structure Region where
  s : ℕ
  k : ℕ
  q : ℕ
  bot : ℕ
  top : ℕ
  lo : ℤ
  hi : ℤ

def Region.matches (r : Region) (s k : ℕ) (t : State) : Prop :=
  (r.s = 0 ∨ r.s = s) ∧ r.k ≤ k ∧ t.q ≤ r.q ∧ r.bot ≤ t.u ∧ t.u ≤ r.top ∧ r.lo ≤ t.E ∧ t.E ≤ r.hi

def space (x : CutRow) := 21*x.h+12*x.a

def Region.allows (r : Region) (x : CutRow) : Prop :=
  x.q ≤ r.q ∧ r.bot ≤ space x ∧ base179 r.k ≤ localLimit r.s x

private theorem weaken {s p : ℕ} {x : CutRow} {E : ℤ}
    (h : Bound 173 s x.d x.b x.q x.a p E) : E ≤ ceiling s x.d 0 x.q 0 p := by
  have mono : bill21 x.d x.b ≤ bill21 x.d 0 := by
    simp only [bill21]
    split_ifs <;> omega
  have b := bounded h
  dsimp only [ceiling] at b ⊢
  omega

variable {G : SimpleGraph (Fin 173)} {k : ℕ}
noncomputable section

def atRoot (G : SimpleGraph (Fin 173)) (x : Fin 173) : State :=
  ⟨(cutRow G x).q,(cutRow G x).d,exc (J G),(full G).card⟩

theorem honest (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (root : base179 k ≤ exc (J G)) (len : 20+k ≤ supportSize G) :
    ∃ x, Possible (supportSize G) k (atRoot G x) ∧
      ∀ r : Region, r.matches (supportSize G) k (atRoot G x) →
        ∀ y ∈ activeSet G, r.allows (cutRow G y) := by
  have a : 0 < (activeSet G).card := lt_of_lt_of_le (by omega : 0 < 20+k) len
  obtain ⟨x,hx,high⟩ := exists_max_image (activeSet G) (fun y => (cutRow G y).q) (card_pos.mp a)
  let row := cutRow G x
  have ub : exc (J G) ≤ (supportSize G:ℤ)*((row.q:ℤ)-8) := by
    rw [← energy_root,energy_sum,root_live]
    have h (y) (hy : y ∈ activeSet G) :
        into (markedGraph G) (activeSet G) y - 8 ≤ (row.q:ℤ)-8 := by
      rw [into_card]
      exact sub_le_sub (Int.ofNat_le.mpr (high y hy)) le_rfl
    have b := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at b
    exact b
  have lo : 9 ≤ row.q := by
    by_contra! few
    have h := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (supportSize G))
      (by omega : (row.q:ℤ)-8 ≤ 0)
    unfold base179 at root
    omega
  have valid := validRow179 h4 cap x
  have le : row.q ≤ row.d := valid.2.2.2.1.trans (Nat.le_add_right ..)
  refine ⟨x,⟨lo,le,valid.2.1,?_,root,ub,?_,?_,?_⟩,?_⟩
  · change (full G).card ≤ 173; simpa only [Fintype.card_fin] using card_le_univ (full G)
  · dsimp only [atRoot,exc]
    rw [twice_eq_edges]
    omega
  · intro p hp sz b
    apply weaken (x:=row)
    have : supportSize G+p ≤ 20+row.q := b
    exact small_bound h4 cap hx hp sz (this.trans (Nat.le_add_right ..))
  · intro p hp lp eq
    exact (equal_bound h4 cap hx hp lp high lo eq).imp_left (weaken (x:=row))
  · rintro r ⟨bind,kl,q,b,_⟩ y hy
    refine ⟨(high y hy).trans q,b.trans (room h4 cap hy),?_⟩
    rcases bind with h|h <;> rw [h]
    · simp only [localLimit,true_or,if_true]
      have sn : supportSize G ≤ 173 := by
        change (activeSet G).card ≤ 173
        simpa only [Fintype.card_fin] using card_le_univ (activeSet G)
      unfold base179; omega
    exact le_trans (show base179 r.k ≤ base179 k by unfold base179;omega) (row_limit h4 cap len root hy)

#print axioms honest
end
end Erdos151.Cap21.Nested
