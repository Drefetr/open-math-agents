import Order67G11TriangleTwelveWalk

/-! A tight root leaves a 48-vertex child. Order 58 is then impossible.
At order 57 all degrees are eight or nine, and each neighbour of a tight
root attains its own bound. -/
namespace Erdos151.Order67.G11.TriangleTwelve
open Finset SimpleGraph TriangleSeven
open scoped Classical

variable {n s q E : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

theorem impossible58 (R : Row G W 12 58 251) : False := by
  have total := penalty_total R 6 52 (fun z hz => (cases58 R hz).1)
  have tot : (∑ x ∈ W, penalty 6 52 G W x) = 4 := by omega
  have local' (z) (hz : z ∈ W) : weight G W z + 20 ≤ 11*dg G W z := by
    apply (cases58 R hz).2.1
    rw [← tot]; exact single_le_sum (f:=penalty 6 52 G W) (fun _ _ => Nat.zero_le _) hz
  have many := sum_le_sum (s:=W) (fun z hz => (cases58 R hz).2.2)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,R.size,tot,
    show (∑ v ∈ W, dg G W v) = 2*251 from R.sum] at many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (W.filter fun v => dg G W v = 9 ∧
    weight G W v = 79).card by omega)
  obtain ⟨xw,d,w⟩ := mem_filter.mp hx
  obtain ⟨e,re,eq⟩ := row_delete R xw
  change weight G W x + e = _ at eq
  rw [d,show e = 172 by omega] at re
  have p := (count_walks R xw re).1
  rw [d,w] at p
  have z := sum_le_sum (s:=nb G W x) (fun y hy => local' y (sub_nb hy))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,show (nb G W x).card = 9 from d,
    show (∑ y ∈ nb G W x, dg G W y) = 79 from w] at z
  omega

def Good (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : Fin n) :=
  dg G W x = 8 ∧ weight G W x = 67

theorem penalty17 (R : Row G W 12 57 239) : (∑ v ∈ W, penalty 7 59 G W v) = 17 := by
  have := penalty_total R 7 59 (fun z hz => (cases57 R hz).1)
  omega

theorem many_good (R : Row G W 12 57 239) : 18 ≤ (W.filter (Good G W)).card := by
  have h := sum_le_sum (s:=W) (fun z hz => (cases57 R hz).2.2.2)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,R.size,
    penalty17 R,show (∑ v ∈ W, dg G W v) = 2*239 from R.sum] at h
  rw [show W.filter (Good G W) = W.filter (fun v => dg G W v = 8 ∧ weight G W v = 67) by ext; simp [Good]]
  omega

theorem good_away (R : Row G W 12 57 239) (hy : y ∈ W) :
    ∃ x ∈ W, Good G W x ∧ y ∈ rest G W x := by
  by_contra! no
  have sub : W.filter (Good G W) ⊆ insert y (nb G W y) := by
    intro v hv
    obtain ⟨vw,p⟩ := mem_filter.mp hv
    by_cases vy : v=y
    · exact mem_insert.mpr (Or.inl vy)
    have a : G.Adj v y := Classical.byContradiction fun n =>
      no v vw p (mem_rest.mpr ⟨hy,Ne.symm vy,n⟩)
    exact mem_insert_of_mem (mem_nb.mpr ⟨vw,a.symm⟩)
  have h := (many_good R).trans ((card_le_card sub).trans (card_insert_le _ _))
  have b : (nb G W y).card ≤ 12 := row_degree R hy
  omega

theorem good_count (R : Row G W 12 57 239) (hx : x ∈ W) (p : Good G W x)
    (small : ∀ z ∈ nb G W x, dg G W z < 12) :
    (∀ y ∈ nb G W x, weight G W y + 13 = 10*dg G W y) ∧
    ∀ z ∈ rest G W x, (dg G W z = 8 ∧ dg G (nb G W x) z = 1) ∨ dg G W z = 9 := by
  obtain ⟨d,w⟩ := p
  obtain ⟨e,re,eq⟩ := row_delete R hx
  change weight G W x + e = _ at eq
  rw [d,show e = 172 by omega] at re
  obtain ⟨le,equal⟩ := count_walks R hx re
  rw [d,w] at le equal
  have bd (y) (hy : y ∈ nb G W x) := (cases57 R (sub_nb hy)).2.1 (small y hy)
  have z := sum_le_sum bd
  have ht := sum_eq_sum_iff_of_le bd
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,show (nb G W x).card = 8 from d,
    show (∑ y ∈ nb G W x, dg G W y) = 67 from w] at z ht
  exact ⟨ht.mp (by omega),equal (by omega)⟩

theorem below12 (R : Row G W 12 57 239) (hy : y ∈ W) : dg G W y < 12 := by
  by_contra! big
  have dy := le_antisymm (row_degree R hy) big
  obtain ⟨v,hv,p,away⟩ := good_away R hy
  have small (z) (hz : z ∈ nb G W v) : dg G W z < 12 := by
    have zw := sub_nb hz
    have ne : y ≠ z := fun h => (mem_rest.mp away).2.2 (h ▸ (mem_nb.mp hz).2)
    have h := sum_le_sum_of_subset_of_nonneg
      (f:=penalty 7 59 G W) (show ({y,z} : Finset _) ⊆ W by simp [insert_subset_iff,hy,zw])
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne,penalty17 R] at h
    by_contra! high
    have a := (cases57 R hy).2.2.1 dy
    have b := (cases57 R zw).2.2.1 (le_antisymm (row_degree R zw) high)
    omega
  have := (good_count R hv p small).2 y away
  omega

theorem degrees57 (R : Row G W 12 57 239) (hy : y ∈ W) : dg G W y = 8 ∨ dg G W y = 9 := by
  obtain ⟨v,hv,p,away⟩ := good_away R hy
  have := (good_count R hv p (fun _ hz => below12 R (sub_nb hz))).2 y away
  omega

#print axioms impossible58
#print axioms degrees57
end Erdos151.Order67.G11.TriangleTwelve
