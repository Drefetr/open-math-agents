import Order67G11TriangleTwelveBase

/-! Count two-step walks from a tight root. A common neighbour lost
at an outside vertex is measured by the change in its degree. -/
namespace Erdos151.Order67.G11.TriangleTwelve
open Finset SimpleGraph TriangleSeven
open scoped Classical

variable {n s q E : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}

theorem walks (G : SimpleGraph (Fin n)) (W A : Finset (Fin n)) :
    ∑ u ∈ A, weight G W u = ∑ z ∈ W, dg G A z * dg G W z := by
  simp only [weight,arcs,nb,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  conv_rhs => lhs;rw [dg_eq]
  rw [sum_mul]
  exact sum_congr rfl fun u _ => by rw [G.adj_comm];split <;> simp

theorem drops_outside (hx : x ∈ W) (hy : y ∈ rest G W x) :
    dg G W y = dg G (nb G W x) y + dg G (rest G W x) y := by
  have eq := dg_decompose (G:=G) (x:=y) (A:=insert x (nb G W x))
    (insert_subset hx sub_nb)
  have miss := (mem_rest.mp hy).2.2
  have nb' : nb G (insert x (nb G W x)) y = nb G (nb G W x) y := by
    ext z
    simp only [mem_nb,mem_insert]
    exact ⟨fun ⟨p,t⟩ => ⟨p.resolve_left (fun e => miss (e ▸ t.symm)),t⟩,
      fun ⟨p,t⟩ => ⟨Or.inr p,t⟩⟩
  unfold dg at eq
  rw [nb'] at eq
  exact eq

theorem count_walks (R : Row G W 12 q E) (hx : x ∈ W)
    (child : Row G (rest G W x) 11 48 172) :
    let D := dg G W x
    let S := weight G W x
    let T := ∑ y ∈ nb G W x, weight G W y
    8*S + 2*E + 9 + D*D ≤ 9*q + T + D ∧
    (8*S + 2*E + 9 + D*D = 9*q + T + D →
      ∀ z ∈ rest G W x, (dg G W z = 8 ∧ dg G (nb G W x) z = 1) ∨ dg G W z = 9) := by
  intro D S T
  let N := nb G W x
  let B := rest G W x
  have dx : dg G N x = D := by
    have same : nb G N x = N := by
      ext z
      exact mem_nb.trans ⟨And.left,fun h => ⟨h,(mem_nb.mp h).2⟩⟩
    rw [dg,same];rfl
  have zero (v) (hv : v ∈ N) : dg G N v = 0 := by
    by_contra! bad
    obtain ⟨a,ha,va⟩ := dg_pos.mp (Nat.pos_of_ne_zero bad)
    exact R.tri _ (is3Clique_triple_iff.mpr ⟨(mem_nb.mp hv).2,(mem_nb.mp ha).2,va⟩)
  have part (f : Fin n → Nat) :
      (∑ v ∈ B, f v) + (f x + ∑ v ∈ N, f v) = ∑ v ∈ W, f v := by
    have eq := sum_sdiff (f:=f) (show insert x N ⊆ W from insert_subset hx sub_nb)
    rw [sum_insert (show x ∉ N from fun h => (mem_nb.mp h).2.ne rfl)] at eq
    exact eq
  have da := part (dg G W)
  change (∑ v ∈ B, dg G W v) + (D + S) = arcs G W W at da
  rw [R.sum] at da
  have ma := part (dg G N)
  rw [dx,sum_eq_zero zero,add_zero] at ma
  change (∑ v ∈ B, dg G N v) + D = arcs G W N at ma
  rw [arcs_comm] at ma
  change (∑ v ∈ B, dg G N v) + D = S at ma
  have pa := part (fun v => dg G N v * dg G W v)
  rw [dx,sum_eq_zero (s:=N) (f:=fun v => dg G N v * dg G W v)
      (fun v hv => by rw [zero v hv,zero_mul]),add_zero,← walks] at pa
  change (∑ v ∈ B, dg G N v * dg G W v) + D*D = T at pa
  have size : B.card + 1 + D = q := (rest_size (G:=G) hx).trans R.size
  have step (z) (hz : z ∈ B) :
      9*dg G N z + dg G W z ≤ 9 + dg G N z * dg G W z ∧
      (9*dg G N z + dg G W z = 9 + dg G N z * dg G W z →
        (dg G W z = 8 ∧ dg G N z = 1) ∨ dg G W z = 9) := by
    have base := drops_outside hx hz
    have target := tight48 child hz
    have high := row_degree R (mem_rest.mp hz).1
    change dg G W z = dg G N z + dg G (rest G W x) z at base
    have low : 7 ≤ dg G W z := by omega
    interval_cases h : dg G W z <;> omega
  have total := sum_le_sum (s:=B) (fun z hz => (step z hz).1)
  have eq := sum_eq_sum_iff_of_le (s:=B) (fun z hz => (step z hz).1)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at total eq
  refine ⟨by omega,fun h z hz => (step z hz).2 (eq.mp (by omega) z hz)⟩

#print axioms count_walks
end Erdos151.Order67.G11.TriangleTwelve
