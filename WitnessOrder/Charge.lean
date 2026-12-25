import WitnessOrder.Extension

/-!
Charge each private group for all but its first contact at an exterior
vertex. Joint upper bounds and individual lower bounds use the same sets.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y P : Finset (Fin n)} {h : ℕ}

def charge (G : SimpleGraph (Fin n)) (W P : Finset (Fin n)) :=
  ∑ u ∈ W, (degIn G P u - 1)

variable {p : Fin n → Finset (Fin n)}

theorem Family.at_vertex (T : Family G A W p h) (k : G.CliqueFree 4) (u : Fin n) :
    degIn G W u + ∑ x ∈ A, (degIn G (p x) u - 1) ≤ h := by
  let K := A.filter fun x => 0 < degIn G (p x) u
  have sub : K ⊆ A := filter_subset _ _
  have sep : Disjoint W (K.biUnion p) :=
    (disjoint_biUnion_right ..).mpr fun i hi => T.sep i (sub hi)
  have pw : (K : Set (Fin n)).PairwiseDisjoint fun x => (p x).filter (G.Adj u) :=
    fun i hi j hj ne => disjoint_filter_filter (T.pw (sub hi) (sub hj) ne)
  have price := link_cap k (T.extend K sub) u
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter sep),
    filter_biUnion,card_biUnion pw] at price
  change degIn G W u + ∑ x ∈ K, degIn G (p x) u ≤ h + K.card at price
  have eq : ∑ x ∈ K, degIn G (p x) u =
      (∑ x ∈ A, (degIn G (p x) u - 1)) + K.card := by
    unfold K
    rw [sum_filter,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs <;> omega
  omega

theorem Family.total (T : Family G A W p h) (k : G.CliqueFree 4) :
    mass G W + ↑(∑ x ∈ A, charge G W (p x)) ≤ (W.card * h : ℕ) := by
  have t := sum_le_sum (fun u (_ : u ∈ W) => T.at_vertex k u)
  rw [sum_add_distrib,sum_comm (s := W) (t := A),sum_const,smul_eq_mul] at t
  have eq : mass G W = ↑(∑ u ∈ W, degIn G W u) := by simp [mass,valence]
  rw [eq,← Nat.cast_add]
  exact_mod_cast t

/-- At most a small safe set can avoid every vertex of a private group. -/
theorem Family.avoiders (T : Family G A W p h) (hx : x ∈ A) :
    CapOn G (blank G (p x) W) (h+1-(p x).card) := by
  intro S sub good
  have inc : S ⊆ W := sub.trans (filter_subset _ _)
  have all : Safe G (S ∪ p x) := by
    apply safe_union_of_anticomplete good (safe_of_independent (T.ind x hx))
    intro i hi u hu e
    have pos : 0 < degIn G (p x) i := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
    exact pos.ne (mem_filter.mp (sub hi)).2.symm
  have b := T.more hx _ (union_subset_union inc (Subset.refl _)) all
  rw [card_union_of_disjoint ((T.sep x hx).mono_left inc)] at b
  omega

/-- If the only contact of a group is v, we may keep every other
member of the group. The fibre itself is safe, as a subset of a link. -/
theorem Family.one_cost (T : Family G A W p h) (k : G.CliqueFree 4) (hx : x ∈ A)
    (hv : v ∈ p x) : (fibre G (p x) W v).card ≤ h + 2 - (p x).card := by
  let U := fibre G (p x) W v
  have inc : U ⊆ W := fun _ a => (fibre_mem a).1
  have good : Safe G U :=
    safe_link (x := v) k (fun _ a => (mem_neighborFinset _ _ _).mpr (fibre_mem a).2.2)
  have out : (p x).erase v ⊆ p x := erase_subset ..
  have all : Safe G (U ∪ (p x).erase v) := by
    apply safe_union_of_anticomplete good (safe_shrink (safe_of_independent (T.ind x hx)) out)
    intro i hi u hu e
    exact (mem_erase.mp hu).1 (fibre_unique hi hv (out hu) e.symm).symm
  have b := T.more hx _ (union_subset_union inc out) all
  rw [card_union_of_disjoint ((T.sep x hx).mono inc out),card_erase_of_mem hv] at b
  change U.card ≤ _
  omega

theorem cover_by_charge (G : SimpleGraph (Fin n)) (W P : Finset (Fin n)) :
    W.card ≤ charge G W P + (blank G P W).card + (single G P W).card := by
  rw [charge,blank,single,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ W, 1 := by simp
    _ ≤ _ := sum_le_sum fun u _ => by split_ifs <;> omega

theorem Family.volume (T : Family G A W p h) (k : G.CliqueFree 4) (hx : x ∈ A) :
    W.card ≤ charge G W (p x) + (blank G (p x) W).card +
      (p x).card * (h+2-(p x).card) := by
  have single := sum_le_sum fun v hv => T.one_cost k hx (v := v) hv
  rw [← single_count,sum_const,smul_eq_mul] at single
  exact (cover_by_charge ..).trans (Nat.add_le_add_left single _)

theorem Family.full (T : Family G A W p h) (k : G.CliqueFree 4) (hx : x ∈ A)
    (sat : (p x).card = h+1) :
    W.card ≤ charge G W (p x) + (h+1) := by
  have b := SafeDensity.size k (T.avoiders hx)
  have v := T.volume k hx
  rw [sat] at b v
  simp only [Nat.sub_self,zero_mul] at b
  rw [show h + 2 - (h + 1) = 1 by omega,mul_one] at v
  omega

theorem Family.almost (T : Family G A W p h) (k : G.CliqueFree 4) (hx : x ∈ A)
    (sat : (p x).card = h) :
    W.card ≤ charge G W (p x) + 2 + 2 * h := by
  have b := SafeDensity.size k (T.avoiders hx)
  have v := T.volume k hx
  rw [sat] at b v
  rw [show h + 1 - h = 1 by omega] at b
  rw [show h + 2 - h = 2 by omega] at v
  omega

theorem Family.easy (T : Family G A W p h) :
    credit A p ≤ A.card * max 2 (h+1) := by
  have price := sum_le_sum (fun x hx => max_le_max (Nat.le_refl 2) (T.size (x := x) hx))
  rw [sum_const,smul_eq_mul] at price
  exact price

theorem Family.scaled (T : Family G A W p h) (k : G.CliqueFree 4) (enough : 2 ≤ h) :
    (W.card - (h+1)) * credit A p ≤
    A.card * ((W.card - (h+1)) * h) + ∑ x ∈ A, charge G W (p x) := by
  let a := W.card - (h+1)
  have price (x) (hx : x ∈ A) :
      a * max 2 (p x).card ≤ a * h + charge G W (p x) := by
    have size := T.size hx
    by_cases sat : (p x).card = h+1
    · rw [sat,max_eq_right (by omega),Nat.mul_succ]
      have := T.full k hx sat
      dsimp [a]
      omega
    exact (Nat.mul_le_mul_left a (show max 2 (p x).card ≤ h by omega)).trans
      (Nat.le_add_right ..)
  have := sum_le_sum price
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at this
  exact this

theorem Family.four (T : Family G A W p 4) (k : G.CliqueFree 4) (big : 12 ≤ W.card) :
    2 * credit A p ≤ A.card * 6 + ∑ x ∈ A, charge G W (p x) := by
  have price (x) (hx : x ∈ A) :
      2 * max 2 (p x).card ≤ 6 + charge G W (p x) := by
    have := T.size hx
    have := T.full k hx
    have := T.almost k hx
    omega
  have := sum_le_sum price
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at this
  exact this

end
end Erdos151.GeneralLower.Order27
