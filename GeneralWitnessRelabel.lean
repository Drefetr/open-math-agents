import GeneralCap14Intrinsic

/-!
# Padding a small critical graph

The label set of a critical graph can have arbitrarily many isolates.
For the excess-sixteen problem the existing weak rank inequality bounds
the *support* of a possible counterexample by 48. We move only those
vertices to another label set, preserving minimality and the exact excess.
-/
namespace Erdos151.GeneralLower
open Erdos151.General Erdos151.GeneralContactEstimates Finset
open scoped Classical

variable {n t : ℕ} {Q : SimpleGraph (Fin n)}

/-- No edge of a minimal noncolourable graph is bare, even when viewed
as a host on its own. -/
theorem self_witness_of_minimal (m : Minimal Q) : Witness Q Q := by
  refine ⟨?_,m⟩
  intro x y xy
  obtain ⟨a,_,_,xa,ya,_⟩ := (minimal_iff_orderMinimal.mp m).two_triangles xy
  exact ⟨xy,a,Q.adj_symm xa,Q.adj_symm ya⟩

namespace Relabel

theorem support_size (Q : SimpleGraph (Fin n)) : order Q = (Order67.G11Core.active Q).card := by
  unfold order gcount graphSupport Order67.G11Core.active
  congr 1
  ext v
  simp [Q.degree_pos_iff_mem_support, Q.mem_support]

theorem mass_size (Q : SimpleGraph (Fin n)) : twice Q = 2 * (Q.edgeFinset.card : ℤ) := by
  unfold twice
  simp_rw [PaidDeletion.DirectBand.degree_eq]
  exact_mod_cast Q.sum_degrees_eq_twice_card_edges

theorem room (k : Q.CliqueFree 4) (m : Minimal Q) (low : exc Q < 16) : order Q ≤ 48 := by
  let S := Order67.G11Core.active Q
  have crit := PaidDeletion.DirectBand.critical_of_witness k (self_witness_of_minimal m)
  have degreeSum : ∑ v ∈ S, Q.degree v ≤ 2 * Q.edgeFinset.card := by
    rw [← Q.sum_degrees_eq_twice_card_edges]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have price : 2 * Q.edgeFinset.card ≤ 8 * S.card + 14 := by
    unfold exc at low
    rw [mass_size,support_size] at low
    unfold S
    omega
  have top (v) (hv : v ∈ S) : Q.degree v ≤ 40 := by
    have h : ∑ _ ∈ S.erase v, 8 ≤ ∑ u ∈ S.erase v, Q.degree u :=
      sum_le_sum fun u hu => crit.positive u (mem_of_mem_erase hu)
    rw [sum_const, smul_eq_mul] at h
    rw [← add_sum_erase S _ hv] at degreeSum
    have := card_erase_add_one hv
    omega
  have := crit.excess_density top
  rw [support_size]
  unfold S at price
  omega

/-- A pair of edge-preserving maps inverse on the two supports. -/
structure Labels (Q : SimpleGraph (Fin n)) (R : SimpleGraph (Fin t)) where
  f : Fin n → Fin t
  b : Fin t → Fin n
  up : ∀ ⦃x y⦄, Q.Adj x y → R.Adj (f x) (f y)
  down : ∀ ⦃i j⦄, R.Adj i j → Q.Adj (b i) (b j)
  left : ∀ ⦃x y⦄, Q.Adj x y → b (f x) = x
  right : ∀ ⦃i j⦄, R.Adj i j → f (b i) = i

variable {R : SimpleGraph (Fin t)}

theorem Labels.minimal (l : Labels Q R) (m : Minimal Q) : Minimal R := by
  constructor
  · rintro ⟨c,hc⟩
    exact m.1 ⟨fun x y => c (l.f x) (l.f y),fun _ _ => hc.1 _ _,
      fun _ _ _ e h g => hc.2 _ _ _ (l.up e) (l.up h) (l.up g)⟩
  intro J sub strict
  let P := Q ⊓ J.comap l.f
  have proper : ¬ ∀ ⦃x y⦄, Q.Adj x y → P.Adj x y := by
    intro allQ
    apply strict
    intro i j ij
    have h : J.Adj (l.f (l.b i)) (l.f (l.b j)) := (allQ (l.down ij)).2
    rwa [l.right ij,l.right ij.symm] at h
  obtain ⟨c,hc⟩ := m.2 P (fun _ _ h => h.1) proper
  have back {i j} (ij : J.Adj i j) : P.Adj (l.b i) (l.b j) := by
    refine ⟨l.down (sub ij),?_⟩
    change J.Adj (l.f (l.b i)) (l.f (l.b j))
    rwa [l.right (sub ij),l.right (sub ij.symm)]
  exact ⟨fun i j => c (l.b i) (l.b j),fun _ _ => hc.1 _ _,
    fun _ _ _ e h g => hc.2 _ _ _ (back e) (back h) (back g)⟩

theorem mem_set {P : Fin n → Prop} {x : Fin n} : x ∈ graphSupport P ↔ P x := by
  simp [graphSupport]

theorem Labels.order_eq (l : Labels Q R) : order Q = order R := by
  unfold order gcount
  apply card_bij' (fun x _ => l.f x) (fun i _ => l.b i)
  · intro x hx
    obtain ⟨y,xy⟩ := mem_set.mp hx
    exact mem_set.mpr ⟨_,l.up xy⟩
  · intro i hi
    obtain ⟨j,ij⟩ := mem_set.mp hi
    exact mem_set.mpr ⟨_,l.down ij⟩
  · intro x hx
    obtain ⟨y,xy⟩ := mem_set.mp hx
    exact l.left xy
  · intro i hi
    obtain ⟨j,ij⟩ := mem_set.mp hi
    exact l.right ij


theorem Labels.degrees (l : Labels Q R) {x y} (xy : Q.Adj x y) :
    graphDegree Q x = graphDegree R (l.f x) := by
  unfold graphDegree
  apply card_bij' (fun u _ => l.f u) (fun i _ => l.b i)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,l.up (mem_filter.mp h).2⟩
  · intro i h
    have e := l.down (mem_filter.mp h).2
    rw [l.left xy] at e
    exact mem_filter.mpr ⟨mem_univ _,e⟩
  · exact fun _ h => l.left (mem_filter.mp h).2.symm
  · exact fun _ h => l.right (mem_filter.mp h).2.symm

private theorem supported_mass (Q : SimpleGraph (Fin n)) :
    twice Q = ∑ v ∈ graphSupport (fun x => ∃ y, Q.Adj x y), (graphDegree Q v : ℤ) := by
  refine (sum_subset (subset_univ _) ?_).symm
  intro u _ off
  have zero : Q.degree u = 0 := Nat.eq_zero_of_not_pos
    (fun h => off (mem_set.mpr ((Q.degree_pos_iff_mem_support u).mp h)))
  simp [PaidDeletion.DirectBand.degree_eq,zero]

theorem Labels.exc_eq (l : Labels Q R) : exc Q = exc R := by
  unfold exc
  rw [l.order_eq,supported_mass,supported_mass]
  congr 1
  apply sum_bij' (fun x _ => l.f x) (fun i _ => l.b i)
  · intro x hx
    obtain ⟨y,xy⟩ := mem_set.mp hx
    exact mem_set.mpr ⟨_,l.up xy⟩
  · intro i hi
    obtain ⟨j,ij⟩ := mem_set.mp hi
    exact mem_set.mpr ⟨_,l.down ij⟩
  · intro x hx
    obtain ⟨y,xy⟩ := mem_set.mp hx
    exact l.left xy
  · intro i hi
    obtain ⟨j,ij⟩ := mem_set.mp hi
    exact l.right ij
  · intro x hx
    obtain ⟨y,xy⟩ := mem_set.mp hx
    exact congrArg Int.ofNat (l.degrees xy)

theorem Labels.free (l : Labels Q R) (k : Q.CliqueFree 4) :
    Order67.Reduction.K4Free (toOrderGraph R) := by
  intro v x y z vx vy vz tri
  exact graphCliqueFour_false k (l.down vx) (l.down vy) (l.down vz)
    (l.down tri.1) (l.down tri.2.1) (l.down tri.2.2)

/-- Pick fresh labels for all the supported vertices. Extra labels in
the codomain stay isolated. No arbitrary choice has to be injective
on the original isolates. -/
theorem exists_copy (Q : SimpleGraph (Fin n)) (pos : 0 < order Q) (size : order Q ≤ t) :
    ∃ R : SimpleGraph (Fin t), Nonempty (Labels Q R) := by
  let S := graphSupport fun x => ∃ y, Q.Adj x y
  have sz : S.card = order Q := rfl
  have live : S.Nonempty := card_pos.mp (sz.symm ▸ pos)
  let inst : Nonempty S := live.to_subtype
  let e : S ↪ Fin t := (Fintype.equivFin S).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Fintype.card_coe,sz] using size))
  let f := fun x => e (if h : x ∈ S then ⟨x,h⟩ else Classical.arbitrary S)
  let b := fun i => (Function.invFun e i).val
  have left {x y} (xy : Q.Adj x y) : b (f x) = x := by
    have h : x ∈ S := mem_set.mpr ⟨y,xy⟩
    unfold b f
    rw [dif_pos h,Function.leftInverse_invFun e.injective]
  let R : SimpleGraph (Fin t) :=
    { Adj := fun i j => Q.Adj (b i) (b j) ∧ f (b i) = i ∧ f (b j) = j
      symm.symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
      loopless.irrefl := fun _ h => Q.irrefl h.1 }
  refine ⟨R,⟨⟨f,b,?_,fun _ _ h => h.1,fun _ _ h => left h,fun _ _ h => h.2.1⟩⟩⟩
  intro x y xy
  change Q.Adj (b (f x)) (b (f y)) ∧ f (b (f x)) = f x ∧ f (b (f y)) = f y
  rw [left xy,left xy.symm]
  exact ⟨xy,rfl,rfl⟩

end Relabel
end Erdos151.GeneralLower
