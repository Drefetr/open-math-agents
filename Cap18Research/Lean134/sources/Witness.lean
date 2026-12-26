import Baseline

/-!
# Intrinsic witness floors, independent of the host cap

The six fields of WitnessInputs expose the older criticality, density and
pressure estimates used here. WitnessProject supplies these from the project.
Evenness, transport to 67 labels and the small-order argument are proved here.
The support-copy lemmas are adapted from GeneralWitnessRelabel.lean.
-/

namespace Erdos151.Cap18
open Finset Erdos151.GeneralLower Erdos151.GeneralContactEstimates
open scoped Classical

variable {n t : ℕ} {G Q : SimpleGraph (Fin n)}

/-- Structural facts from the existing development. No host cap or
assumption on the order of the ambient graph occurs in these fields. -/
class WitnessInputs : Prop where
  intrinsic : ∀ {n} {G Q : SimpleGraph (Fin n)}, G.CliqueFree 4 → Witness G Q →
    19 ≤ order Q
  degree : ∀ {n} {G Q : SimpleGraph (Fin n)}, G.CliqueFree 4 → Witness G Q →
    ∀ x, Q.degree x + 10 ≤ order Q
  large : ∀ {n} {G Q : SimpleGraph (Fin n)}, G.CliqueFree 4 → Witness G Q →
    27 ≤ order Q → 16 ≤ exc Q
  small : ∀ {n} {Q : SimpleGraph (Fin n)}, Q.CliqueFree 4 → Minimal Q →
    (∀ i, Q.degree i ≤ 15) → 0 < order Q → order Q ≤ 27 →
    2 * (order Q : ℤ) < 3 * exc Q
  sharp : ∀ {R : SimpleGraph (Fin 67)}, R.CliqueFree 4 → Minimal R →
    (∀ x y, R.Adj x y → R.degree x ≤ 11) →
    R.edgeFinset.card ≤ 87 →
    24 * (order R : ℤ) ≤ 26 * exc R ∨ 69 * (order R : ℤ) + 40 ≤ 77 * exc R
  pressure : ∀ {R : SimpleGraph (Fin 67)}, R.CliqueFree 4 → Minimal R →
    exc R ≤ 14 → ∃ slack score : Fin 67 → ℤ,
    (∀ v, 0 ≤ slack v) ∧
    (∑ v, slack v) ≤ 1524 * exc R - 760 * (order R : ℤ) ∧
    (∀ v w, R.Adj v w → slack v = 488 + 1680 * ((graphDegree R v : ℤ) - 8) - score v) ∧
    (∀ v w, R.Adj v w → 11 ≤ graphDegree R v →
      score v ≤ max 484 (52 * ((graphDegree R v : ℤ) - 4)) * (graphDegree R v : ℤ))

namespace WitnessCopy

theorem degree_eq (Q : SimpleGraph (Fin n)) (v : Fin n) : graphDegree Q v = Q.degree v := by
  rw [← Q.card_neighborFinset_eq_degree, Q.neighborFinset_eq_filter]
  rfl

theorem mass_size (Q : SimpleGraph (Fin n)) : twice Q = 2 * (Q.edgeFinset.card : ℤ) := by
  unfold twice
  simp_rw [degree_eq]
  exact_mod_cast Q.sum_degrees_eq_twice_card_edges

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
  simp [degree_eq,zero]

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


theorem Labels.free (l : Labels Q R) (k : Q.CliqueFree 4) : R.CliqueFree 4 := by
  intro S h
  apply k (S.image l.b)
  constructor
  · intro v hv w hw ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact l.down (h.isClique hi hj (fun e => ne (congrArg _ e)))
  · refine (card_image_of_injOn ?_).trans h.card_eq
    intro i hi j hj eq
    by_contra ne
    exact (l.down (h.isClique hi hj ne)).ne eq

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


end WitnessCopy

/-- At excess at most 14 a supported sixteen is incompatible with the
pressure budget on a witness of order 26. -/
theorem no_sixteen_at_26 [WitnessInputs] (k : Q.CliqueFree 4) (m : Minimal Q)
    (size : order Q = 26) (small : exc Q ≤ 14) (v : Fin n) (d : Q.degree v = 16) :
    False := by
  obtain ⟨R,⟨l⟩⟩ := WitnessCopy.exists_copy (t := 67) Q (by omega) (by omega)
  obtain ⟨w,e⟩ := (Q.degree_pos_iff_mem_support v).mp (by omega)
  have dv : graphDegree R (l.f v) = 16 := by rw [← l.degrees e,WitnessCopy.degree_eq,d]
  rw [l.order_eq] at size
  rw [l.exc_eq] at small
  obtain ⟨slack,score,pos,budget,formula,price⟩ :=
    WitnessInputs.pressure (l.free k) (l.minimal m) small
  have paid := formula _ _ (l.up e)
  have rate := price _ _ (l.up e) (by omega)
  rw [dv] at paid rate
  have point := single_le_sum (f := slack) (fun y _ => pos y) (mem_univ (l.f v))
  have high : 3944 ≤ slack (l.f v) := by norm_num at paid rate; omega
  have low : (∑ y, slack y) ≤ 1576 := by omega
  omega

/-- The witness order and excess required by the adaptive walk. -/
theorem intrinsic16 [WitnessInputs] (h4 : G.CliqueFree 4) (w : Witness G Q) :
    19 ≤ order Q ∧ 16 ≤ exc Q := by
  have sz := WitnessInputs.intrinsic h4 w
  refine ⟨sz,?_⟩
  by_cases big : 27 ≤ order Q
  · exact WitnessInputs.large h4 w big
  by_contra low
  have even : exc Q = 2 * (Q.edgeFinset.card : ℤ) - 8 * (order Q : ℤ) := by
    rw [exc,WitnessCopy.mass_size]
  have small : exc Q ≤ 14 := by omega
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  by_cases tiny : order Q ≤ 20
  · obtain ⟨R,⟨l⟩⟩ := WitnessCopy.exists_copy (t := 67) Q (by omega) (by omega)
    have top (x y) (e : R.Adj x y) : R.degree x ≤ 11 := by
      have deg := l.degrees (l.down e)
      rw [l.right e,WitnessCopy.degree_eq,WitnessCopy.degree_eq] at deg
      have := WitnessInputs.degree h4 w (l.b x)
      omega
    have edges : R.edgeFinset.card ≤ 87 := by
      have eq := l.exc_eq.symm
      rw [exc, WitnessCopy.mass_size, ← l.order_eq] at eq
      omega
    have price := WitnessInputs.sharp (l.free free) (l.minimal w.2) top edges
    rw [← l.order_eq,← l.exc_eq] at price
    omega
  have top (v) : Q.degree v ≤ 15 := by
    have := WitnessInputs.degree h4 w v
    by_contra hi
    exact no_sixteen_at_26 free w.2 (by omega) small v (by omega)
  have := WitnessInputs.small free w.2 top (by omega) (by omega)
  omega

#print axioms intrinsic16

end Erdos151.Cap18
