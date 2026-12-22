import Mathlib.Algebra.Order.BigOperators.Group.Finset
import order67_lean.master.OmitConflict
import order67_lean.comparisonfloors.Core

/-! A quarter of the candidate edges can be selected without conflict.
For up to 44 candidates we transfer the graph of conflicts to a subset
of the 67 vertices and use the proved Ramsey comparisons. At larger
orders the incidence budget forces a vertex of degree at most three. -/
namespace Erdos151.Order67.Master.Omit
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The first seven order limits suffice up to order 28. Only the
order-29 comparison uses the stronger incidence budget. -/
private theorem quarter_small {F : Host} {P : Set67} (tf : TF F)
    (small : count P ≤ 44)
    (base : mass F P P + 2 * (count P : Int) ≤ 268)
    (mid : 29 = count P → mass F P P + 2 * (count P : Int) ≤ 250)
    (bad : ∀ U, (∀ i, U i → P i) → Independent F U → 4 * count U < count P) :
    False := by
  have cap (k : Nat) (hi : count P ≤ 4 * (k + 1)) : Bound F P k := by
    intro U sub ind
    have := bad U sub ind
    omega
  have pos := bad (fun _ => False) (fun _ h => h.elim) (fun _ _ h => h.elim)
  have lift (k n : Nat) (lim : Limit k n) (lt : n < count P) : 4*(k+1) < count P := by
    by_contra! h
    exact (Nat.not_le_of_lt lt) (lim F tf P (cap k h))
  have a := lift 0 0 (fun G _ => two G) (by omega)
  have b := lift 1 2 limitCore1 (by omega)
  have c := lift 2 5 limitCore2 (by omega)
  have d := lift 3 8 limitCore3 (by omega)
  have e := lift 4 13 limitCore4 (by omega)
  have f := lift 5 17 limitCore5 (by omega)
  have g := lift 6 23 limitCore6 (by omega)
  have gt : 29 < count P := by
    by_contra! h
    have eq : count P = 29 := by omega
    have lo := validCore7 29 F tf P (cap 7 (by omega)) eq
    change 2 * (97 : Int) ≤ mass F P P at lo
    have := mid eq.symm
    omega
  have h := lift 7 29 limitCore7 gt
  have skip (k : Nat) (r : List Nat) (v : Valid k r) (lt : 4*k < count P)
      (check : (List.range 4).all (fun i =>
        decide (134 < val r (4*k+1+i) + (4*k+1+i))) = true) :
      4*(k+1) < count P := by
    by_contra! hi
    have low := v _ F tf P (cap k hi) rfl
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
    have bound := check (count P-(4*k+1)) (by omega)
    rw [show 4*k+1+(count P-(4*k+1)) = count P by omega] at bound
    omega
  have i := skip 8 core8 validCore8 h (by decide +kernel)
  have j := skip 9 core9 validCore9 i (by decide +kernel)
  have k := skip 10 core10 validCore10 j (by decide +kernel)
  omega

private theorem count_filter (P : Set67) [DecidablePred P] : count P = (Finset.univ.filter P).card := by
  let A := Finset.univ.filter P
  exact (count_eq_length A.toList A.nodup_toList (by simp [A])).trans A.length_toList

private theorem sum_inside (F : Host) (P : Set67) :
    mass F P P = ∑ i ∈ Finset.univ.filter P, (into F P i : Int) := by
  rw [Finset.sum_filter,mass,Exterior41.total,
    ← List.sum_toFinset _ (List.nodup_finRange 67),List.toFinset_finRange]
  rfl

variable {Q : Host} {S : Finset Edge}

private theorem quarter_embedded
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      conflict Q x y → conflict Q x z → ¬ conflict Q y z)
    (base : (∑ x ∈ S, (S.filter (conflict Q x)).card) + 2*S.card ≤ 268)
    (mid : 29 = S.card → (∑ x ∈ S, (S.filter (conflict Q x)).card) + 2*S.card ≤ 250)
    (small : S.card ≤ 44) :
    ∃ T : Finset Edge, T ⊆ S ∧ S.card ≤ 4*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ conflict Q x y := by
  obtain ⟨e⟩ : Nonempty (↥S ↪ V) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; omega)
  let g : V → Edge := Function.extend e Subtype.val (fun _ => (0,0))
  have inv (x : ↥S) : g (e x) = x.val := e.injective.extend_apply _ _ _
  let P : Set67 := Set.range e
  have mem (i : V) (hi : P i) : g i ∈ S := by
    obtain ⟨x,rfl⟩ := hi
    rw [inv]
    exact x.property
  have inj (i : V) (hi : P i) (j : V) (hj : P j) (eq : g i = g j) : i = j := by
    obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    rw [inv,inv] at eq
    exact congrArg e (Subtype.ext eq)
  have surj (x : Edge) (hx : x ∈ S) : ∃ i, ∃ _ : i ∈ Finset.univ.filter P, g i = x :=
    ⟨e ⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨x,hx⟩,rfl⟩⟩,inv _⟩
  have size : count P = S.card := by
    rw [count_filter]
    exact Finset.card_bij (fun i _ => g i)
      (fun i h => mem i (Finset.mem_filter.mp h).2)
      (fun i h j k => inj i (Finset.mem_filter.mp h).2 j (Finset.mem_filter.mp k).2) surj
  let F : Host :=
    ⟨fun i j => P i ∧ P j ∧ conflict Q (g i) (g j),
     fun h => ⟨h.2.1,h.1,conflict_symm h.2.2⟩,
     fun i h => conflict_irrefl Q (g i) h.2.2⟩
  have tf : TF F := by
    rintro i j k ⟨a,b,c⟩
    exact tri _ (mem i a.1) _ (mem j b.1) _ (mem k c.1)
      a.2.2 (conflict_symm c.2.2) b.2.2
  have deg (i : V) (hi : P i) : into F P i = (S.filter (conflict Q (g i))).card := by
    rw [into,count_filter]
    refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨_,h,r⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨mem j h,r.2.2⟩
    · exact fun j h k u =>
        inj j (Finset.mem_filter.mp h).2.1 k (Finset.mem_filter.mp u).2.1
    · intro x hx
      obtain ⟨u,t⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := surj x u
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
      exact ⟨j,Finset.mem_filter.mpr ⟨a,b,hi,b,t⟩,rfl⟩
  have wt : mass F P P = ((∑ x ∈ S, (S.filter (conflict Q x)).card : Nat) : Int) := by
    rw [sum_inside,Nat.cast_sum]
    exact Finset.sum_bij (fun i _ => g i) (fun i h => mem i (Finset.mem_filter.mp h).2)
      (fun i h j k => inj i (Finset.mem_filter.mp h).2 j (Finset.mem_filter.mp k).2)
      surj (fun i h => congrArg Nat.cast (deg i (Finset.mem_filter.mp h).2))
  by_contra bad
  refine quarter_small (P := P) tf (by omega) (by omega)
    (fun eq => by have := mid (by omega); omega) ?_
  intro U sub ind
  by_contra! gt
  apply bad
  let A := Finset.univ.filter U
  have good {i : V} (hi : i ∈ A) : U i := (Finset.mem_filter.mp hi).2
  refine ⟨A.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hx
    exact mem i (sub i (good h))
  · have injA : Set.InjOn g ↑A :=
      fun i hi j hj => inj i (sub i (good hi)) j (sub j (good hj))
    rw [Finset.card_image_of_injOn injA,← size]
    rw [count_filter U] at gt
    exact gt
  intro x hx y hy c
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp hy
  exact ind i j (good a) (good b) ⟨sub i (good a),sub j (good b),c⟩

/-- In a triangle-free conflict graph a budget of 134 for vertices
plus edges suffices, except at order 29 where we use 125. -/
theorem conflict_quarter_of_29
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      conflict Q x y → conflict Q x z → ¬ conflict Q y z)
    (base : (∑ x ∈ S, (S.filter (conflict Q x)).card) + 2*S.card ≤ 268)
    (mid : 29 = S.card → (∑ x ∈ S, (S.filter (conflict Q x)).card) + 2*S.card ≤ 250) :
    ∃ T : Finset Edge, T ⊆ S ∧ S.card ≤ 4*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ conflict Q x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 44
    · exact quarter_embedded tri base mid small
    have light : ∃ x ∈ S, (S.filter (conflict Q x)).card ≤ 3 := by
      by_contra! h
      have low : ∑ _x ∈ S, 4 ≤ ∑ x ∈ S, (S.filter (conflict Q x)).card :=
        Finset.sum_le_sum (fun x hx => h x hx)
      rw [Finset.sum_const] at low
      change S.card * 4 ≤ _ at low
      omega
    obtain ⟨x,hx,d⟩ := light
    let A := (S.erase x).filter (fun y => ¬ conflict Q x y)
    have sub : A ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have out : x ∉ A := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have strict := (Finset.ssubset_iff_of_subset sub).mpr ⟨x,hx,out⟩
    have rem : S.card ≤ A.card + 4 := by
      have size := Finset.card_filter_add_card_filter_not (s := S.erase x) (conflict Q x)
      rw [Finset.filter_erase,Finset.erase_eq_of_notMem
        (show x ∉ S.filter (conflict Q x) from fun h =>
          conflict_irrefl Q x (Finset.mem_filter.mp h).2),Finset.card_erase_of_mem hx] at size
      unfold A
      omega
    have dec : (∑ y ∈ A, (A.filter (conflict Q y)).card) ≤
        ∑ y ∈ S, (S.filter (conflict Q y)).card := by
      apply le_trans _ (Finset.sum_le_sum_of_subset sub)
      exact Finset.sum_le_sum fun y _ =>
        Finset.card_le_card (Finset.filter_subset_filter (conflict Q y) sub)
    have := Finset.card_lt_card strict
    obtain ⟨T,inc,big,ind⟩ := ih A strict
      (fun y hy z hz w hw => tri y (sub hy) z (sub hz) w (sub hw))
      (by omega) (by omega)
    have miss (y) (hy : y ∈ T) : ¬ conflict Q x y := (Finset.mem_filter.mp (inc hy)).2
    refine ⟨insert x T,Finset.insert_subset hx (inc.trans sub),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => out (inc h))]
      omega
    intro y hy z hz
    rcases Finset.mem_insert.mp hy with rfl|a <;> rcases Finset.mem_insert.mp hz with rfl|b
    · exact conflict_irrefl Q _
    · exact miss _ b
    · exact fun h => miss _ a (conflict_symm h)
    · exact ind _ a _ b

end Erdos151.Order67.Master.Omit
