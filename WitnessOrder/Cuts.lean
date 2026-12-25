import WitnessOrder.Local

/-!
A link admitting no cut with at most one exceptional edge needs
two edges across any partition into at most four and at most
seven positions. The smaller side is genuinely bipartite.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

theorem proper_four (k : Q.CliqueFree 4) (inside : A ⊆ Q.neighborFinset x)
    (small : A.card ≤ 4) :
    ∃ f : Fin n → Bool, ∀ y ∈ A, ∀ z ∈ A, Q.Adj y z → f y ≠ f z := by
  by_cases high : ∃ v ∈ A, 2 ≤ degIn Q A v
  · obtain ⟨u,hu,high⟩ := high
    let S := A.filter (Q.Adj u)
    have sub : S ⊆ A := filter_subset _ _
    have right : (A \ S).card ≤ 2 := by
      have := card_sdiff_add_card_eq_card sub
      change 2 ≤ S.card at high
      omega
    refine ⟨fun y => decide (y ∈ S),?_⟩
    intro y hy z hz e eq
    have same := decide_eq_decide.mp eq
    by_cases mem : y ∈ S
    · exact tf_link k inside u y z hu hy hz
        ⟨(mem_filter.mp mem).2,e,(mem_filter.mp (same.mp mem)).2.symm⟩
    have off := mt same.mpr mem
    have un : u ∈ A \ S := mem_sdiff.mpr ⟨hu,fun h => Q.irrefl (mem_filter.mp h).2⟩
    have yn : y ∈ (A \ S).erase u :=
      mem_erase.mpr ⟨fun h => off (mem_filter.mpr ⟨hz,h ▸ e⟩),mem_sdiff.mpr ⟨hy,mem⟩⟩
    have zn : z ∈ (A \ S).erase u :=
      mem_erase.mpr ⟨fun h => mem (mem_filter.mpr ⟨hy,h ▸ e.symm⟩),mem_sdiff.mpr ⟨hz,off⟩⟩
    have count := card_erase_add_one un
    exact e.ne (card_le_one.mp (by omega : ((A \ S).erase u).card ≤ 1) _ yn _ zn)
  · have atMost (v) (h : v ∈ A) : (A.filter (Q.Adj v)).card ≤ 1 := by
      have a : ¬ 2 ≤ degIn Q A v := fun d => high ⟨_,h,d⟩
      unfold degIn at a
      omega
    let f := fun y => decide (∃ z ∈ A, Q.Adj y z ∧ y < z)
    have view (y) (hy : y ∈ A) (z) (hz : z ∈ A) (e : Q.Adj y z) : f y ↔ y < z := by
      simp only [f,decide_eq_true_eq]
      constructor
      · rintro ⟨u,hu,yu,lt⟩
        have eq := card_le_one.mp (atMost y hy) _ (mem_filter.mpr ⟨hu,yu⟩)
          _ (mem_filter.mpr ⟨hz,e⟩)
        rwa [eq] at lt
      · exact fun t => ⟨_,hz,e,t⟩
    refine ⟨f,fun y hy z hz e eq => ?_⟩
    have h := view y hy z hz e
    rw [eq,view z hz y hy e.symm] at h
    exact (lt_or_gt_of_ne e.ne).elim (fun t => (not_lt_of_ge t.le) (h.mpr t))
      (fun t => (not_lt_of_ge t.le) (h.mp t))

theorem Firm.exit_bound (hard : Firm Q H) (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (sub : A ⊆ H) (few : A.card ≤ 4) (rest : (H \ A).card ≤ 7) :
    2 ≤ cutMass Q A (H \ A) := by
  by_contra! small
  let B := H \ A
  obtain ⟨f,proper⟩ := proper_four k (sub.trans inside) few
  obtain ⟨g,one⟩ := Order67.WitnessCore.split_of_le_seven
    (tf_link k (show B ⊆ Q.neighborFinset x from sdiff_subset.trans inside))
    (by rw [degree_count]; exact rest)
  obtain ⟨p,ok,cross⟩ : ∃ p : Fin n → Bool,
      (∀ u ∈ A, ∀ v ∈ A, Q.Adj u v → p u ≠ p v) ∧
      (∀ u ∈ A, ∀ v ∈ B, Q.Adj u v → p u ≠ g v) := by
    let C := (A ×ˢ B).filter fun t => Q.Adj t.1 t.2
    rw [cutMass_card] at small
    have unique : C.card ≤ 1 := by unfold C B; omega
    by_cases clash : ∃ u ∈ A, ∃ v ∈ B, Q.Adj u v ∧ f u = g v
    · obtain ⟨i,hi,j,hj,e,eq⟩ := clash
      refine ⟨fun u => !(f u),?_,?_⟩
      · intro u hu v hv a
        exact fun h => proper u hu v hv a (by simpa using h)
      · intro u hu v hv a
        have mem (u) (hu : u ∈ A) (v) (hv : v ∈ B) (a : Q.Adj u v) : (u,v) ∈ C :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,a⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (card_le_one.mp unique _ (mem i hi j hj e) _ (mem u hu v hv a))
        simp [eq]
    · exact ⟨f,proper,fun _ hi _ hj e eq => clash ⟨_,hi,_,hj,e,eq⟩⟩
  let paint (i) := if i ∈ A then p i else g i
  have insideB (u v) (hu : u ∈ H) (hv : v ∈ H) (e : Q.Adj u v) (eq : paint u = paint v) :
      u ∈ B ∧ v ∈ B ∧ g u = g v := by
    by_cases a : u ∈ A <;> by_cases b : v ∈ A <;> simp only [paint,a,b,if_true,if_false] at eq
    · exact (ok _ a _ b e eq).elim
    · exact (cross _ a _ (mem_sdiff.mpr ⟨hv,b⟩) e eq).elim
    · exact (cross _ b _ (mem_sdiff.mpr ⟨hu,a⟩) e.symm eq.symm).elim
    · exact ⟨mem_sdiff.mpr ⟨hu,a⟩,mem_sdiff.mpr ⟨hv,b⟩,eq⟩
  apply hard
  refine ⟨paint,?_⟩
  intro i j u v hi hj e a hu hv r b
  obtain ⟨h1,h2,h3⟩ := insideB i j hi hj e a
  obtain ⟨h4,h5,h6⟩ := insideB u v hu hv r b
  exact one h1 h2 e h3 h4 h5 r h6

theorem exit_after (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (sub : A ⊆ H) (ha : v ∈ A) (few : A.card ≤ 5) (rest : (H \ A).card ≤ 7)
    (hard : Firm Q (H.erase v)) :
    2 + degIn Q (H \ A) v ≤ cutMass Q A (H \ A) := by
  have diff : H.erase v \ A.erase v = H \ A := by ext; simp; grind
  have hi := hard.exit_bound k ((erase_subset _ _).trans inside) (erase_subset_erase v sub)
    (by have := card_erase_add_one ha; omega) (by rwa [diff])
  rw [diff] at hi
  have eq : cutMass Q (A.erase v) (H \ A) + into Q (H \ A) v = cutMass Q A (H \ A) :=
    sum_erase_add _ _ ha
  rw [valence] at eq
  omega

end
end Erdos151.GeneralLower.Order27
