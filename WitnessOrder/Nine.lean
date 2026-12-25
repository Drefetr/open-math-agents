import WitnessOrder.Ten

/-!
# Removing one of nine positions

If deleting every position left a link with minimum degree two and
no cheap split, the odd order would force a position of degree at
least four. Colour its at most four nonneighbours properly. A vertex
seeing both colours yields a pair with no common neighbour among
these nonneighbours, which gives a cheap split after one deletion.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

private theorem mixed (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (hz : v ∈ H) (hard : Firm Q (H.erase v)) (small : B.card ≤ 4)
    (mem : ∀ i, i ∈ B ↔ i ∈ H ∧ i ≠ v ∧ ¬ Q.Adj v i) :
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ¬ Q.Adj i j ∧ ∀ u ∈ B, Q.Adj u i → ¬ Q.Adj u j := by
  have sub : B ⊆ H := fun _ h => ((mem _).mp h).1
  obtain ⟨f,ok⟩ := proper_four k (sub.trans inside) small
  let g := fun a => decide (∃ i ∈ B, Q.Adj a i ∧ f i = false)
  obtain ⟨a,ha,_,b,hb,e,eq⟩ : ∃ a ∈ H, Q.Adj v a ∧ ∃ b ∈ B, Q.Adj a b ∧ g a = f b := by
    by_contra no
    let c := fun a => if Q.Adj v a then g a else f a
    apply hard
    refine ⟨c,?_⟩
    intro i j _ _ hi hj ij same
    obtain ⟨ni,pi⟩ := mem_erase.mp hi
    obtain ⟨nj,pj⟩ := mem_erase.mp hj
    change Q.Adj i j at ij
    by_cases a : Q.Adj v i <;> by_cases b : Q.Adj v j <;> simp only [c,a,b,if_true,if_false] at same
    · exact (tf_link k inside v i j hz pi pj ⟨a,ij,b.symm⟩).elim
    · exact (no ⟨i,pi,a,j,(mem _).mpr ⟨pj,nj,b⟩,ij,same⟩).elim
    · exact (no ⟨j,pj,b,i,(mem _).mpr ⟨pi,ni,a⟩,ij.symm,same.symm⟩).elim
    · exact (ok _ ((mem _).mpr ⟨pi,ni,a⟩) _ ((mem _).mpr ⟨pj,nj,b⟩) ij same).elim
  have yes : f b = true := by
    cases h : f b
    · have q : g a = true := decide_eq_true ⟨_,hb,e,h⟩
      rw [eq,h] at q
      contradiction
    · rfl
  obtain ⟨i,hi,ai,zero⟩ := of_decide_eq_true (show g a = true from eq.trans yes)
  have diff : f i ≠ f b := by simp [zero,yes]
  refine ⟨i,hi,b,hb,fun h => diff (congrArg f h),fun ib =>
    tf_link k inside _ _ _ ha (sub hi) (sub hb) ⟨ai,ib,e.symm⟩,?_⟩
  intro u hu ui ub
  have l := ok _ hu _ hi ui
  have r := ok _ hu _ hb ub
  cases h : f u <;> simp [h,zero,yes] at l r

private theorem thin {i j : Fin n} (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (hz : v ∈ H) (small : B.card ≤ 4)
    (mem : ∀ a, a ∈ B ↔ a ∈ H ∧ a ≠ v ∧ ¬ Q.Adj v a)
    (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) (miss : ¬ Q.Adj i j)
    (apart : ∀ u ∈ B, Q.Adj u i → ¬ Q.Adj u j) :
    ∃ a ∈ H, ¬ Firm Q (H.erase a) := by
  let D := (B.erase i).erase j
  have d : D.card ≤ 2 := by
    have h := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ B.erase i)
    have := card_erase_add_one hi
    unfold D
    omega
  obtain ⟨a,ha,few⟩ : ∃ a ∈ H, (D.erase a).card ≤ 1 := by
    by_cases ok : D.Nonempty
    · obtain ⟨u,hu⟩ := ok
      have uB := (mem_erase.mp (mem_erase.mp hu).2).2
      exact ⟨u,((mem u).mp uB).1,by have := card_erase_add_one hu; omega⟩
    · exact ⟨v,hz,by simp [not_nonempty_iff_eq_empty.mp ok]⟩
  have other (y z) (hy : y ∈ B) (hz : z ∈ B) (ya : y ≠ a) (za : z ≠ a) (e : Q.Adj y z) :
      (y ∈ D.erase a ∧ (z = i ∨ z = j)) ∨ (z ∈ D.erase a ∧ (y = i ∨ y = j)) := by
    have unique := card_le_one.mp few
    have no : ¬ (y ∈ D.erase a ∧ z ∈ D.erase a) := fun h => e.ne (unique _ h.1 _ h.2)
    have cross : ¬ (y = i ∨ y = j) ∨ ¬ (z = i ∨ z = j) := by
      by_contra! h
      rcases h with ⟨rfl|rfl,rfl|rfl⟩
      · exact Q.irrefl e
      · exact miss e
      · exact miss e.symm
      · exact Q.irrefl e
    simp only [D,mem_erase] at no ⊢
    grind
  have one (y z s t) (hy : y ∈ D.erase a) (hs : s ∈ D.erase a)
      (hz : z = i ∨ z = j) (ht : t = i ∨ t = j) (e : Q.Adj y z) (b : Q.Adj s t) :
      y = s ∧ z = t := by
    have eq := card_le_one.mp few _ hy _ hs
    subst s
    have yB := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy).2).2).2
    rcases hz with rfl|rfl <;> rcases ht with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (apart _ yB e b).elim
    · exact (apart _ yB b e).elim
    · exact ⟨rfl,rfl⟩
  let c := fun y => decide (Q.Adj v y)
  have mono (y z) (hy : y ∈ H.erase a) (hz : z ∈ H.erase a)
      (e : Q.Adj y z) (eq : c y = c z) := by
    obtain ⟨ya,ym⟩ := mem_erase.mp hy
    obtain ⟨za,zm⟩ := mem_erase.mp hz
    have same := decide_eq_decide.mp eq
    have off : ¬ Q.Adj v y :=
      fun h => tf_link k inside v y z ‹v ∈ H› ym zm ⟨h,e,(same.mp h).symm⟩
    have also := mt same.mpr off
    exact other y z ((mem _).mpr ⟨ym,fun h => also (h ▸ e),off⟩)
      ((mem _).mpr ⟨zm,fun h => off (h ▸ e.symm),also⟩) ya za e
  refine ⟨a,ha,fun hard => hard ⟨c,?_⟩⟩
  intro y z s t hy hz e eq hs ht b w
  change Q.Adj y z at e
  change Q.Adj s t at b
  rcases mono y z hy hz e eq with ⟨p,q⟩|⟨p,q⟩ <;>
    rcases mono s t hs ht b w with ⟨r,l⟩|⟨r,l⟩
  · exact .inl (one y z s t p r q l e b)
  · exact .inr (one y z t s p r q l e b.symm)
  · exact .inr (one z y s t p r q l e.symm b).symm
  · exact .inl (one z y t s p r q l e.symm b.symm).symm

theorem nine_loss (k : Q.CliqueFree 4) (m : Minimal Q)
    (d : Q.degree x = 9) (out : Outcomes Q (Q.neighborFinset x)) :
    ∃ v ∈ Q.neighborFinset x, Lost Q (Q.neighborFinset x) v := by
  let H := Q.neighborFinset x
  have size : H.card = 9 := (card_neighborFinset_eq_degree ..).trans d
  by_contra no
  have all (v) (hv : v ∈ H) : TwoIn Q (H.erase v) ∧ Firm Q (H.erase v) := by
    obtain ⟨r⟩ := (out v hv).resolve_right (fun h => no ⟨v,hv,h⟩)
    have e : r.link = H.erase v := by
      apply eq_of_subset_of_card_le r.under
      rw [card_erase_of_mem hv]
      have := r.big
      omega
    exact ⟨e ▸ r.two,r.after⟩
  have high (y) (hy : y ∈ H) : 3 ≤ degIn Q H y := by
    obtain ⟨v,hv,e,_⟩ := second (two_link m x) hy y
    have h := (all _ hv).1 y (mem_erase.mpr ⟨e.ne,hy⟩)
    have del := card_erase_add_one (mem_filter.mpr ⟨hv,e⟩ : v ∈ H.filter (Q.Adj y))
    rw [degIn,filter_erase] at h
    unfold degIn
    omega
  obtain ⟨z,hz,big⟩ : ∃ z ∈ H, 4 ≤ degIn Q H z := by
    by_contra! low
    have row : ∀ i ∈ H, into Q H i = 3 := fun i hi => by
      rw [valence]
      have := high i hi
      have := low i hi
      omega
    have massEq : 2 * GeneralAllowance.graphEdgeCount (PaidDeletion.restrict Q H) = 9 * 3 := by
      rw [← restrict_edge_mass,mass,sum_congr rfl row,sum_const,nsmul_eq_mul,size]
      norm_num
    omega
  let B := (H \ H.filter (Q.Adj z)).erase z
  have small : B.card ≤ 4 := by
    have pos : z ∈ H \ H.filter (Q.Adj z) :=
      mem_sdiff.mpr ⟨hz,fun h => Q.irrefl (mem_filter.mp h).2⟩
    have := card_sdiff_add_card_eq_card (filter_subset (Q.Adj z) H)
    rw [show B = _ from rfl,card_erase_of_mem pos]
    unfold degIn at big
    omega
  have mem (i) : i ∈ B ↔ i ∈ H ∧ i ≠ z ∧ ¬ Q.Adj z i := by
    simp only [B,mem_erase,mem_sdiff,mem_filter]
    tauto
  obtain ⟨i,hi,j,hj,ne,miss,apart⟩ := mixed k (Subset.refl _) hz (all z hz).2 small mem
  obtain ⟨v,hv,split⟩ := thin k (Subset.refl _) hz small mem hi hj ne miss apart
  exact split (all v hv).2

theorem drop_all (k : Q.CliqueFree 4) (m : Minimal Q)
    (hx : x ∈ sites Q) (top : ∀ v ∈ sites Q, Q.degree v ≤ 9)
    (out : Outcomes Q (Q.neighborFinset x)) :
    120 + lossBill Q (Q.neighborFinset x) (Q.neighborFinset x) ≤
      2 * (Q.edgeFinset.card : ℤ) := by
  let H := Q.neighborFinset x
  have low := minimum k m hx
  have up := top _ hx
  have size : H.card = Q.degree x := card_neighborFinset_eq_degree ..
  obtain ⟨v,hv,A,s,miss,bill⟩ : ∃ v ∈ H, Lost Q H v := by
    by_cases nine : Q.degree x = 9
    · exact nine_loss k m nine out
    have pos : H.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := pos
    exact ⟨_,hv,(out _ hv).resolve_left fun ⟨r⟩ => by
      have u : 8 < H.card := r.few
      omega⟩
  have empty : ¬ A.Nonempty := by
    intro h
    have zero : cutMass Q A (H \ A) = 0 := by
      apply sum_eq_zero
      intro y hy
      have h := s.pay _ hy
      have := top y (neighbors_in Q x (s.sub hy))
      unfold wt at h
      rw [valence]
      omega
    have line := card_sdiff_add_card_eq_card s.sub
    have ne : (H \ A).Nonempty := ⟨v,mem_sdiff.mpr ⟨hv,miss⟩⟩
    have two := two_link m x
    have a : 4 ≤ A.card := by
      by_contra! low
      have e := cost_two s.sub k (Subset.refl _) two h (by omega)
      omega
    have b : 4 ≤ (H \ A).card := by
      by_contra! low
      have e := cost_two (show H \ A ⊆ H from sdiff_subset) k (Subset.refl _) two ne (by omega)
      rw [Finset.sdiff_sdiff_eq_self s.sub,cross_comm] at e
      omega
    have hard : Firm Q H := hard_link m hx
    by_cases high : A.card ≤ 4
    · have := hard.exit_bound k (Subset.refl _) s.sub high (by omega)
      omega
    have e := hard.exit_bound k (Subset.refl _) (show H \ A ⊆ H from sdiff_subset)
      (by omega) (by rw [Finset.sdiff_sdiff_eq_self s.sub]; omega)
    rw [Finset.sdiff_sdiff_eq_self s.sub,cross_comm] at e
    omega
  rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty] at bill
  exact bill

/-- Summing the losses rules out the remaining degree patterns at order ≤ 26. -/
theorem order_from_outcomes (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (out : ∀ x ∈ sites Q, Outcomes Q (Q.neighborFinset x)) : 27 ≤ order Q := by
  by_contra! small
  have top := no_ten k m bound (by omega) out
  have choices (x) (hx : x ∈ sites Q) : Q.degree x = 8 ∨ Q.degree x = 9 := by
    have := minimum k m hx
    have := top x hx
    omega
  have point (x) (hx : x ∈ sites Q) :
      108 + load Q (Q.neighborFinset x) + 4 * wt Q x ≤ Q.edgeFinset.card := by
    have c := drop_all k m hx top (out _ hx)
    have cap := link_bound k (Subset.refl (Q.neighborFinset x))
    unfold lossBill at c
    rw [card_neighborFinset_eq_degree] at c cap
    unfold wt
    rcases choices _ hx with d|d <;> rw [d] at cap <;> norm_num at cap <;> omega
  have eq : ∑ x ∈ sites Q, Q.degree x * wt Q x = 9 * load Q (sites Q) := by
    rw [load,mul_sum]
    apply sum_congr rfl
    intro x hx
    unfold wt
    rcases choices _ hx with d|d <;> simp [d]
  have upper := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,reverse_load,eq,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,sites_card] at upper
  change order Q * 108 + 9 * load Q (sites Q) + 4 * load Q (sites Q) ≤ _ at upper
  have balance := total_load k m
  have pos := (DirectBand.intrinsic_floors k (self_witness_of_minimal m)).1
  have cmp := Nat.mul_le_mul_left (order Q)
    (show 2 * Q.edgeFinset.card ≤ load Q (sites Q) + 208 by omega)
  rw [mul_add,mul_left_comm] at cmp
  have := Nat.mul_le_mul_right (load Q (sites Q)) (show order Q ≤ 26 by omega)
  omega

end
end Erdos151.GeneralLower.Order27
