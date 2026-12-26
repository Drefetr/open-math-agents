import GeneralCap15Witness

/-!
# One free place outside a private group

When the private group P has h positions, replacing a single one
allows at most two private neighbours from W. If all h pairs occur,
two vertices of W avoiding P are impossible. Each would have to
touch every pair as well as the other avoider.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W P : Finset (Fin n)}
  {h : ℕ} {p : Fin n → Finset (Fin n)}

theorem Family.pair_shortage (T : Family G A W p h) (k : G.CliqueFree 4)
    (hx : x ∈ A) (almost : (p x).card = h)
    (many : 2 ≤ (blank G (p x) W).card) :
    (single G (p x) W).card < 2*h := by
  let P := p x
  have sz : P.card = h := almost
  have upper (i) (hi : i ∈ P) : (fibre G P W i).card ≤ 2 := by
    have t := T.one_cost k hx hi
    rw [almost] at t
    exact le_trans t (by omega)
  by_contra! full
  have cover : ∀ i ∈ P, (fibre G P W i).card = 2 := by
    apply (sum_eq_sum_iff_of_le upper).mp
    apply le_antisymm (sum_le_sum upper)
    rw [sum_const,smul_eq_mul,sz,Nat.mul_comm,← single_count]
    exact full
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp many
  have inW (z) (hz : z ∈ blank G P W) : z ∈ W := (mem_filter.mp hz).1
  have off (z) (hz : z ∈ blank G P W) (i) (hi : i ∈ P) : ¬ G.Adj z i := by
    intro e
    have q : 0 < degIn G P z := card_pos.mpr ⟨_,mem_filter.mpr ⟨hi,e⟩⟩
    exact q.ne (mem_filter.mp hz).2.symm
  have edge : G.Adj u v := by
    by_contra miss
    have ind : G.IsIndepSet ({u,v} : Finset _) := by
      intro i hi j hj nij e
      simp only [Finset.mem_coe,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with hh | hh <;> subst j <;>
        first | exact nij rfl | exact miss e | exact miss e.symm
    have it := T.avoiders hx _ (show ({u,v} : Finset _) ⊆ blank G (p x) W from
      insert_subset hu (singleton_subset_iff.mpr hv)) (safe_of_independent ind)
    rw [card_pair ne,almost] at it
    omega
  have one (i) (hi : i ∈ P) : ∃ y ∈ fibre G P W i, G.Adj u y := by
    by_contra! no
    let F := fibre G P W i
    have inc : F ⊆ W := fun _ a => (fibre_mem a).1
    have good : Safe G F := safe_link (x := i) k fun _ a =>
      (mem_neighborFinset _ _ _).mpr (fibre_mem a).2.2
    have full : Safe G (insert u F) := by
      rw [← singleton_union]
      have oneSafe : G.IsIndepSet ({u} : Finset _) := by
        intro i hi j hj d
        exact (d ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
      apply safe_union_of_anticomplete (safe_of_independent oneSafe) good
      intro z hz y hy
      exact (mem_singleton.mp hz).symm ▸ no y hy
    have sub : insert u F ⊆ W := insert_subset (inW u hu) inc
    have out : P.erase i ⊆ P := erase_subset ..
    have safe : Safe G (insert u F ∪ P.erase i) := by
      apply safe_union_of_anticomplete full (safe_shrink (safe_of_independent (T.ind x hx)) out)
      intro z hz j hj
      rcases mem_insert.mp hz with rfl|a
      · exact off _ hu j (out hj)
      exact fun e => (mem_erase.mp hj).1 (fibre_unique a hi (out hj) e.symm).symm
    have b := T.more hx _ (union_subset_union sub out) safe
    have miss : u ∉ F := fun mem => off _ hu i hi (fibre_mem mem).2.2.symm
    rw [card_union_of_disjoint ((T.sep x hx).mono sub out),card_erase_of_mem hi,
      card_insert_of_notMem miss,show F.card = 2 from cover i hi,sz] at b
    have := card_pos.mpr (show P.Nonempty from ⟨_,hi⟩)
    omega
  let _ : Nonempty (Fin n) := ⟨x⟩
  choose! f mem touch using one
  have inj : Set.InjOn f P := by
    intro i hi j hj eq
    exact fibre_unique (mem i hi) hi hj ((eq.symm ▸ (fibre_mem (mem j hj)).2.2) : G.Adj j (f i))
  have miss : v ∉ P.image f := by
    intro t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact off _ hv i hi (fibre_mem (mem i hi)).2.2.symm
  have far : insert v (P.image f) ⊆ W.filter (G.Adj u) := by
    refine insert_subset (mem_filter.mpr ⟨inW v hv,edge⟩) ?_
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(fibre_mem (mem z hz)).1,touch _ hz⟩
  have b := (card_le_card far).trans (link_cap k T.cap u)
  rw [card_insert_of_notMem miss,card_image_of_injOn inj,sz] at b
  omega

theorem Family.improved_almost (T : Family G A W p h) (k : G.CliqueFree 4)
    (hx : x ∈ A) (almost : (p x).card = h) :
    W.card ≤ charge G W (p x) + (2*h+1) := by
  have b := SafeDensity.size k (T.avoiders hx)
  rw [almost,show h+1-h = 1 by omega] at b
  by_cases many : 2 ≤ (blank G (p x) W).card
  · have := T.pair_shortage k hx almost many
    have := cover_by_charge G W (p x)
    omega
  have t := T.volume k hx
  rw [almost,show h+2-h = 2 by omega] at t
  omega

def group_cost (h z p : ℕ) := if p = h then z-(2*h+1) else chargeFloor7 h z p

theorem Family.cost (T : Family G A W p h) (k : G.CliqueFree 4)
    (hx : x ∈ A) : group_cost h W.card (p x).card ≤ charge G W (p x) := by
  unfold group_cost
  split
  next eq => have := T.improved_almost k hx eq; omega
  next => exact T.charge7 k hx


end
end Erdos151.GeneralLower.Order27
