import WitnessOrder.TenRetention

/-!
# At most three light positions at a ten

A lost heavy position leaves at least four surviving positions.
Choose a ten among the survivors if possible, and force its
prescription too. The only remaining case would leave every
other heavy position, all nines, even though at least one of them
has just lost a neighbour.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem ten_light_limit (k : Q.CliqueFree 4) (m : Minimal Q)
    (top : ∀ i ∈ sites Q, Q.degree i ≤ 10) (lim : Envelope Q 0)
    (d : Q.degree x = 10) (small : Q.edgeFinset.card ≤ 105)
    (out : Outcomes Q (Q.neighborFinset x)) : (lights Q (Q.neighborFinset x)).card ≤ 3 := by
  let H := Q.neighborFinset x
  let B := heavy Q H
  let T := large Q H
  have size : H.card = 10 := (card_neighborFinset_eq_degree ..).trans d
  have sub : H ⊆ sites Q := neighbors_in Q x
  have tops (i) (hi : i ∈ H) := top i (sub hi)
  have hx : x ∈ sites Q := mem_sites.mpr (Q.mem_support.mp
    ((Q.degree_pos_iff_mem_support x).mp (by omega)))
  have gap : B.card + T.card = load Q H := by
    have a : (lights Q H).card + B.card = H.card := split_light k m sub
    have b : load Q H + (lights Q H).card = H.card + T.card := weight_balance sub k m top
    omega
  have low {A} (s : Stable Q H A)
      (t : 120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)) : 4 ≤ A.card := by
    have a := lost_size k (Subset.refl H) s small (by omega) size.le t
    have := card_sdiff_add_card_eq_card s.sub
    omega
  by_contra! many
  change 3 < (lights Q H).card at many
  obtain ⟨b,hb,A,s,off,bill⟩ := force_heavy_loss k m d small out (by exact many)
  have big := low s bill
  have inc : A ⊆ B.erase b := fun i hi =>
    mem_erase.mpr ⟨fun e => off (e ▸ hi),s.heavy_sub hi⟩
  have sz : (lights Q H).card + B.card = H.card := split_light k m sub
  have room : A.card < B.card := by
    have := card_erase_add_one (show b ∈ B from hb)
    have := card_le_card inc
    omega
  have cheap : B.card + T.card ≤ 7 := by
    by_cases ne : T.Nonempty
    · have e : load Q H ≤ 7+2*0 := (lim x hx).2 d ne
      omega
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    omega
  have price (v) (hv : v ∈ A) (bound : (large Q (H.erase v)).card ≤ 1) :
      ∃ C, Stable Q H C ∧ v ∉ C ∧ 5 ≤ C.card := by
    have seen := s.sub hv
    rcases out v seen with yes|⟨C,t,no,cost⟩
    · obtain ⟨r⟩ := yes
      have c := s.funded_after k (Subset.refl H) tops (by rw [card_neighborFinset_eq_degree,d])
        (by omega) (by omega) hv r
      have u : A.erase v ⊆ H.erase v := erase_subset_erase _ s.sub
      have g := card_le_card (large_le Q u)
      omega
    · have atLeast := low t cost
      refine ⟨C,t,no,?_⟩
      by_contra! few
      have rest : (H \ C).card + C.card = H.card := card_sdiff_add_card_eq_card t.sub
      have two := (hard_link m hx).exit_bound k (Subset.refl H) t.sub (by omega) (by
        change (H \ C).card ≤ 7
        omega)
      have both := t.funded tops (Subset.refl _) two
      have sub : C ⊆ H.erase v := fun i hi => mem_erase.mpr ⟨fun e => no (e ▸ hi),t.sub hi⟩
      exact (by omega : ¬ 2 ≤ 1) (both.trans ((card_le_card (large_le Q sub)).trans bound))
  obtain ⟨v,hv,choose⟩ : ∃ v ∈ A, ∀ i ∈ A, 10 ≤ Q.degree i → 10 ≤ Q.degree v := by
    by_cases t : (large Q A).Nonempty
    · obtain ⟨v,hv⟩ := t
      exact ⟨v,(mem_filter.mp hv).1,fun _ _ _ => (mem_filter.mp hv).2⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨v,hv,fun i hi ti => (t ⟨i,mem_filter.mpr ⟨hi,ti⟩⟩).elim⟩
  have bound : (large Q (H.erase v)).card ≤ 1 := by
    by_cases t : 10 ≤ Q.degree v
    · exact avoid_large (show T.card ≤ 2 by omega)
        (mem_filter.mpr ⟨s.sub hv,t⟩) (erase_subset ..) (notMem_erase _ _)
    have h : 5 ≤ A.card := by
      by_contra! low
      have rest : (H \ A).card + A.card = H.card := card_sdiff_add_card_eq_card s.sub
      have two := (hard_link m hx).exit_bound k (Subset.refl H) s.sub (by omega) (by
        change (H \ A).card ≤ 7
        omega)
      have both := s.funded tops (Subset.refl _) two
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (large Q A).card by omega)
      exact t (choose i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    exact (card_le_card (large_le Q (erase_subset ..))).trans (show T.card ≤ 1 by omega)
  obtain ⟨C,t,no,lo⟩ := price v hv bound
  have equal : C = B.erase v := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun e => no (e ▸ hi),t.heavy_sub hi⟩
    have := card_erase_add_one (show v ∈ B from s.heavy_sub hv)
    omega
  have one : T.card ≤ 1 := by
    rw [equal] at lo
    have := card_erase_add_one (show v ∈ B from s.heavy_sub hv)
    omega
  have pos : 0 < degIn Q A v := by
    have u := s.pay v hv
    have := tops v (s.sub hv)
    have part : degIn Q A v + degIn Q (H \ A) v = degIn Q H v := deg_split Q s.sub v
    have a : 2 ≤ degIn Q H v := two_link m x v (s.sub hv)
    change 1 + degIn Q (H \ A) v ≤ Q.degree v - 8 at u
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨ja,e⟩ := mem_filter.mp hj
  have jc : j ∈ C := equal.symm ▸ mem_erase.mpr ⟨e.ne.symm,s.heavy_sub ja⟩
  have pm := t.pay j jc
  have touch : 0 < degIn Q (H \ C) j :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨s.sub hv,no⟩,e.symm⟩⟩
  unfold wt at pm
  have high : 10 ≤ Q.degree j := by omega
  exact e.ne (card_le_one.mp one _ (mem_filter.mpr ⟨s.sub hv,choose _ ja high⟩)
    _ (mem_filter.mpr ⟨s.sub ja,high⟩))


end
end Erdos151.GeneralLower.Order27
