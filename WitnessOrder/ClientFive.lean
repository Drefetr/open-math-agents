import WitnessOrder.Order23

/-!
# Five effective light neighbours at a ten

The effective positions induce a matching. Any additional position
can meet at most one endpoint of each edge of that matching. The
resulting loss bill makes a heavy selection retain the centre.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem matching_charge (k : Q.CliqueFree 4) (sub : A ⊆ Q.neighborFinset x)
    (here : y ∈ Q.neighborFinset x) (off : y ∉ A)
    (matchA : ∀ i ∈ A, degIn Q A i ≤ 1) :
    mass Q (insert y A) ≤ 2*(A.card : ℤ) := by
  let B := A.filter (Q.Adj y)
  have inc : B ⊆ A := filter_subset _ _
  have see := tf_link k (Subset.refl (Q.neighborFinset x))
  have clear : cutMass Q B B = 0 := by
    apply sum_eq_zero
    intro i hi
    have zero : B.filter (Q.Adj i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨b,e⟩ := mem_filter.mp hj
      exact see y i j here (sub (inc hi)) (sub (inc b))
        ⟨(mem_filter.mp hi).2,e,((mem_filter.mp b).2).symm⟩
    rw [valence,degIn,zero,card_empty,Int.natCast_zero]
  have b : cutMass Q (A \ B) A ≤ ((A \ B).card : ℤ) * (1 : ℕ) :=
    link_mono (fun i hi => matchA _ (mem_sdiff.mp hi).1)
  have c : cutMass Q (A \ B) B ≤ ((A \ B).card : ℤ) * (1 : ℕ) :=
    link_mono (fun i hi => (deg_mono Q inc _).trans (matchA _ (mem_sdiff.mp hi).1))
  have first : cutMass Q (A \ B) A + cutMass Q B A = mass Q A := sum_sdiff inc
  have second : cutMass Q (A \ B) B + cutMass Q B B = cutMass Q A B := sum_sdiff inc
  rw [cross_comm Q B A] at first
  rw [mass_erase Q (mem_insert_self y A),erase_insert off]
  have eq : into Q (insert y A) y = B.card := by
    rw [valence,degIn,filter_insert,if_neg (Q.irrefl)]
  have := card_sdiff_add_card_eq_card inc
  omega

theorem ten_four_clients (k : Q.CliqueFree 4) (m : Minimal Q) (ok : Responds Q x)
    (d : Q.degree x = 10) (small : Q.edgeFinset.card ≤ 107) : (clients Q x).card ≤ 4 := by
  let H := Q.neighborFinset x
  let L := lights Q H
  let P := clients Q x
  have size : H.card = 10 := (card_neighborFinset_eq_degree ..).trans d
  have sub : P ⊆ L := clients_sub Q x
  have inH : L ⊆ H := filter_subset _ _
  have matchP (i) (hi : i ∈ P) : degIn Q P i ≤ 1 := by
    have b : degIn Q L i + 9 ≤ Q.degree x := (mem_filter.mp hi).2
    have := deg_mono Q sub i
    omega
  by_contra! many
  change 4 < P.card at many
  have keep (y) (hy : y ∈ H \ L) : Nonempty (Kept Q H y) := by
    obtain ⟨here,other⟩ := mem_sdiff.mp hy
    obtain ⟨r⟩ := ok y here
    by_cases t : x ∈ sites r.residual
    · exact r.kept t
    have w : 1 ≤ wt Q y := by
      have := minimum k m (neighbors_in Q x here)
      have ne : Q.degree y ≠ 8 := fun h => other (mem_filter.mpr ⟨here,h⟩)
      unfold wt
      omega
    have off : y ∉ P := fun h => other (sub h)
    have b := matching_charge k (sub.trans inH) here off matchP
    have loss := bill_of_missing k m r.sub r.sixty (insert_subset here (sub.trans inH))
      (disjoint_insert_left.mpr ⟨r.off,(r.no_light t).mono_left sub⟩) t
    rw [lossBill,card_neighborFinset_eq_degree,card_insert_of_notMem off,load,sum_insert off] at loss
    omega
  have upper (y) (hy : y ∈ H \ L) : into Q P y ≤ 1 := by
    obtain ⟨r⟩ := keep y hy
    have l : degIn Q L y + 1 ≤ r.gone.card := r.light_bound
    have := r.space
    have := deg_mono Q sub y
    rw [valence]
    omega
  have lower (y) (hy : y ∈ P) : 2 ≤ into Q (H \ L) y := by
    have lo : 2 ≤ degIn Q H y := two_link m x _ (inH (sub hy))
    have up : degIn Q L y + 9 ≤ Q.degree x := (mem_filter.mp hy).2
    have sp := deg_split Q inH y
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < degIn Q (H \ L) y by omega)
    obtain ⟨hh,e⟩ := mem_filter.mp hv
    have zero : degIn Q L y = 0 := by
      obtain ⟨r⟩ := keep v hh
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨t,f⟩ := mem_filter.mp hj
      have a := r.spread _ r.selected _ (inH (sub hy)) (mem_filter.mp (sub hy)).2 e.symm
      exact f.ne (r.at_most_one size a (r.spread _ a _ (inH t) (mem_filter.mp t).2 f)
        e.ne (fun eq => (mem_sdiff.mp hh).2 (eq ▸ t)))
    rw [valence]
    omega
  have t := (sum_le_sum lower).trans ((cross_comm Q P (H \ L)).trans_le (sum_le_sum upper))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at t
  have := card_le_card sub
  have := card_sdiff_add_card_eq_card inH
  omega

end
end Erdos151.GeneralLower.Order27
