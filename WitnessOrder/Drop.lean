import WitnessOrder.Cuts

/-!
Follow one failed blue prescription from a selected position v of
a link H. When the centre survives, its new link gives a strong set
of at least eight positions. Absence propagates to light neighbours.
When the centre is lost, each surviving position must pay for that
loss and for every missing neighbour.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

structure Kept (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) (v : Fin n) where
  link : Finset (Fin n)
  gone : Finset (Fin n)
  positions : link ⊆ H
  loss : gone ⊆ H
  dis : Disjoint link gone
  selected : v ∈ gone
  big : 8 ≤ link.card
  two : TwoIn Q link
  firm : Firm Q link
  spread : ∀ y ∈ gone, ∀ z ∈ H, Q.degree z = 8 → Q.Adj y z → z ∈ gone

structure Stable (Q : SimpleGraph (Fin n)) (H A : Finset (Fin n)) : Prop where
  sub : A ⊆ H
  pay : ∀ y ∈ A, 1 + degIn Q (H \ A) y ≤ wt Q y

/-- Twice the loss at the centre and the missing positions. This
counts the edges between missing positions only once. -/
def lossBill (Q : SimpleGraph (Fin n)) (H Z : Finset (Fin n)) : ℤ :=
  2*(H.card : ℤ) + 14*Z.card + 2*load Q Z - mass Q Z

def Lost (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ A, Stable Q H A ∧ v ∉ A ∧
    120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)

def Outcomes (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ∀ v ∈ H, Nonempty (Kept Q H v) ∨ Lost Q H v

namespace Kept
variable (r : Kept Q H v)
include r

theorem excludes : v ∉ r.link := fun h => Finset.disjoint_left.mp r.dis h r.selected

theorem under : r.link ⊆ H.erase v :=
  fun _ h => mem_erase.mpr ⟨fun e => r.excludes (e ▸ h),r.positions h⟩

theorem after : Firm Q (H.erase v) := r.firm.mono r.under

theorem space : r.gone.card + 8 ≤ H.card := by
  have := card_le_card (union_subset r.positions r.loss)
  rw [card_union_of_disjoint r.dis] at this
  have := r.big
  omega

theorem light_bound : degIn Q (lights Q H) v + 1 ≤ r.gone.card := by
  let F := (lights Q H).filter (Q.Adj v)
  have off : v ∉ F := fun h => Q.irrefl (mem_filter.mp h).2
  have sub : F ⊆ r.gone := by
    intro i hi
    obtain ⟨mem,e⟩ := mem_filter.mp hi
    obtain ⟨t,d⟩ := mem_filter.mp mem
    exact r.spread _ r.selected i t d e
  have h := card_le_card (insert_subset r.selected sub)
  rw [card_insert_of_notMem off] at h
  exact h

theorem avoid {u : Fin n} (e : Q.Adj v u) (hu : u ∈ H) (d : Q.degree u = 8) :
    u ∉ r.link :=
  fun h => Finset.disjoint_left.mp r.dis h (r.spread _ r.selected _ hu d e)

theorem few : 8 < H.card := by
  have := r.space
  have : 0 < r.gone.card := card_pos.mpr ⟨_,r.selected⟩
  omega

theorem at_most_one (d : H.card = 10) {u y : Fin n}
    (uv : u ∈ r.gone) (yv : y ∈ r.gone) (nu : u ≠ v) (ny : y ≠ v) : u = y := by
  have := r.space
  have := card_erase_add_one r.selected
  exact card_le_one.mp (by omega : (r.gone.erase v).card ≤ 1)
    _ (mem_erase.mpr ⟨nu,uv⟩) _ (mem_erase.mpr ⟨ny,yv⟩)

theorem no_three (d : H.card = 11) {u y z : Fin n}
    (hu : u ∈ r.gone) (hy : y ∈ r.gone) (hz : z ∈ r.gone)
    (nu : u ≠ v) (ny : y ≠ v) (nz : z ≠ v) (a : u ≠ y) (b : u ≠ z) (c : y ≠ z) : False := by
  let S := r.gone.erase v
  have up : u ∈ S := mem_erase.mpr ⟨nu,hu⟩
  have yp : y ∈ S.erase u := mem_erase.mpr ⟨Ne.symm a,mem_erase.mpr ⟨ny,hy⟩⟩
  have zp : z ∈ S.erase u := mem_erase.mpr ⟨Ne.symm b,mem_erase.mpr ⟨nz,hz⟩⟩
  have := r.space
  have e : S.card + 1 = r.gone.card := card_erase_add_one r.selected
  have := card_erase_add_one up
  exact c (card_le_one.mp (by omega : (S.erase u).card ≤ 1) _ yp _ zp)

end Kept

theorem second (two : TwoIn Q H) (hy : y ∈ H) (v : Fin n) :
    ∃ z ∈ H, Q.Adj y z ∧ z ≠ v := by
  obtain ⟨a,ha,b,hb,ne,e,r⟩ := two_iff.mp (two y hy)
  by_cases h : a = v
  · exact ⟨b,hb,r,h ▸ ne.symm⟩
  · exact ⟨a,ha,e,h⟩

/-- With only two available drops, a light-light edge forces a third. -/
theorem ten_light (two : TwoIn Q H) (d : H.card = 10)
    (all : ∀ v ∈ H, Nonempty (Kept Q H v)) (hy : y ∈ lights Q H) :
    degIn Q (lights Q H) y = 0 := by
  obtain ⟨ys,y8⟩ := mem_filter.mp hy
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z h
  obtain ⟨hz,e⟩ := mem_filter.mp h
  obtain ⟨zs,z8⟩ := mem_filter.mp hz
  obtain ⟨u,hu,a,ne⟩ := second two ys z
  obtain ⟨r⟩ := all u hu
  have missing := r.spread _ r.selected _ ys y8 a.symm
  exact e.ne (r.at_most_one d missing (r.spread _ missing _ zs z8 e) a.ne ne.symm)

/-- If a light sees two lights, start at a second neighbour of
one of them to force all three lights to drop. -/
theorem eleven_light (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (two : TwoIn Q H) (d : H.card = 11)
    (all : ∀ v ∈ H, Nonempty (Kept Q H v)) (hy : y ∈ lights Q H) :
    degIn Q (lights Q H) y ≤ 1 := by
  by_contra! high
  obtain ⟨ys,y8⟩ := mem_filter.mp hy
  obtain ⟨a,ha,b,hb,ne,ya,yb⟩ := two_iff.mp high
  obtain ⟨am,a8⟩ := mem_filter.mp ha
  obtain ⟨bm,b8⟩ := mem_filter.mp hb
  obtain ⟨u,hu,au,uy⟩ := second two am y
  have ub : u ≠ b := by
    rintro rfl
    exact tf_link k inside y a u ys am bm ⟨ya,au,yb.symm⟩
  obtain ⟨r⟩ := all u hu
  have ma := r.spread _ r.selected _ am a8 au.symm
  have my := r.spread _ ma _ ys y8 ya.symm
  exact r.no_three d ma my (r.spread _ my _ bm b8 yb)
    au.ne uy.symm ub.symm ya.ne.symm ne yb.ne

theorem force_loss (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (hx : x ∈ sites Q) (out : Outcomes Q (Q.neighborFinset x)) (d : 10 ≤ Q.degree x) :
    ∃ v ∈ Q.neighborFinset x, Lost Q (Q.neighborFinset x) v := by
  let L := Q.neighborFinset x
  let J := lights Q L
  let R := L \ J
  have sub : J ⊆ L := filter_subset _ _
  have partition : R.card + J.card = L.card := card_sdiff_add_card_eq_card sub
  have minimumLight : L.card ≤ J.card + load Q L := light_count (neighbors_in Q x) k m
  have upper := bound x hx
  have num : L.card = Q.degree x := card_neighborFinset_eq_degree ..
  have ten_or_eleven : L.card = 10 ∨ L.card = 11 := by omega
  by_contra fail
  have all (v) (hv : v ∈ L) : Nonempty (Kept Q L v) :=
    (out _ hv).resolve_right fun h => fail ⟨v,hv,h⟩
  have high (y) (hy : y ∈ R) : into Q J y ≤ (L.card : ℤ) - 9 := by
    obtain ⟨r⟩ := all y (mem_sdiff.mp hy).1
    have := r.space
    have h : degIn Q J y + 1 ≤ r.gone.card := r.light_bound
    rw [valence]
    omega
  have low (y) (hy : y ∈ J) : 12 - (L.card : ℤ) ≤ into Q R y := by
    have leaf : degIn Q J y + 10 ≤ L.card := by
      have two : TwoIn Q L := two_link m x
      rcases ten_or_eleven with h|h
      · have z : degIn Q J y = 0 := ten_light two h all hy
        omega
      have z : degIn Q J y ≤ 1 := eleven_light k (Subset.refl L) two h all hy
      omega
    have ne := two_link m x y (sub hy)
    have s : degIn Q J y + degIn Q R y = degIn Q L y := deg_split Q sub y
    change 2 ≤ degIn Q L y at ne
    rw [valence]
    omega
  have a := sum_le_sum low
  have b := sum_le_sum high
  rw [sum_const,nsmul_eq_mul] at a b
  have h : (J.card : ℤ) * (12 - L.card) ≤ (R.card : ℤ) * (L.card - 9) :=
    a.trans ((cross_comm Q J R).trans_le b)
  have lim : load Q L ≤ toll (Q.degree x) := upper.2
  rcases ten_or_eleven with eq|eq
  · rw [← num,eq] at lim
    rw [eq] at h
    norm_num [toll] at h lim
    omega
  · rw [← num,eq] at lim
    rw [eq] at h
    norm_num [toll] at h lim
    omega

theorem Stable.price (s : Stable Q H A) :
    (A.card : ℤ) + cutMass Q A (H \ A) ≤ load Q A := by
  have h (y) (hy : y ∈ A) : (1 : ℤ) + into Q (H \ A) y ≤ (wt Q y : ℤ) := by
    rw [valence]
    exact_mod_cast s.pay _ hy
  have a := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at a
  unfold load cutMass
  simpa only [Nat.cast_sum] using a

theorem Stable.size (s : Stable Q H A) : A.card ≤ load Q H := by
  have := s.price
  have : 0 ≤ cutMass Q A (H \ A) := sum_nonneg fun _ _ => into_nonneg ..
  have := load_le Q s.sub
  omega

theorem cost_two (sub : A ⊆ H) (k : Q.CliqueFree 4)
    (inside : H ⊆ Q.neighborFinset x) (two : TwoIn Q H)
    (ne : A.Nonempty) (few : A.card ≤ 3) : 2 ≤ cutMass Q A (H \ A) := by
  have line (i) (hi : i ∈ A) : (2 : ℤ) ≤ into Q H i := by
    rw [valence]
    exact_mod_cast two _ (sub hi)
  have b := sum_le_sum line
  rw [sum_const,nsmul_eq_mul,volume Q sub] at b
  have f := link_bound k (sub.trans inside)
  have pos := card_pos.mpr ne
  have cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases cases with eq|eq|eq <;> rw [eq] at b f <;> norm_num at b f <;> omega

theorem no_eleven (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (small : order Q ≤ 26) (out : ∀ x ∈ sites Q, Outcomes Q (Q.neighborFinset x))
    (x : Fin n) (hx : x ∈ sites Q) : Q.degree x ≤ 10 := by
  obtain ⟨hi,price⟩ := bound _ hx
  by_contra! high
  have d : Q.degree x = 11 := by omega
  rw [d] at price
  norm_num [toll] at price
  have e := edge_ceiling k m bound small hx (by omega)
  obtain ⟨v,_,A,s,_,bill⟩ := force_loss k m bound hx (out _ hx) (by omega)
  by_cases t : A.Nonempty
  · have := s.size
    have := s.price
    have := load_le Q s.sub
    have := cost_two s.sub k (Subset.refl _) (two_link m x) t (by omega)
    have := card_pos.mpr t
    omega
  have l := firm_mass k (Subset.refl _) (hard_link m hx)
  rw [not_nonempty_iff_eq_empty.mp t,sdiff_empty,lossBill,card_neighborFinset_eq_degree,d] at bill
  rw [card_neighborFinset_eq_degree,d] at l
  norm_num at bill l
  omega

end
end Erdos151.GeneralLower.Order27
