import WitnessOrder.Reach

/-!
# Bounds on effective light neighbours

A light position x can charge its neighbour y for the cut out of
a surviving set only when at most deg(y) - 9 common neighbours are
light. Count these incidences at y.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


def clients (Q : SimpleGraph (Fin n)) (y : Fin n) :=
  let L := lights Q (Q.neighborFinset y)
  L.filter fun x => degIn Q L x + 9 ≤ Q.degree y

theorem clients_sub (Q : SimpleGraph (Fin n)) (y : Fin n) :
    clients Q y ⊆ lights Q (Q.neighborFinset y) := filter_subset _ _

theorem Response.no_light (r : Response Q x v) (gone : x ∉ sites r.residual) :
    Disjoint (lights Q (Q.neighborFinset x)) (sites r.residual) := by
  refine disjoint_left.mpr ?_
  intro y hy h
  obtain ⟨t,lo⟩ := mem_filter.mp hy
  have := (mem_filter.mp ((r.stable gone).heavy_sub (mem_inter.mpr ⟨t,h⟩))).2
  omega

theorem link_mono {u : ℕ} (small : ∀ i ∈ A, degIn Q Z i ≤ u) :
    cutMass Q A Z ≤ (A.card : ℤ) * u := by
  have b (i) (hi : i ∈ A) : into Q Z i ≤ (u : ℤ) := by
    rw [valence]
    exact_mod_cast small i hi
  have h := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at h
  exact h

theorem client_cut (Q : SimpleGraph (Fin n)) (x : Fin n) {u : ℕ} (d : Q.degree x ≤ u + 9) :
    cutMass Q (clients Q x) (lights Q (Q.neighborFinset x)) ≤
      (clients Q x).card * (u : ℤ) := by
  apply link_mono
  intro i hi
  have := (mem_filter.mp hi).2
  omega

section
variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem reverse_joint_bound (k : R.CliqueFree 4) (m : Minimal R)
    (v) (hv : v ∈ R.neighborFinset a) :
    degIn R (R.neighborFinset a) v + 4 ≤ R.degree a := by
  have e := (mem_neighborFinset _ _ _).mp hv
  have h := common_bound k m e.symm
  rw [degIn,neighborFinset_eq_filter,filter_filter] at h ⊢
  simpa only [and_comm] using h

theorem ten_clients (k : R.CliqueFree 4) (m : Minimal R) (ok : Responds R a)
    (d : R.degree a = 10) (small : R.edgeFinset.card ≤ 117) : (clients R a).card ≤ 6 := by
  let H := R.neighborFinset a
  let L := lights R H
  let P := clients R a
  have size : H.card = 10 := (card_neighborFinset_eq_degree ..).trans d
  have sub : P ⊆ L := clients_sub R a
  have inH : L ⊆ H := filter_subset _ _
  have ms : mass R P ≤ P.card := by
    have h : cutMass R P P ≤ P.card * (1 : ℤ) := by
      apply link_mono (u := 1)
      intro i hi
      have b : degIn R L i + 9 ≤ R.degree a := (mem_filter.mp hi).2
      have := deg_mono R sub i
      omega
    rw [mul_one] at h
    exact h
  by_contra! many
  change 6 < P.card at many
  have one (y) (hy : y ∈ H \ L) : into R P y ≤ 1 := by
    obtain ⟨here,other⟩ := mem_sdiff.mp hy
    have w : 1 ≤ wt R y := by
      have := minimum k m (neighbors_in R a here)
      have ne : R.degree y ≠ 8 := fun h => other (mem_filter.mpr ⟨here,h⟩)
      unfold wt
      omega
    obtain ⟨r⟩ := ok y here
    by_cases t : a ∈ sites r.residual
    · obtain ⟨u⟩ := r.kept t
      have l : degIn R L y + 1 ≤ u.gone.card := u.light_bound
      have := u.space
      rw [card_neighborFinset_eq_degree] at this
      have := deg_mono R sub y
      rw [valence]
      omega
    have two := bill_of_missing k m r.sub r.sixty
      (insert_subset here (sub.trans inH))
      (disjoint_insert_left.mpr ⟨r.off,(r.no_light t).mono_left sub⟩) t
    have off : y ∉ P := fun h => other (sub h)
    have deg := reverse_joint_bound k m y here
    have intoP : into R (insert y P) y ≤ 6 := by
      rw [valence]
      have := deg_mono R (insert_subset here (sub.trans inH)) y
      change degIn R H y + 4 ≤ R.degree a at deg
      omega
    have massY := mass_erase R (mem_insert_self y P)
    rw [erase_insert off] at massY
    rw [lossBill,card_neighborFinset_eq_degree,card_insert_of_notMem off,load,sum_insert off] at two
    omega
  have out (y) (hy : y ∈ P) : 1 ≤ into R (H \ L) y := by
    have lo : 2 ≤ degIn R H y := two_link m a y (inH (sub hy))
    have up : degIn R L y + 9 ≤ R.degree a := (mem_filter.mp hy).2
    have := deg_split R inH y
    rw [valence]
    omega
  have sum := (sum_le_sum out).trans ((cross_comm R P (H \ L)).trans_le (sum_le_sum one))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
  have := card_le_card sub
  have := card_sdiff_add_card_eq_card inH
  omega

theorem eleven_clients (k : R.CliqueFree 4) (m : Minimal R) (ok : Responds R a)
    (d : R.degree a = 11) (small : R.edgeFinset.card ≤ 117)
    (many : 7 ≤ (clients R a).card) : (lights R (R.neighborFinset a)).card ≤ 7 := by
  let H := R.neighborFinset a
  let L := lights R H
  let P := clients R a
  have sub : P ⊆ L := clients_sub R a
  have inH : L ⊆ H := filter_subset _ _
  have ms : mass R L ≤ 4*(L.card : ℤ) - 14 := by
    have lt : cutMass R (L \ P) L ≤ (L \ P).card * ((4 : ℕ) : ℤ) := by
      apply link_mono
      intro i hi
      have pos := (mem_sdiff.mp hi).1
      obtain ⟨u,t⟩ := mem_filter.mp pos
      have h : degIn R H i + 4 ≤ R.degree i := common_bound k m ((mem_neighborFinset _ _ _).mp u)
      have := deg_mono R inH i
      omega
    have rt : cutMass R P L ≤ P.card * ((2 : ℕ) : ℤ) := client_cut R a (by omega)
    have parts : cutMass R (L \ P) L + cutMass R P L = mass R L := sum_sdiff sub
    have := card_sdiff_add_card_eq_card sub
    change 7 ≤ P.card at many
    omega
  by_contra! manyL
  change 7 < L.card at manyL
  apply manyL.not_ge
  apply eleven_retained k m d
  intro v hv
  obtain ⟨r⟩ := ok v hv
  by_cases h : a ∈ sites r.residual
  · exact r.kept h
  have t := bill_of_missing k m r.sub r.sixty inH (r.no_light h) h
  rw [lossBill,card_neighborFinset_eq_degree] at t
  change 7 ≤ P.card at many
  have := card_le_card sub
  omega

theorem twelve_thirteen (k : R.CliqueFree 4) (m : Minimal R) (ok : Responds R a)
    (lo : 12 ≤ R.degree a) (hi : R.degree a ≤ 13) (small : R.edgeFinset.card ≤ 117) :
    (lights R (R.neighborFinset a)).card + 2 ≤ R.degree a := by
  let H := R.neighborFinset a
  let L := lights R H
  have inH : L ⊆ H := filter_subset _ _
  by_contra! many
  change L.card + 2 > R.degree a at many
  have all (v) (hv : v ∈ H) : Nonempty (Kept R H v) := by
    obtain ⟨r⟩ := ok v hv
    by_cases h : a ∈ sites r.residual
    · exact r.kept h
    have ms : mass R L ≤ L.card * ((4 : ℕ) : ℤ) := by
      apply link_mono
      intro i hi
      obtain ⟨u,t⟩ := mem_filter.mp hi
      have h : degIn R H i + 4 ≤ R.degree i := common_bound k m ((mem_neighborFinset _ _ _).mp u)
      have := deg_mono R inH i
      omega
    have t := bill_of_missing k m r.sub r.sixty inH (r.no_light h) h
    rw [lossBill,card_neighborFinset_eq_degree] at t
    omega
  have := few_heavy_retained k m lo hi all
  have j := split_light k m (neighbors_in R a)
  rw [card_neighborFinset_eq_degree] at j
  change (lights R (R.neighborFinset a)).card + 2 > R.degree a at many
  omega
end

end
end Erdos151.GeneralLower.Order27
