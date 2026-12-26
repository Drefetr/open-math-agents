import WitnessOrder.EightLoad

/-!
# Sharing the exterior among failed stars

If every prescription fails off the entire closed neighbourhood of x,
all of their sixty-edge graphs lie on the *same* set Z. By separation,
each exterior vertex is unprescribed in at least one failure.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

def far (Q : SimpleGraph (Fin n)) (x : Fin n) :=
  sites Q \ insert x (Q.neighborFinset x)

theorem far_size (hx : x ∈ sites Q) :
    (far Q x).card + (Q.degree x + 1) = order Q := by
  have t := card_sdiff_add_card_eq_card (insert_subset hx (neighbors_in Q x))
  rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,sites_card] at t
  exact t

theorem far_mass (k : Q.CliqueFree 4) (m : Minimal Q) (hx : x ∈ sites Q) :
    mass Q (far Q x) + 16*Q.degree x + 2*(load Q (Q.neighborFinset x) : ℤ) =
      2*(Q.edgeFinset.card : ℤ) + mass Q (Q.neighborFinset x) := by
  let H := Q.neighborFinset x
  have sub := insert_subset hx (neighbors_in Q x)
  have parts := mass_partition Q sub
  have vol := volume Q sub
  have sep : x ∉ H := by simp [H]
  have row := mass_erase Q (mem_insert_self x H)
  rw [erase_insert sep,into_card,filter_insert,if_neg (Q.irrefl),
    filter_eq_self.mpr (show ∀ y ∈ H, Q.Adj x y from fun y hy =>
      (mem_neighborFinset _ _ _).mp hy)] at row
  have all : mass Q (sites Q) = 2 * (Q.edgeFinset.card : ℤ) := by
    rw [supported_mass (F := Q) (fun _ _ e => ⟨member e,member e.symm⟩),
      ← twice_eq_edges,Relabel.mass_size]
  have sum := load_eq Q H (fun y hy => minimum k m (neighbors_in Q x hy))
  simp_rw [into_card,site_neighbors,card_neighborFinset_eq_degree] at vol
  rw [sum_insert sep,← Nat.cast_sum,← sum] at vol
  have size : H.card = Q.degree x := card_neighborFinset_eq_degree ..
  change mass Q _ = mass Q (insert x H) + mass Q (far Q x) + 2 * cutMass Q (insert x H) (far Q x) at parts
  rw [all] at parts
  change mass Q (far Q x) + 16*Q.degree x + 2*(load Q H : ℤ) = _ + mass Q H
  change _ = mass Q (insert x H) + cutMass Q (insert x H) (far Q x) at vol
  rw [size] at row vol
  push_cast at vol
  omega

theorem mass_of_sites (sub : sites K ⊆ Z) : mass K Z = twice K := by
  rw [supported_mass (F := K) (fun _ _ e => ⟨sub (member e),sub (member e.symm)⟩),
      ← twice_eq_edges]

theorem Response.outside (r : Response Q x v) (gone : x ∉ sites r.residual)
    (empty : ¬ (Q.neighborFinset x ∩ sites r.residual).Nonempty) :
    sites r.residual ⊆ far Q x := by
  intro y hy
  obtain ⟨w,e⟩ := mem_sites.mp hy
  refine mem_sdiff.mpr ⟨member (r.sub e),?_⟩
  intro t
  rcases mem_insert.mp t with s|s
  · exact gone (s ▸ hy)
  exact empty ⟨y,mem_inter.mpr ⟨s,hy⟩⟩

/-- All failed prescriptions cannot fit in this common exterior.
An exterior position of degree below eight must be absent from the
failure where it is free. This costs all its incident edges. At most
one spare edge forces degree at most one, so it is absent from every
failure. Count all such absences against a single common budget. -/
theorem common_exterior (k : Q.CliqueFree 4) (m : Minimal Q) (hx : x ∈ sites Q)
    (dx : Q.degree x = 8)
    (all : ∀ v ∈ Q.neighborFinset x, ∃ r : Response Q x v, sites r.residual ⊆ far Q x)
    (small : mass Q (far Q x) ≤ 122) :
    (far Q x).card + 105 ≤ mass Q (far Q x) := by
  let Z := far Q x
  obtain ⟨u,e⟩ := mem_sites.mp hx
  obtain ⟨r,sub⟩ := all u ((mem_neighborFinset _ _ _).mpr e)
  have le (y) : into r.residual Z y ≤ into Q Z y := by
    rw [into_card,into_card]
    exact_mod_cast card_le_card (show Z.filter (r.residual.Adj y) ⊆ Z.filter (Q.Adj y)
      from fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,r.sub (mem_filter.mp t).2⟩)
  have eight (y) (hy : y ∈ Z) : 8 ≤ into Q Z y + 7*(into Q Z y - into r.residual Z y) := by
    by_cases high : 8 ≤ into Q Z y
    · have := le y
      omega
    have ne : x ≠ y := fun p => (mem_sdiff.mp hy).2 (mem_insert.mpr (.inl p.symm))
    obtain ⟨v,hv,miss⟩ := separate_star m hx ne
    have pos : 1 ≤ into Q Z y := by
      have size : 8 ≤ Q.degree y := by
        exact minimum k m (mem_sdiff.mp hy).1
      have b := deg_split Q (insert_subset hx (neighbors_in Q x)) y
      have no : ¬ Q.Adj y x := fun t => (mem_sdiff.mp hy).2
        (mem_insert.mpr (.inr ((mem_neighborFinset _ _ _).mpr t.symm)))
      have less : (Q.neighborFinset x).filter (Q.Adj y) ⊂ Q.neighborFinset x :=
        ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨v,hv,fun h => miss (mem_filter.mp h).2⟩
      have lt := card_lt_card less
      rw [card_neighborFinset_eq_degree,dx] at lt
      rw [deg_site] at b
      conv_lhs at b =>
        lhs
        rw [degIn,filter_insert,if_neg no]
      rw [valence]
      change _ + degIn Q Z y = _ at b
      omega
    obtain ⟨t,inside⟩ := all v hv
    have lost : y ∉ sites t.residual := by
      intro h
      have low := t.low y h (.inr (.inl (mt Adj.symm miss)))
      have used : t.residual.neighborFinset y ⊆ Z.filter (Q.Adj y) := by
        intro z hz
        exact mem_filter.mpr ⟨inside (neighbors_in _ _ hz),t.sub ((mem_neighborFinset _ _ _).mp hz)⟩
      have b := card_le_card used
      rw [card_neighborFinset_eq_degree] at b
      rw [into_card] at high
      omega
    have one : into Q Z y ≤ 1 := by
      have inc : sites t.residual ⊆ Z.erase y :=
        fun z hz => mem_erase.mpr ⟨fun eq => lost (eq ▸ hz),inside hz⟩
      have b := mass_mono_graph t.sub (Z.erase y)
      rw [mass_of_sites inc] at b
      have := t.sixty
      have := mass_erase Q hy
      change mass Q Z ≤ 122 at small
      omega
    have no : y ∉ sites r.residual := by
      intro h
      have lo := r.two y h
      have used : r.residual.neighborFinset y ⊆ Z.filter (Q.Adj y) :=
        fun _ hz => mem_filter.mpr ⟨sub (neighbors_in _ _ hz),r.sub ((mem_neighborFinset _ _ _).mp hz)⟩
      have b := card_le_card used
      rw [card_neighborFinset_eq_degree] at b
      rw [into_card] at one
      omega
    have none : into r.residual Z y = 0 := by
      rw [into_card,show Z.filter (r.residual.Adj y) = ∅ from eq_empty_of_forall_notMem
        fun _ h => no (member (mem_filter.mp h).2),card_empty,Nat.cast_zero]
    omega
  have sum := sum_le_sum eight
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_sub_distrib] at sum
  change _ ≤ mass Q Z + 7*(mass Q Z - mass r.residual Z) at sum
  rw [mass_of_sites sub] at sum
  have h := r.sixty
  change (Z.card : ℤ) + 105 ≤ mass Q Z
  omega

end
end Erdos151.GeneralLower.Order27
