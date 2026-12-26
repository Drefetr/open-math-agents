import Baseline

/-! Basic walk lemmas extracted verbatim from GeneralLower.lean. -/
namespace Erdos151.GeneralLower.PaidDeletion
open scoped Classical
open Erdos151.General Erdos151.GeneralContactEstimates
variable {n : ℕ} {G : SimpleGraph (Fin n)} {P A B : Finset (Fin n)}
theorem into_mono (F : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : A ⊆ B)
    (x : Fin n) : into F A x ≤ into F B x :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun y _ _ => by unfold incidence; split <;> omega)

theorem into_nonneg (F : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    0 ≤ into F A x :=
  Finset.sum_nonneg fun y _ => by unfold incidence; split <;> omega

theorem mass_erase (F : SimpleGraph (Fin n)) {x : Fin n} (hx : x ∈ P) :
    mass F P = mass F (P.erase x) + 2 * into F P x := by
  have row (y : Fin n) : into F P y = into F (P.erase x) y + incidence F y x :=
    (Finset.sum_erase_add _ _ hx).symm
  have sym (y : Fin n) : incidence F y x = incidence F x y := by
    simp only [incidence, F.adj_comm (u := y) (v := x)]
  have partition : mass F P =
      (∑ y ∈ P.erase x, into F P y) + into F P x :=
    (Finset.sum_erase_add P (into F P) hx).symm
  have sumrow : (∑ y ∈ P.erase x, into F P y) =
      mass F (P.erase x) + into F (P.erase x) x := by
    change _ = (∑ y ∈ P.erase x, into F (P.erase x) y) +
      (∑ y ∈ P.erase x, incidence F x y)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => (row y).trans (by rw [sym]))
  have xx : into F P x = into F (P.erase x) x := by
    simpa [incidence] using row x
  omega

theorem into_card (F : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    into F A x = ((A.filter (F.Adj x)).card : ℤ) := by
  simp [into, incidence]

theorem mass_univ (F : SimpleGraph (Fin n)) : mass F Finset.univ = twice F := by
  simp only [mass, into_card, twice, graphDegree]

theorem liveSet_subset (h : A ⊆ B) : liveSet G A ⊆ liveSet G B := by
  intro x hx
  obtain ⟨ha, Q, w, sub, hit⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h ha, Q, w, fun v hv => h (sub v hv), hit⟩

theorem support_live (x : Fin n) :
    x ∈ (restrict (markedGraph G) (liveSet G A)).support ↔ x ∈ liveSet G A := by
  constructor
  · rintro ⟨y, e⟩
    exact e.2.1
  · intro hx
    obtain ⟨Q, w, sub, y, e⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨y, w.1 e, hx, Finset.mem_filter.mpr ⟨sub y ⟨x,e.symm⟩, Q,w,sub,x,e.symm⟩⟩

theorem restrict_degree {F : SimpleGraph (Fin n)} {x : Fin n} (hx : x ∈ A) :
    graphDegree (restrict F A) x = (A.filter (F.Adj x)).card := by
  unfold graphDegree
  congr 1
  ext y
  simp [restrict, hx, and_comm]

theorem mass_restrict (F : SimpleGraph (Fin n)) :
    mass (restrict F A) Finset.univ = mass F A := by
  unfold mass
  have eq : Finset.univ.filter (· ∈ A) = A := by ext x; simp
  have sumEq : (∑ x ∈ A, into F A x) =
      ∑ x : Fin n, if x ∈ A then into F A x else 0 := by
    rw [← Finset.sum_filter, eq]
  rw [sumEq]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx, into_card, into_card]
    exact_mod_cast restrict_degree (F := F) hx
  · simp [hx, into_card, restrict]

theorem support_card_live :
    order (restrict (markedGraph G) (liveSet G A)) = (liveSet G A).card := by
  unfold order gcount graphSupport
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (SimpleGraph.mem_support (G := restrict (markedGraph G) (liveSet G A))).symm.trans
    (support_live x)

theorem energy_sum :
    energy G A = ∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G A) x - 8) := by
  unfold energy exc
  rw [support_card_live, ← mass_univ, mass_restrict, mass, Finset.sum_sub_distrib]
  simp [mul_comm]

theorem energy_drop (sub : A ⊆ B) :
    energy G B - energy G A = lostWeight G A B +
      cutMass (markedGraph G) (liveSet G A) (liveSet G B \ liveSet G A) := by
  have hl := liveSet_subset (G := G) sub
  have row (x : Fin n) : into (markedGraph G) (liveSet G B) x =
      into (markedGraph G) (liveSet G A) x +
        into (markedGraph G) (liveSet G B \ liveSet G A) x := by
    unfold into
    rw [add_comm, Finset.sum_sdiff hl]
  rw [energy_sum (A := A), energy_sum (A := B)]
  unfold lostWeight cutMass
  have total := Finset.sum_sdiff (f := fun x => into (markedGraph G) (liveSet G B) x - 8) hl
  have same : (∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G B) x - 8)) =
      ∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G A) x - 8 +
        into (markedGraph G) (liveSet G B \ liveSet G A) x) :=
    Finset.sum_congr rfl fun x _ => by rw [row]; omega
  rw [same] at total
  rw [Finset.sum_add_distrib] at total
  omega

theorem liveSet_univ (v : Fin n) : v ∈ liveSet G Finset.univ ↔ active G v := by
  simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨Q,w,_,hv⟩ => ⟨Q,w,hv⟩, fun ⟨Q,w,hv⟩ => ⟨Q,w,fun _ _ => Finset.mem_univ _,hv⟩⟩

theorem energy_root (G : SimpleGraph (Fin n)) :
    energy G Finset.univ = exc (J G) := by
  have e : restrict (markedGraph G) (liveSet G Finset.univ) = J G := by
    ext x y
    change (_ ∧ x ∈ liveSet G Finset.univ ∧ y ∈ liveSet G Finset.univ) ↔
      (_ ∧ active G x ∧ active G y)
    rw [liveSet_univ, liveSet_univ]
  unfold energy
  rw [e]

theorem liveSet_card_step {x : Fin n} (hx : Live G P x) :
    (liveSet G (P.erase x)).card + 1 ≤ (liveSet G P).card := by
  have mem : x ∈ liveSet G P := Finset.mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : liveSet G (P.erase x) ⊆ (liveSet G P).erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1,
      liveSet_subset (Finset.erase_subset x P) hv⟩
  have := Finset.card_le_card sub
  have := Finset.card_erase_add_one mem
  omega

theorem degree_partition {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    graphDegree G x = graphDegree (bare G) x + graphDegree (markedGraph G) x := by
  classical
  have point (y : Fin n) : incidence G x y =
      incidence (bare G) x y + incidence (markedGraph G) x y := by
    by_cases e : G.Adj x y <;> by_cases t : ∃ z, G.Adj z x ∧ G.Adj z y <;>
      simp [incidence, bare, graphBare, markedGraph, e, t]
  have row : (∑ y : Fin n, incidence G x y) =
      ∑ y : Fin n, (incidence (bare G) x y + incidence (markedGraph G) x y) :=
    Finset.sum_congr rfl fun y _ => point y
  rw [Finset.sum_add_distrib] at row
  change into G Finset.univ x = into (bare G) Finset.univ x +
    into (markedGraph G) Finset.univ x at row
  simp only [into_card] at row
  exact_mod_cast row


end Erdos151.GeneralLower.PaidDeletion
