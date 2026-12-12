import Order67ThirteenHighTwelveAfterIsolationOneMarkSupport

/-! Five-vertex supports about degree-four roots in the one-mark graph. -/
namespace Erdos151.Order67.AfterIsolation.OneMarkCut

open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open scoped Classical

structure Supports (G : SimpleGraph (Fin 67)) (X A B : Finset (Fin 67)) where
  T : Fin 67 → Finset (Fin 67)
  aSub : A ⊆ X
  bSub : B ⊆ X
  typesDisjoint : Disjoint A B
  supportSub : ∀ u ∈ A, T u ⊆ X
  supportTypes : ∀ u ∈ A, T u ⊆ A ∪ B
  independent : ∀ u ∈ A, G.IsIndepSet (T u)
  rootOut : ∀ u ∈ A, u ∉ T u
  width : ∀ u ∈ A, (T u).card = 5
  countB : ∀ u ∈ A, (B ∩ T u).card = 2
  rootDegree : ∀ u ∈ A, bareContacts G X u = 4
  bDegree : ∀ u ∈ B, bareContacts G X u = 2
  keeps : ∀ u ∈ A, X.filter (Bare G u) ⊆ T u
  outside : ∀ u ∈ A, ∀ y ∈ (X \ T u).erase u, bareContacts G (T u) y = 2

namespace Supports

variable {G : SimpleGraph (Fin 67)} {X A B : Finset (Fin 67)} (s : Supports G X A B)

noncomputable def neighbors (_ : Supports G X A B) (u : Fin 67) : Finset (Fin 67) := X.filter (Bare G u)

private theorem mate_exists {u : Fin 67} (hu : u ∈ A) :
    ∃ m, s.T u \ s.neighbors u = {m} := by
  apply card_eq_one.mp
  have hN : (s.neighbors u).card = 4 := s.rootDegree u hu
  rw [card_sdiff_of_subset (show s.neighbors u ⊆ s.T u from s.keeps u hu),s.width u hu,hN]

noncomputable def mate (u : Fin 67) (hu : u ∈ A) : Fin 67 := (s.mate_exists hu).choose

theorem mate_spec {u : Fin 67} (hu : u ∈ A) :
    s.T u \ s.neighbors u = {s.mate u hu} := (s.mate_exists hu).choose_spec

theorem mate_mem {u : Fin 67} (hu : u ∈ A) : s.mate u hu ∈ s.T u \ s.neighbors u :=
  (s.mate_spec hu).symm ▸ mem_singleton_self _

theorem support_eq {u : Fin 67} (hu : u ∈ A) : s.T u = insert (s.mate u hu) (s.neighbors u) := by
  ext y
  constructor
  · intro hy
    by_cases hyN : y ∈ s.neighbors u
    · exact mem_insert_of_mem hyN
    · have h : y ∈ {s.mate u hu} := s.mate_spec hu ▸ mem_sdiff.mpr ⟨hy,hyN⟩
      exact mem_insert.mpr (Or.inl (mem_singleton.mp h))
  · intro hy
    rcases mem_insert.mp hy with rfl | hyN
    · exact (mem_sdiff.mp (s.mate_mem hu)).1
    · exact s.keeps u hu hyN

theorem adjacent_intersection {u v y : Fin 67} (hu : u ∈ A) (hv : v ∈ A) (huv : Bare G u v)
    (hyu : y ∈ s.T u) (hyv : y ∈ s.T v) : y = s.mate u hu ∧ y = s.mate v hv := by
  have huvN : v ∈ s.neighbors u := mem_filter.mpr ⟨s.aSub hv,huv⟩
  have hvuN : u ∈ s.neighbors v := mem_filter.mpr ⟨s.aSub hu,flipBare huv⟩
  have hyuN : y ∉ s.neighbors u := fun h =>
    let hb := (mem_filter.mp h).2
    s.independent v hv (s.keeps v hv hvuN) hyv hb.1.ne hb.1
  have hyvN : y ∉ s.neighbors v := fun h =>
    let hb := (mem_filter.mp h).2
    s.independent u hu (s.keeps u hu huvN) hyu hb.1.ne hb.1
  exact ⟨mem_singleton.mp (s.mate_spec hu ▸ mem_sdiff.mpr ⟨hyu,hyuN⟩),
    mem_singleton.mp (s.mate_spec hv ▸ mem_sdiff.mpr ⟨hyv,hyvN⟩)⟩

theorem b_neighbors_subset {u b : Fin 67} (hu : u ∈ A) (hb : b ∈ B) (hbT : b ∉ s.T u) :
    s.neighbors b ⊆ s.T u := by
  have hbu : b ≠ u := fun h => Finset.disjoint_left.mp s.typesDisjoint hu (h ▸ hb)
  have h := s.outside u hu b (mem_erase.mpr ⟨hbu,mem_sdiff.mpr ⟨s.bSub hb,hbT⟩⟩)
  have hSub : (s.T u).filter (Bare G b) ⊆ s.neighbors b := filter_subset_filter _ (s.supportSub u hu)
  have he : (s.T u).filter (Bare G b) = s.neighbors b :=
    eq_of_subset_of_card_le hSub ((s.bDegree b hb).trans h.symm).le
  exact he ▸ filter_subset _ _

theorem adjacent_b_cover {u v : Fin 67} (hu : u ∈ A) (hv : v ∈ A) (huv : Bare G u v) :
    B = (B ∩ s.T u) ∪ (B ∩ s.T v) := by
  apply Subset.antisymm _ (union_subset inter_subset_left inter_subset_left)
  intro b hb
  by_contra hn
  have hbU : b ∉ s.T u := fun h => hn (mem_union_left _ (mem_inter.mpr ⟨hb,h⟩))
  have hbV : b ∉ s.T v := fun h => hn (mem_union_right _ (mem_inter.mpr ⟨hb,h⟩))
  have hSub : s.neighbors b ⊆ {s.mate u hu} := fun y hy => mem_singleton.mpr
    (s.adjacent_intersection hu hv huv (s.b_neighbors_subset hu hb hbU hy) (s.b_neighbors_subset hv hb hbV hy)).1
  have hBound := card_le_card hSub
  rw [card_singleton,show (s.neighbors b).card = 2 from s.bDegree b hb] at hBound
  omega

include s in
theorem exists_a_neighbor {u : Fin 67} (hu : u ∈ A) : ∃ v ∈ A, Bare G u v := by
  by_contra! hNo
  have hS : s.neighbors u ⊆ B ∩ s.T u := by
    intro v hv
    have hvT := s.keeps u hu hv
    have hvB := (mem_union.mp (s.supportTypes u hu hvT)).resolve_left (fun hvA => hNo v hvA (mem_filter.mp hv).2)
    exact mem_inter.mpr ⟨hvB,hvT⟩
  have h := card_le_card hS
  rw [show (s.neighbors u).card = 4 from s.rootDegree u hu,s.countB u hu] at h
  omega

#print axioms mate_spec
#print axioms adjacent_intersection
#print axioms adjacent_b_cover
#print axioms exists_a_neighbor
end Supports
end Erdos151.Order67.AfterIsolation.OneMarkCut
