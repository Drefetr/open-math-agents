import Order67HighCutProjection
import Order67TriangleFreeAtlasEightComplete
import Order67ThirteenHighElevenZeroSixSpokeMixedCrossing

/-! Transport between physical bare high cuts and finite certificates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem mixed_bare_cut_preimage
    {n : ℕ} {e : Fin n ↪ Fin 67} {W T : Finset (Fin 67)}
    (he : univ.map e = W) (hT : T ⊆ W) :
    ((univ : Finset (Fin n)).filter (fun x => e x ∈ T)).map e = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    have hw : x ∈ univ.map e := he.symm ▸ hT hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩

open Classical in
theorem mixed_bare_cut_contacts
    {n : ℕ} {G : SimpleGraph (Fin 67)} {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {e : Fin n ↪ Fin 67}
    (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y)) (R : Finset (Fin n)) (a : Fin n) :
    (R.filter (B.Adj a)).card = bareContacts G (R.map e) (e a) := by
  change (R.filter (B.Adj a)).card = ((R.map e).filter (Bare G (e a))).card
  rw [filter_map,card_map]
  congr 1
  ext x
  simp only [mem_filter,Function.comp_apply]
  exact and_congr_right (fun _ => hAdj a x)

open Classical in
theorem mixed_bare_cut_degree
    {n : ℕ} {G : SimpleGraph (Fin 67)} {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {e : Fin n ↪ Fin 67} {W : Finset (Fin 67)}
    (he : univ.map e = W) (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y)) (a : Fin n) :
    B.degree a = bareContacts G W (e a) := by
  rw [←card_neighborFinset_eq_degree]
  have hEq : B.neighborFinset a = univ.filter (B.Adj a) := by ext x; simp
  rw [hEq,mixed_bare_cut_contacts hAdj,he]

open Classical in
theorem mixed_bare_cover_capacity
    {n : ℕ} {G : SimpleGraph (Fin 67)} {P S : Finset (Fin 67)} {e : Fin n ↪ Fin 67}
    (C : Finset (Fin n)) (hPS : P ⊆ S)
    (hHit : ∀ x ∈ P, ∃ a ∈ C, Bare G x (e a)) :
    P.card ≤ ∑ a ∈ C, bareContacts G S (e a) := by
  have ht (x : Fin 67) (hx : x ∈ P) : 1 ≤ bareContacts G (C.map e) x := by
    obtain ⟨a,ha,h⟩ := hHit x hx
    exact card_pos.mpr ⟨e a,mem_filter.mpr ⟨mem_map.mpr ⟨a,ha,rfl⟩,h⟩⟩
  have hSum := sum_le_sum (s := P) (f := fun _ => 1) ht
  rw [sum_const,smul_eq_mul,mul_one] at hSum
  rw [sum_bareContacts_comm] at hSum
  have hm (x : Fin 67) : bareContacts G P x ≤ bareContacts G S x :=
    card_le_card (filter_subset_filter _ hPS)
  have hBound := hSum.trans (sum_le_sum (s := C.map e) fun x _ => hm x)
  rw [sum_map] at hBound
  exact hBound

open Classical in
theorem mixed_bare_label {n m : ℕ} {G : SimpleGraph (Fin 67)} {W : Finset (Fin 67)}
    (hW : W.card = n) (rows : Array (Array Nat))
    (cover : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B →
      ∃ Q, Q ∈ atlasGraphList (n := n) (m := m) rows ∧ Nonempty (B ≃g Q)) :
    ∃ (i : Fin m) (e : Fin n ↪ Fin 67), univ.map e = W ∧
      ∀ x y, (atlasGraphOfRows (rows[i.val]?.getD #[])).Adj x y ↔ Bare G (e x) (e y) := by
  apply HighCut.label_bare_cut hW
  intro B hB
  obtain ⟨Q,hQ,hBQ⟩ := cover B hB
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hQ
  exact ⟨i,hBQ⟩

end Erdos151.Order67
