import Order67TenAnchorCross
import Order67TenAnchorLinkCaps
import Order67TenAnchorSizeTwoCost
import Order67TriangleFreeTwelveLowAtlasPhysical
import Mathlib.Data.Finset.Sort

/-! A three-private group with ten crossings leaves a labeled eight-vertex side. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_three_private_forced_pair {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a u v w z : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 3)
    (hu : u ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hv : v ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hw : w ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z)
    (hwu : ¬ G.Adj w u) (hwv : ¬ G.Adj w v) :
    ∃ b ∈ I.erase a, G.Adj u b ∧ G.Adj v b := by
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let S : Finset (Fin 67) := {w, u, v}
  by_contra hNone
  have hSafePair : Safe G ({u, v} : Finset (Fin 67)) := by
    apply safe_insert (safe_of_independent (S := {v}) (by simp))
    · intro x hx hBare
      obtain rfl := mem_singleton.mp hx
      exact hBare.2 ⟨z, huz.symm, hvz.symm⟩
    · intro x hx y hy hTriangle
      obtain rfl := mem_singleton.mp hx
      obtain rfl := mem_singleton.mp hy
      exact G.irrefl hTriangle.2.2
  have hSafe : Safe G S := by
    apply safe_insert hSafePair
    · intro b hb hBare
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hwu hBare.1
      · exact hwv hBare.1
    · intro b hb c _ hTriangle
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hwu hTriangle.1
      · exact hwv hTriangle.1
  have hSub : S ⊆ T := insert_subset hw (insert_subset hu (singleton_subset_iff.mpr hv))
  have hRetained (x : Fin 67) (hx : x ∈ S) (y : Fin 67) (hy : y ∈ S) (b : Fin 67)
      (hb : b ∈ I.erase a) : ¬ (G.Adj x y ∧ G.Adj x b ∧ G.Adj y b) := by
    intro hTriangle
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact G.irrefl hTriangle.1
      | exact hwu hTriangle.1
      | exact hwv hTriangle.1
      | exact hwu hTriangle.1.symm
      | exact hwv hTriangle.1.symm
      | exact hNone ⟨b, hb, hTriangle.2.1, hTriangle.2.2⟩
      | exact hNone ⟨b, hb, hTriangle.2.2, hTriangle.2.1⟩
  have hWNeU : w ≠ u := fun h => hwv (h.symm ▸ huv)
  have hWNeV : w ≠ v := fun h => hwu (h.symm ▸ huv.symm)
  have hSCard : S.card = 3 := by
    dsimp [S]
    rw [card_insert_of_notMem (by simp [hWNeU, hWNeV]),
      card_insert_of_notMem (by simpa using huv.ne), card_singleton]
  have hBudget := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl hSub hSafe hRetained
  change P.card = 3 at hP
  omega

open Classical in
theorem nine_anchor_three_private_untouched_eight_label {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 18)
    (hP : (privateGroup (G := G) I a).card = 3)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 10) :
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    ∃ i : Fin 410, i.val ∈ residualAtlasGood8 ∧ ∃ e : Fin 8 ≃ T,
      ∀ j k, G.Adj (e j).val (e k).val ↔ (atlasGraphOfRows (triangleFreeTwelveOutside i)).Adj j k := by
  dsimp only
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  have hInd (J : Finset (Fin 67)) (hJT : J ⊆ T) (hJ : G.IsIndepSet J) : J.card ≤ 2 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha (P := P) Subset.rfl hJT hJ
    change P.card + J.card + I.card ≤ 14 at h
    change P.card = 3 at hP
    omega
  have hUpper := card_le_eight_of_independent_two hG hInd
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  have hT : T.card = 8 := by omega
  let f : Fin 8 ≃ T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hT)).symm
  let e : Fin 8 ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let H := Gᶜ.comap e
  have hTri : AtlasTriangleFree H := by
    intro j k l hjk hkl hlj
    have hClique : Gᶜ.IsNClique 3 ({e j, e k, e l} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨e j, e k, e l, hjk, Gᶜ.adj_symm hlj, hkl, rfl⟩
    have hSub : ({e j, e k, e l} : Finset (Fin 67)) ⊆ T :=
      insert_subset (f j).property (insert_subset (f k).property (singleton_subset_iff.mpr (f l).property))
    have hSmall := hInd _ hSub (by simpa only [isClique_compl] using hClique.1)
    rw [hClique.2] at hSmall
    omega
  have hGc : (Gᶜ)ᶜ.CliqueFree 4 := by simpa only [compl_compl] using hG
  have hHc : Hᶜ.CliqueFree 4 := hGc.comap (Embedding.complEquiv (Embedding.comap e Gᶜ)).isContained
  obtain ⟨i, hi, ⟨iso⟩⟩ := residual_atlas_cover_8 H hTri hHc
  let lab : Fin 8 ≃ T := iso.symm.toEquiv.trans f
  refine ⟨i, hi, lab, ?_⟩
  intro j k
  have hC : Gᶜ.Adj (lab j).val (lab k).val ↔ (atlasGraphOfRows (triangleFreeTwelveOutside i))ᶜ.Adj j k :=
    iso.symm.map_rel_iff.trans (triangle_free_twelve_outside_complement i hi j k).symm
  obtain rfl | hNe := eq_or_ne j k
  · simp
  have hNe' : (lab j).val ≠ (lab k).val := Subtype.val_injective.ne (lab.injective.ne hNe)
  rw [compl_adj, and_iff_right hNe', compl_adj, and_iff_right hNe] at hC
  simpa only [not_not] using not_congr hC

/-- The support of an anchor in a labeled untouched subset. -/
noncomputable def eightUntouchedSupport (G : SimpleGraph (Fin 67)) {T : Finset (Fin 67)}
    (e : Fin 8 ≃ T) (a : Fin 67) : Finset (Fin 8) := by
  classical
  exact univ.filter fun x => G.Adj a (e x).val

open Classical in
theorem eight_untouched_support_card_le_link {G : SimpleGraph (Fin 67)} {I T : Finset (Fin 67)}
    (hTR : T ⊆ residue (G := G) I) (e : Fin 8 ≃ T) (a : Fin 67) :
    (eightUntouchedSupport G e a).card ≤ (tenAnchorLink (G := G) I a).card := by
  let f := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hSub : (eightUntouchedSupport G e a).map f ⊆ tenAnchorLink (G := G) I a := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨hTR (e j).property, (mem_filter.mp hj).2⟩
  exact (card_map f).symm.trans_le (card_le_card hSub)

open Classical in
theorem eight_untouched_support_usage {G : SimpleGraph (Fin 67)} {I T : Finset (Fin 67)}
    (e : Fin 8 ≃ T) (a : Fin 67) (x : Fin 8) :
    ((I.erase a).sort.map (eightUntouchedSupport G e)).countP (fun S => decide (x ∈ S)) =
      ((ordinaryNeighbors (G := G) I (e x).val).erase a).card := by
  rw [List.countP_map, List.countP_eq_length_filter]
  let L := (I.erase a).sort.filter (fun b => decide (x ∈ eightUntouchedSupport G e b))
  change L.length = _
  have hNodup : L.Nodup := ((I.erase a).sort_nodup _).filter _
  rw [← List.toFinset_card_of_nodup hNodup]
  congr 1
  ext b
  simp only [L, List.mem_toFinset, List.mem_filter, mem_sort, decide_eq_true_eq, eightUntouchedSupport,
    mem_erase, mem_ordinaryNeighbors, mem_filter, mem_univ, true_and, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => G.adj_comm _ _

end Erdos151.Order67
