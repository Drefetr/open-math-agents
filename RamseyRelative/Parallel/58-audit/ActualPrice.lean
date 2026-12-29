import ExtensionGraph
import SidePrice

/-!
An interval for the price on a finite side, expressed entirely in terms
of actual graphs. Only final old–old edge differences are counted.
-/

namespace Price58.Graph
open Finset
open scoped symmDiff

variable {U : Type} [Fintype U] [DecidableEq U]

/-- The original graph attains cap C. It gains two sites without edits.
Every triangle-free gain of three sites at cap C costs more than h.
An explicit star deletion realizes a gain of three at cost exactly r. -/
def ActualPrice (H : Graph U) (C h r : ℕ)
    (c : U) (L : Finset U) (R : Fin 3 → Finset U) : Prop :=
  H.TriangleFree ∧ H.Cap C ∧ (∃ t, H.Free t ∧ t.card = C) ∧
  (H.extend joined (fun i => R i.castSucc)).TriangleFree ∧
  (H.extend joined (fun i => R i.castSucc)).Cap C ∧
  (∀ G : Graph (U ⊕ Fin 3), G.TriangleFree → G.Cap C →
    h < (H.edgeSet ∆ G.oldPart.edgeSet).card) ∧
  c ∉ L ∧ L.card = r ∧ (∀ x ∈ L, H.adj c x) ∧ R 2 = insert c L ∧
  ∃ G : Graph (U ⊕ Fin 3), G.TriangleFree ∧ G.Cap C ∧
    G.sitePart = triple ∧ G.crossRow = R ∧
    (H.edgeSet ∆ G.oldPart.edgeSet).card = r ∧
    H.edgeSet ∆ G.oldPart.edgeSet = L.image (fun x => ({c,x} : Finset U)) ∧
    ∀ x y, G.oldPart.adj x y ↔ H.adj x y ∧ ¬ (x = c ∧ y ∈ L) ∧ ¬ (y = c ∧ x ∈ L)

theorem Price.actual {H : Graph U} {C h r : ℕ} {c : U} {L : Finset U}
    {R : Fin 3 → Finset U} (p : H.Price C h r c L R) : H.ActualPrice C h r c L R := by
  obtain ⟨cap,attain,pair,lower,hc,size,edges,row,K,cost,upper,erased⟩ := p
  obtain ⟨pairTri,pairCap⟩ := extension_iff.mp pair
  obtain ⟨starTri,starCap⟩ := extension_iff.mp upper
  have count : (L.image fun x => ({c,x} : Finset U)).card = r := by
    rw [card_image_of_injOn, size]
    intro x hx y hy eq
    change ({c,x} : Finset U) = {c,y} at eq
    have e : x ∈ ({c,y} : Finset U) := by rw [← eq]; simp
    exact mem_singleton.mp ((mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem hx hc))
  have sub : L.image (fun x => ({c,x} : Finset U)) ⊆ H.edgeSet ∆ K.edgeSet := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_symmDiff.mpr (.inl ⟨pair_mem_edgeSet.mpr (edges x hx),
      fun m => ((erased c x).mp (pair_mem_edgeSet.mp m)).2.1 ⟨rfl,hx⟩⟩)
  have eq := eq_of_subset_of_card_le sub ((affordable_iff.mp cost).trans_eq count.symm)
  refine ⟨pair.old,cap,attain,pairTri,pairCap,?_,hc,size,edges,row,
    K.extend triple R,starTri,starCap,rfl,?_,(congrArg card eq.symm).trans count,eq.symm,erased⟩
  · intro G tri ok
    by_contra! cheap
    obtain ⟨J,T,A,bound,ext⟩ := (repair_iff H (Fin 3) C h).mpr ⟨G,cheap,tri,ok⟩
    exact lower J bound T A ext
  · funext i
    ext x
    classical
    rw [crossRow, mem_filter, and_iff_right (mem_univ _)]
    rfl

end Price58.Graph
