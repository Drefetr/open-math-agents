import Order67TriangleFreeAtlasFiniteCheck
import Order67OrdinaryMissedSetTransfer

/-! Hereditary insertion of an ordinary graph subject to clique, independence and safety bounds. -/
namespace Erdos151.Order67.ResidualAtlas
open Finset SimpleGraph
open scoped Classical

def Model {n : Nat} (F : SimpleGraph (Fin n)) : Prop :=
  F.CliqueFree 4 ∧ (∀ I : Finset (Fin n), F.IsIndepSet I → I.card≤3) ∧
    ∀ T, Safe F T → T.card≤4

theorem model_of_embedding {m n : Nat} {G : SimpleGraph (Fin n)} {F : SimpleGraph (Fin m)}
    (e : F ↪g G) (h : Model G) : Model F := by
  obtain ⟨hf,hi,hs⟩ := h
  have hEq : G.comap e.toEmbedding = F := by ext x y; exact e.map_rel_iff
  refine ⟨hf.comap e.isContained, ?_, ?_⟩
  · intro I hI
    have hM : G.IsIndepSet (I.map e.toEmbedding) := by
      intro x hx y hy hne hadj
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact hI hu hv (fun he => hne (congrArg e he)) (e.map_rel_iff.mp hadj)
    simpa only [card_map] using hi _ hM
  · intro T hT
    have hC : Safe (G.comap e.toEmbedding) T := by rwa [hEq]
    simpa only [card_map] using hs _ (safe_map_comap e.toEmbedding hC)

def Covers (n : Nat) (level : Array (Array Nat)) : Prop :=
  ∀ G : SimpleGraph (Fin n), Model G →
    ∃ i : Fin level.size, Nonempty (G ≃g atlasGraphOfRows (n:=n) level[i])

private def extendEquiv {n : Nat} (e : Fin n ≃ Fin n) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv := by intro i; cases i using Fin.lastCases <;> simp
  right_inv := by intro i; cases i using Fin.lastCases <;> simp

theorem atlas_mask_representation {n : Nat} (T : Finset (Fin n)) :
    ∃ k : Fin (2^n), atlasMaskOfNat n k.val=T := by
  let word := BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i∈T))
  refine ⟨⟨word.toNat,by simpa [word] using word.isLt⟩,?_⟩
  ext i
  simp only [atlasMaskOfNat,mem_filter,mem_univ,true_and]
  change word.getLsbD i.val = true ↔ i∈T
  rw [show word=BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j∈T)) from rfl,
    BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD]

theorem covers_step {n : Nat} {level next : Array (Array Nat)} (old : Covers n level)
    (step : ∀ i : Fin level.size, ∀ k : Fin (2^n),
      let B := atlasInsertGraph (atlasGraphOfRows (n:=n) level[i]) (atlasMaskOfNat n k.val)
      Model B → ∃ j : Fin next.size, Nonempty (B ≃g atlasGraphOfRows (n:=n+1) next[j])) :
    Covers (n+1) next := by
  intro G hG
  let P := G.comap Fin.castSuccEmb
  have hP := model_of_embedding (Embedding.comap Fin.castSuccEmb G) hG
  obtain ⟨i,⟨iso⟩⟩ := old P hP
  let e := iso.symm.toEquiv
  let M := univ.filter fun t : Fin n => G.Adj ((e t).castSucc) (Fin.last n)
  let B := atlasInsertGraph (atlasGraphOfRows (n:=n) level[i]) M
  let f : B ≃g G := {
    toEquiv := extendEquiv e
    map_rel_iff' := by
      intro a b
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => simp [B,atlasInsertGraph,atlasLastAdj,extendEquiv]
        | cast v => simp [B,atlasInsertGraph,atlasLastAdj,extendEquiv,M,adj_comm]
      | cast u =>
        cases b using Fin.lastCases with
        | last => simp [B,atlasInsertGraph,atlasLastAdj,extendEquiv,M]
        | cast v =>
          have h : P.Adj (iso.symm u) (iso.symm v) ↔ (atlasGraphOfRows (n:=n) level[i]).Adj u v :=
            iso.symm.map_rel_iff
          change G.Adj ((iso.symm u).castSucc) ((iso.symm v).castSucc) ↔ (atlasGraphOfRows (n:=n) level[i]).Adj u v at h
          simp only [extendEquiv,B,Equiv.coe_fn_mk,Fin.lastCases_castSucc,atlasInsertGraph,atlasLastAdj]
          exact h }
  obtain ⟨k,hk⟩ := atlas_mask_representation M
  have h := step i k
  rw [hk] at h
  obtain ⟨j,⟨t⟩⟩ := h (model_of_embedding f.toEmbedding hG)
  exact ⟨j,⟨f.symm.trans t⟩⟩

#print axioms model_of_embedding
#print axioms atlas_mask_representation
#print axioms covers_step
end Erdos151.Order67.ResidualAtlas
