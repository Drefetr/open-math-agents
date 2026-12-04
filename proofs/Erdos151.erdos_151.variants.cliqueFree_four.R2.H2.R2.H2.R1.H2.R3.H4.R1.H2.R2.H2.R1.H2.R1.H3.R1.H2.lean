import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1

namespace ElevenAnchorExchange

open Finset SimpleGraph

def Safe (G : SimpleGraph (Fin 67)) (S : Finset (Fin 67)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬ (G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y)

/-- Remove the two anchor neighbours of the residue and retain its five vertices.
An anchor adjacent to every residual vertex witnesses that no residual edge
is bare in the ambient graph. -/
theorem eleven_anchor_five_residual_exchange
    {G : SimpleGraph (Fin 67)} {I R : Finset (Fin 67)} {a b : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hDis : Disjoint I R) (hFive : R.card = 5)
    (hLinks : ∀ r ∈ R, ∀ x ∈ I, G.Adj r x → x = a ∨ x = b)
    (hCommon : ∀ r ∈ R, G.Adj a r)
    (hTri : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) :
    ∃ S : Finset (Fin 67), S.card = 14 ∧ Safe G S := by
  classical
  let J := (I.erase a).erase b
  have hJ (x : Fin 67) (hx : x ∈ J) : x ∈ I ∧ x ≠ a ∧ x ≠ b := by
    obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    obtain ⟨hxa, hxI⟩ := mem_erase.mp hx'
    exact ⟨hxI, hxa, hxb⟩
  have hMiss {x y : Fin 67} (hx : x ∈ J) (hy : y ∈ J ∪ R) : ¬ G.Adj x y := by
    intro hxy
    obtain hyJ | hyR := mem_union.mp hy
    · exact hI (hJ x hx).1 (hJ y hyJ).1 hxy.ne hxy
    · exact (hLinks y hyR x (hJ x hx).1 hxy.symm).elim (hJ x hx).2.1 (hJ x hx).2.2
  refine ⟨J ∪ R, ?_, ?_⟩
  · have hJR : Disjoint J R := hDis.mono_left (fun x hx => (hJ x hx).1)
    have hb' : b ∈ I.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    rw [card_union_of_disjoint hJR, hFive]
    change ((I.erase a).erase b).card + 5 = 14
    rw [card_erase_of_mem hb', card_erase_of_mem ha, hSize]
  · constructor
    · intro x hx y hy z hz
      rintro ⟨hxy, hxz, hyz⟩
      obtain hxJ | hxR := mem_union.mp hx
      · exact hMiss hxJ hy hxy
      obtain hyJ | hyR := mem_union.mp hy
      · exact hMiss hyJ hz hyz
      obtain hzJ | hzR := mem_union.mp hz
      · exact hMiss hzJ hx hxz.symm
      exact hTri x hxR y hyR z hzR ⟨hxy, hxz, hyz⟩
    · intro x hx y hy
      rintro ⟨hxy, hBare⟩
      obtain hxJ | hxR := mem_union.mp hx
      · exact hMiss hxJ hy hxy
      obtain hyJ | hyR := mem_union.mp hy
      · exact hMiss hyJ hx hxy.symm
      exact hBare ⟨a, hCommon x hxR, hCommon y hyR⟩

end ElevenAnchorExchange

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro G hK4 I R a b hI hSize ha hb hab hDis hFive hLinks hCommon hTri
  obtain ⟨S, hCard, hSafe⟩ := ElevenAnchorExchange.eleven_anchor_five_residual_exchange
    hI hSize ha hb hab hDis hFive hLinks hCommon hTri
  exact ⟨S, by omega, (Erdos151.Pack_Clique151Pivot_good_iff_free hK4 S).mp hSafe⟩
