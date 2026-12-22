import Order67ThirteenHighTwelveIndexedCutCoreContacts

namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

theorem indexed_cut_selected_contacts {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (j : Fin w) :
    contacts (indexedCut hw B m) univ (insideLabel hw j) =
      ((univ : Finset (Fin r)).filter fun (i : Fin r) => (m j).testBit i.val = true).card := by
  symm
  change _ = ((univ : Finset (Fin 13)).filter ((indexedCut hw B m).Adj (insideLabel hw j))).card
  apply card_bij (s := (univ : Finset (Fin r)).filter (fun i => (m j).testBit i.val = true))
    (t := (univ : Finset (Fin 13)).filter ((indexedCut hw B m).Adj (insideLabel hw j)))
    (fun i _ => outsideCutLabel hw i)
  · intro i hi
    have hb := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    exact (indexedCut_adj_label hw B m _ _).mpr hb
  · intro i hi k hk he
    apply Sum.inl.inj
    exact (cutIndex hw).injective he
  · intro z hz
    have hzAdj := (mem_filter.mp hz).2
    obtain ⟨u,rfl⟩ := (cutIndex hw).surjective z
    cases u with
    | inl i =>
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      exact (indexedCut_adj_label hw B m _ _).mp hzAdj
    | inr k =>
      have hf := (indexedCut_adj_label hw B m _ _).mp hzAdj
      exact False.elim hf


#print axioms indexed_cut_selected_contacts
end Erdos151.Order67.RankTwelveSupport
