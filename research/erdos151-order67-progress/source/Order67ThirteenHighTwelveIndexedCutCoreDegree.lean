import Order67ThirteenHighTwelveTwoCoreColumns

/-! A core vertex's total degree splits into internal and selected contacts. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

theorem indexed_cut_core_total_contacts {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (i : Fin r) :
    contacts (indexedCut hw B m) univ (outsideCutLabel hw i) =
      ((univ : Finset (Fin r)).filter (B.Adj i)).card +
      contacts (indexedCut hw B m) ((univ : Finset (Fin w)).image (insideLabel hw)) (outsideCutLabel hw i) := by
  let F := indexedCut hw B m
  let S := (univ : Finset (Fin w)).image (insideLabel hw)
  let v := outsideCutLabel hw i
  let N := (univ : Finset (Fin 13)).filter (F.Adj v)
  have h1 : N \ S = ((univ : Finset (Fin 13)) \ S).filter (F.Adj v) := by
    ext z
    simp [N,and_comm,and_left_comm,and_assoc]
  have h2 : N ∩ S = S.filter (F.Adj v) := by
    ext z
    simp [N,and_comm]
  have hcore : (((univ : Finset (Fin 13)) \ S).filter (F.Adj v)).card =
      ((univ : Finset (Fin r)).filter (B.Adj i)).card := by
    change (((univ : Finset (Fin 13)) \ (univ.image (insideLabel hw))).filter
      ((indexedCut hw B m).Adj (outsideCutLabel hw i))).card = _
    rw [indexed_cut_omitted_labels,filter_image]
    have hinj : Function.Injective (outsideCutLabel hw) := by
      intro a b hab
      apply Sum.inl.inj
      exact (cutIndex hw).injective hab
    rw [card_image_of_injective _ hinj]
    apply congrArg Finset.card
    ext k
    simp only [mem_filter,mem_univ,true_and]
    exact indexedCut_adj_label hw B m _ _
  have hp := card_sdiff_add_card_inter N S
  rw [h1,h2,hcore] at hp
  change N.card = ((univ : Finset (Fin r)).filter (B.Adj i)).card + (S.filter (F.Adj v)).card
  exact hp.symm

#print axioms indexed_cut_core_total_contacts
end Erdos151.Order67.RankTwelveSupport
