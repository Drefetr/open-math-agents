import Order67ThirteenHighTwelveEightTenSupportBudget

/-! Transfer the graph-side supply inequality to any indexing of the family highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_reindexed_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {n : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (e : Fin n ≃ ↥(eightTenHighs G H)) (d : Fin n → ℕ)
    (hd : ∀ u, d u ≤ max (2 - bareContacts G (eightTenHighs G H) (e u).val)
      (6 - highSupportWidth (Bare G) (eightTenHighs G H) (e u).val)) :
    (∀ u, d u ≤ 2) ∧ ∀ u, 4 * n + (∑ v, d v) + 2 * d u ≤ 45 := by
  let P := eightTenHighs G H
  let D (u : Fin 67) := max (bareContacts G (H \ P) u) (6 - highSupportWidth (Bare G) P u)
  let F := P.biUnion (TwelveHighUpper.exclusiveLows G H)
  let f : Fin n ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  have hMap : univ.map f = P := by
    ext x
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨u,hu⟩ => hu ▸ (e u).property,fun hx => ⟨e.symm ⟨x,hx⟩,by simp [f]⟩⟩
  have hCard := congrArg card hMap
  simp only [card_map,card_univ,Fintype.card_fin] at hCard
  have hPart (u : Fin n) : bareContacts G (H \ P) (f u) = 2 - bareContacts G P (f u) := by
    obtain ⟨_,hc,hb⟩ := mem_filter.mp (e u).property
    obtain ⟨hAdd,hContact⟩ := bare_row_cut (G := G) (H := H) (f u)
    change Erdos151.Order67.ElevenHighThirteen.spokes G H (f u) = 8 at hc
    change bareDegree G (f u) = 10 at hb
    have hPartition := bareContacts_partition (G := G) (I := H) (H := P) (f u)
    have hHP : H ∩ P = P := inter_eq_right.mpr (filter_subset _ _)
    rw [hHP] at hPartition
    omega
  have hD (u : Fin n) : d u ≤ D (f u) := by
    change d u ≤ max (bareContacts G (H \ P) (f u)) _
    rw [hPart]
    exact hd u
  have hSum := sum_le_sum (s := (univ : Finset (Fin n))) (fun u _ => hD u)
  have hEq : (∑ u : Fin n, D (f u)) = ∑ x ∈ P, D x := by rw [← hMap,sum_map]
  rw [hEq] at hSum
  obtain ⟨hEach,hSupply⟩ := rank_twelve_eight_ten_support_budget ctx hH hAlpha
  change ∀ p ∈ P, 4 ≤ highSupportWidth (Bare G) P p ∧ D p ≤ 2 ∧ F.card + 2 * D p ≤ 45 at hEach
  change 4 * P.card + (∑ p ∈ P, D p) ≤ F.card at hSupply
  rw [← hCard] at hSupply
  refine ⟨fun u => (hD u).trans (hEach (f u) (e u).property).2.1,?_⟩
  intro u
  have hu := (hEach (f u) (e u).property).2.2
  have hDu := hD u
  omega

#print axioms rank_twelve_eight_ten_reindexed_budget

open Classical in
theorem high_support_width_reindexed_le {V : Type*} [DecidableEq V] {P : Finset V} {n : ℕ}
    (adj : V → V → Prop) (e : Fin n ≃ P) (u : Fin n) (width : ℕ)
    (hBound : ∀ S : Finset (Fin n), u ∉ S → (∀ q, adj (e u).val (e q).val → q ∈ S) →
      (∀ a ∈ S, ∀ b ∈ S, ¬ adj (e a).val (e b).val) → S.card ≤ width) :
    highSupportWidth adj P (e u).val ≤ width := by
  unfold highSupportWidth
  apply Finset.sup_le
  intro X hX
  simp only [mem_filter,mem_powerset] at hX
  obtain ⟨hSub,hOmit,hKeep,hIndep⟩ := hX
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  let S := univ.filter fun q => f q ∈ X
  have hMap : S.map f = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hq).2
    · intro hx
      let q := e.symm ⟨x,hSub hx⟩
      have hq : f q = x := by simp [f,q]
      exact mem_map.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hq.symm ▸ hx⟩,hq⟩
  have h := hBound S (fun h => hOmit (mem_filter.mp h).2)
    (fun q hq => mem_filter.mpr ⟨mem_univ _,hKeep (mem_filter.mpr ⟨(e q).property,hq⟩)⟩)
    (fun a ha b hb => hIndep (f a) (mem_filter.mp ha).2 (f b) (mem_filter.mp hb).2)
  rw [← hMap,card_map]
  exact h

#print axioms high_support_width_reindexed_le
end Erdos151.Order67
