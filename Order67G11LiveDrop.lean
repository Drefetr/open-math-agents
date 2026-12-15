import Order67G11Live
import Order67G11CoreCut
import Order67G11CoreSizeNineteen
import Order67Generalisation10RootLunaCore
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! A potential for a sequence of deletions until the surviving marked
graph is colourable. Every vertex currently in the union of critical
supports contributes one plus its internal marked degree above eight. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def liveExcess : Nat :=
  ∑ v ∈ live G R, (insideMarked G (live G R) v - 8)

noncomputable def liveEnergy : Nat := (live G R).card + liveExcess G R

theorem insideMarked_sdiff {S : Finset (Fin n)} (sub : S ⊆ R) (v : Fin n) :
    insideMarked G (R \ S) v + insideMarked G S v = insideMarked G R v := by
  let p := (markedGraph (labelOriginal G)).Adj v
  have eq : (R \ S).filter p = R.filter p \ S.filter p := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  change ((R \ S).filter p).card + (S.filter p).card = (R.filter p).card
  have h := filter_subset_filter p sub
  rw [eq,card_sdiff_of_subset h,Nat.sub_add_cancel (card_le_card h)]

theorem insideMarked_cross (S : Finset (Fin n)) :
    (∑ v ∈ R, insideMarked G S v) = ∑ v ∈ S, insideMarked G R v := by
  simp only [insideMarked,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [adj_comm]

theorem insideMarked_twice :
    (∑ v ∈ R, insideMarked G R v) =
      2 * ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))).edgeFinset.card := by
  let J := (markedGraph (labelOriginal G)).induce (R : Set (Fin n))
  rw [← J.sum_degrees_eq_twice_card_edges,
    sum_subtype R (p := fun z => z ∈ R) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  exact fun v _ => (Generalisation10.RootLuna.induced_degree_eq_card_filter _ R v).symm

theorem liveExcess_add :
    liveExcess G R + 8 * (live G R).card = ∑ v ∈ live G R, insideMarked G (live G R) v := by
  have eq : 8 * (live G R).card = ∑ _v ∈ live G R, 8 := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [liveExcess,eq,← sum_add_distrib]
  exact sum_congr rfl fun _ hx => Nat.sub_add_cancel (live_degree hx)

theorem liveExcess_mono {S : Finset (Fin n)} (sub : S ⊆ R) :
    liveExcess G S + ∑ v ∈ live G R \ live G S, insideMarked G (live G S) v ≤
      liveExcess G R := by
  have h := live_mono G sub
  rw [insideMarked_cross,liveExcess,liveExcess,← sum_add_distrib,
    ← sum_sdiff h (f := fun v => insideMarked G (live G R) v - 8)]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro v hv
  have hs := live_degree hv
  have eq := insideMarked_sdiff G _ h v
  omega

variable {G R} {S : Finset (Fin n)}

/-- The excess of every nonempty surviving family is a positive even number. -/
theorem live_minimum (hne : (live G R).Nonempty) :
    19 ≤ (live G R).card ∧ 2 ≤ liveExcess G R ∧ 21 ≤ liveEnergy G R := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨Q,c,sub,_⟩ := mem_live.mp hv
  have lo := c.nineteen.trans (card_le_card (c.live sub))
  obtain ⟨x,hx,dx⟩ := c.large
  have hi := dx.trans (c.degree_inside (c.live sub) x)
  have pos : 1 ≤ liveExcess G R := by
    unfold liveExcess
    exact le_trans (show 1 ≤ insideMarked G (live G R) x - 8 by omega)
      (single_le_sum (f := fun y => insideMarked G (live G R) y - 8)
        (fun _ _ => Nat.zero_le _) (c.live sub hx))
  have count := liveExcess_add G R
  rw [insideMarked_twice] at count
  unfold liveEnergy
  omega

private theorem small_cut_arithmetic (c e x : Nat) (hc : c ≤ 10) (hc' : 1 ≤ c)
    (hedge : e ≤ (c ^ 2 - (c % 3) ^ 2) * (3 - 1) / (2 * 3) + (c % 3).choose 2)
    (hdeg : 8 * c ≤ 2 * e + x) :
    (if c = 1 then 9 else if c = 2 then 16 else 21) ≤ c + x := by
  have chk : ∀ k : Fin 11, let a := k.val
    (if a = 0 then 0 else if a = 1 then 9 else if a = 2 then 16 else 21) +
      2 * ((a ^ 2 - (a % 3) ^ 2) * (3 - 1) / (2 * 3) + (a % 3).choose 2) ≤ 9 * a := by
    decide +kernel
  have p := chk ⟨c,by omega⟩
  dsimp only at p
  rw [if_neg (by omega : c ≠ 0)] at p
  omega

/-- The cut back to surviving vertices is large. For sets of one to ten
vertices use the exact Turán bound. With more vertices a cut of a single
critical subgraph suffices. -/
theorem live_cut (h4 : G.CliqueFree 4) (sub : S ⊆ R)
    (hne : (live G R \ live G S).Nonempty) :
    let U := live G R \ live G S
    (if U.card = 1 then 9 else if U.card = 2 then 16 else if U.card ≤ 10 then 21 else 19) ≤
      U.card + ∑ x ∈ U, insideMarked G (live G S) x := by
  intro U
  have pos : 1 ≤ U.card := card_pos.mpr hne
  by_cases small : U.card ≤ 10
  · rw [if_pos small]
    let M := markedGraph (labelOriginal G)
    let J := M.induce (U : Set (Fin n))
    have m4 := h4.anti (show M ≤ G from fun _ _ h => h.1)
    have four : J.CliqueFree (3+1) := m4.comap (Embedding.induce _).isContained
    have tur := four.card_edgeFinset_le
    change J.edgeFinset.card ≤ (Fintype.card U ^ 2 - (Fintype.card U % 3) ^ 2) *
      (3-1) / (2*3) + (Fintype.card U % 3).choose 2 at tur
    rw [Fintype.card_coe] at tur
    apply small_cut_arithmetic _ _ _ small pos tur
    rw [← insideMarked_twice,← sum_add_distrib]
    have h := live_mono G sub
    have eq : 8 * U.card = ∑ _v ∈ U, 8 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [eq]
    apply sum_le_sum
    intro v hv
    rw [insideMarked_sdiff G _ h]
    exact live_degree (mem_sdiff.mp hv).1
  rw [if_neg (by omega : U.card ≠ 1),if_neg (by omega : U.card ≠ 2),if_neg small]
  by_cases large : 19 ≤ U.card
  · exact large.trans (Nat.le_add_right _ _)
  obtain ⟨v,hv⟩ := hne
  obtain ⟨Q,c,hR,av⟩ := mem_live.mp (mem_sdiff.mp hv).1
  have cut := c.cut_eight U ⟨v,hv,av⟩ ((Nat.lt_of_not_ge large).trans_le c.nineteen)
  have cross : 8 ≤ ∑ x ∈ U, insideMarked G (live G S) x := by
    apply cut.trans
    apply sum_le_sum
    intro w _
    apply card_le_card
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    have wy := (Q.mem_neighborFinset _ _).mp a
    have h := c.live hR (active_of_adj wy)
    exact mem_filter.mpr ⟨Classical.byContradiction (fun no => b (mem_sdiff.mpr ⟨h,no⟩)),c.sub wy⟩
  omega

theorem liveEnergy_drop (h4 : G.CliqueFree 4) (sub : S ⊆ R)
    (hne : (live G R \ live G S).Nonempty) :
    let c := (live G R \ live G S).card
    liveEnergy G S + (if c = 1 then 9 else if c = 2 then 16 else if c ≤ 10 then 21 else 19) ≤ liveEnergy G R := by
  intro c
  have cut := live_cut h4 sub hne
  have mono := liveExcess_mono G R sub
  have h := live_mono G sub
  have eq : c + (live G S).card = (live G R).card := by
    unfold c
    rw [card_sdiff_of_subset h,Nat.sub_add_cancel (card_le_card h)]
  dsimp only at cut
  unfold c at eq ⊢
  unfold liveEnergy
  omega

#print axioms live_minimum
#print axioms live_cut
#print axioms liveEnergy_drop
end Erdos151.Order67.G11Core
