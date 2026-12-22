import Order67G11ElevenRootSmallTwin

/-! With no possible pair of rivals each full group needs at least
five hits. All four outsiders must have exactly one anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

namespace Quad
variable (Q : Quad G x)
include Q

theorem minimum : 7 ≤ (full G x).card := by
  have := Q.exact_cost
  have := full_plus_defect G x
  have := Q.four
  have := Q.d
  omega

theorem expense : 5*(full G x).card ≤ ∑ z ∈ Z G x, fullHits G x z := by
  have per (y) (hy : y ∈ full G x) : 5 ≤ spent G x y := by
    have h := Q.no_pairs hy (fun _ hu _ hv r => Q.separate hu hv r)
    rw [Q.four] at h
    omega
  have s := sum_le_sum per
  unfold spent at s
  rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at s
  exact s

theorem sum_payers (hz : z ∈ Z G x) :
    (∑ v ∈ (Z G x).erase z, fullHits G x v) ≤ 3*((full G x).card + 2) := by
  have s := sum_le_sum (s:=(Z G x).erase z) (fun _ hv => (Q.occupied (mem_of_mem_erase hv)).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,Q.four] at s
  exact s

theorem one (hz : z ∈ Z G x) : (A G x z).card = 1 := by
  rcases Q.anchors hz with e|e
  · exact e
  obtain ⟨v,hv,zv,eq⟩ := Q.twin hz e
  have vz := mem_erase.mpr ⟨zv.ne.symm,hv⟩
  have p := sum_le_sum (s:=((Z G x).erase z).erase v)
    (fun _ h => (Q.occupied (mem_of_mem_erase (mem_of_mem_erase h))).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem vz,card_erase_of_mem hz,Q.four] at p
  have t := Q.expense
  rw [← add_sum_erase _ _ hz,← add_sum_erase _ _ vz] at t
  have := (Q.occupied hz).2 e
  have := (Q.occupied hv).2 (eq ▸ e)
  have := Q.minimum
  omega

theorem private_size (hy : y ∈ S G x) : (J G x y).card = m G x y := by
  have e : single G x y = J G x y := filter_eq_self.mpr
    (fun _ hz => (Q.one (mem_filter.mp hz).1).le)
  have q := Q.eq hy
  rw [cost,e] at q
  omega

theorem filled (hz : z ∈ Z G x) : (full G x).card ≤ 8 ∧
    ((full G x).card = 8 → fullHits G x z = 10) := by
  have rem := Q.sum_payers hz
  have t := Q.expense
  rw [← add_sum_erase _ _ hz] at t
  have := (Q.occupied hz).1
  omega

theorem one_common (hz : z ∈ Z G x) (az : z ∈ J G x y)
    (hy : y ∈ S G x) {a} (ha : a ∈ S G x) (ay : a ≠ y) : ¬ G.Adj a z :=
  fun e => ay (card_le_one.mp (Q.one hz).le a (mem_filter.mpr ⟨ha,e⟩) y (mem_A hy az))

theorem one_seen (hz : z ∈ Z G x) (hy : y ∈ S G x) :
    ((J G x y).filter (G.Adj z)).card ≤ 1 := by
  by_contra! many
  have low : 2 ≤ m G x y :=
    le_trans many ((card_le_card (filter_subset _ _)).trans (Q.private_size hy).le)
  have yact : y ∈ activeS G x :=
    mem_sdiff.mpr ⟨hy,fun h => by have := (mem_filter.mp h).2; omega⟩
  have more : 8 ≤ (full G x).card := by
    have rem := sum_le_sum (s:=(S G x).erase y) (fun a _ => show
      1 ≤ (if m G x a = 0 then 1 else 0) + m G x a by split <;> omega)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hy,card_S,Q.d,sum_add_distrib,
      ← card_filter] at rem
    have le : (((S G x).erase y).filter (fun a => m G x a = 0)).card ≤ (full G x).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    have q := Q.exact_cost
    rw [← add_sum_erase _ _ hy,Q.four] at q
    omega
  have eq := (Q.filled hz).2 (by have := (Q.filled hz).1; omega)
  have four : 4 ≤ credit G x z y := by
    have sub : (J G x y).filter (G.Adj z) ⊆ (single G x y).filter (G.Adj z) := by
      refine filter_subset_filter _ ?_
      exact fun _ h => mem_filter.mpr ⟨h,(Q.one (mem_filter.mp h).1).le⟩
    have := card_le_card sub
    unfold credit
    omega
  have each (a) (ha : a ∈ (activeS G x).erase y) :
      2 ≤ 2*(if a ∈ A G x z then 1 else 0) + credit G x z a + 2*hits G x a z := by
    split
    · omega
    next h =>
      by_cases small : credit G x z a ≤ 1
      · obtain ⟨p,hp,zp,_⟩ := Q.cover hz (mem_sdiff.mp (mem_of_mem_erase ha)).1 h small
        have lo : 1 ≤ hits G x a z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,zp⟩⟩
        omega
      omega
  have s := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem yact,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← card_filter] at s
  have le := card_le_card (show (((activeS G x).erase y).filter (· ∈ A G x z)) ⊆
    A G x z from fun _ h => (mem_filter.mp h).2)
  have tot := Q.credits z
  rw [← add_sum_erase _ _ yact] at tot
  have c := (load_le G x z).trans (Q.degree z)
  rw [load,partHits,← add_sum_erase _ _ yact] at c
  have fc := full_count G x
  have := Q.d
  have := (Q.filled hz).1
  have := Q.one hz
  omega

end Quad
end Erdos151.Order67.G11.PureAnchor.Eleven
