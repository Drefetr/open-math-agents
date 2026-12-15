import Order67G11TenRootCommon
import Order67G11TriangleSevenBase

/-! Incidence bounds in the complement of the zero-contact graph. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph TriangleSeven
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x u v : V}

theorem small_mem : u ∈ link G x v ↔ u ∈ Z G x ∧ u ≠ v ∧ ¬ G.Adj v u := by
  simp only [link, mem_filter, mem_erase]; tauto

private theorem link_swap (hv : v ∈ Z G x) (hu : u ∈ link G x v) : v ∈ link G x u := by
  obtain ⟨_,ne,na⟩ := small_mem.mp hu
  exact small_mem.mpr ⟨hv,Ne.symm ne,fun e => na e.symm⟩

theorem link_as_nb (G : SimpleGraph V) (x v : V) :
    link G x v = nb Gᶜ (Z G x) v := by
  ext u
  simp only [small_mem,mem_nb,SimpleGraph.compl_adj]
  rw [ne_comm]

theorem small_cross {A B : Finset V} (sa : A ⊆ Z G x) (sb : B ⊆ Z G x)
    (many : ∀ v ∈ A, 4 ≤ (link G x v ∩ B).card) {d : Nat}
    (bound : ∀ u ∈ B, h G x u ≤ d) :
    4*A.card ≤ d*B.card := by
  have lo := sum_le_sum (s:=A) (f:=fun _ => 4) (g:=dg Gᶜ B) (fun v hv => by
    have e : link G x v ∩ B = nb Gᶜ B v := by
      ext u; rw [link_as_nb,mem_inter,mem_nb,mem_nb]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨sb a.1,a.2⟩,a.1⟩⟩
    rw [dg,← e];exact many v hv)
  have hi := sum_le_sum (s:=B) (f:=dg Gᶜ A) (g:=fun _ => d) (fun u hu => by
    have b := bound u hu
    rw [h,link_as_nb] at b
    exact (dg_mono sa).trans b)
  rw [sum_const,smul_eq_mul,mul_comm] at lo hi
  exact lo.trans ((arcs_comm Gᶜ A B).le.trans hi)

theorem coarse_weight (positive : ∀ v ∈ Z G x, 1 ≤ a G x v)
    (bound : ∀ v ∈ Z G x, h G x v ≤ 6)
    (many : ∀ v ∈ Z G x, h G x v = 6 →
      4 ≤ ((link G x v).filter fun u => 2 ≤ a G x u).card) :
    3*W G x ≤ 13*((Z G x).card : Int) := by
  let A := (Z G x).filter fun v => h G x v = 6
  let B := (Z G x).filter fun v => 2 ≤ a G x v
  have ab : 4*A.card ≤ 6*B.card := by
    refine small_cross (G:=G) (x:=x) (filter_subset _ _) (filter_subset _ _) ?_
      (fun u hu => bound _ (mem_filter.mp hu).1)
    intro v hv
    obtain ⟨z,e⟩ := mem_filter.mp hv
    exact (many v z e).trans (card_le_card fun u hu => by
      obtain ⟨i,j⟩ := mem_filter.mp hu
      exact mem_inter.mpr ⟨i,mem_filter.mpr ⟨(small_mem.mp i).1,j⟩⟩)
  have each (v) (hv : v ∈ Z G x) : w G x v + (if 2 ≤ a G x v then (1:Int) else 0) ≤
      4 + (if h G x v = 6 then (1:Int) else 0) := by
    have := positive v hv
    have := bound v hv
    unfold w;split_ifs <;> omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at t
  have c : A.card ≤ (Z G x).card := card_le_card (filter_subset _ _)
  change W G x + (B.card:Int) ≤ _ + (A.card:Int) at t
  omega

namespace SmallInfo
noncomputable def peaks (G : SimpleGraph V) (x : V) :=
  (Z G x).filter fun u => h G x u = 6 ∧ a G x u = 1
noncomputable def loss (G : SimpleGraph V) (x : V) :=
  (Z G x).filter fun u => h G x u ≤ 5 ∧ 2 ≤ a G x u

variable (info : SmallInfo G x)
include info

theorem four_loss (hv : v ∈ peaks G x) :
    4 ≤ (link G x v ∩ loss G x).card := by
  obtain ⟨z,e,f⟩ := mem_filter.mp hv
  refine (info.many v z e).trans (card_le_card ?_)
  intro u hu
  obtain ⟨i,j⟩ := mem_filter.mp hu
  have uz := (small_mem.mp i).1
  refine mem_inter.mpr ⟨i,mem_filter.mpr ⟨uz,?_,j⟩⟩
  by_contra! bad
  have := (info.prism u uz (le_antisymm (info.bound u uz) bad) j v (link_swap z i)).1
  omega

theorem peak_cross : 4*(peaks G x).card ≤ 5*(loss G x).card :=
  small_cross (filter_subset _ _) (filter_subset _ _) (fun _ hv => info.four_loss hv)
    (fun _ hu => (mem_filter.mp hu).2.1)

end SmallInfo
#print axioms coarse_weight
end Erdos151.Order67.G11.PureAnchor.Ten
