import Order67G11TenRootSmallFour

/-! The equality obstructions for ten zero-contact outsiders. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x v : V} (info : SmallInfo G x)
include info

theorem some_double (size : (Z G x).card = 10) :
    ∃ z ∈ Z G x, 2 ≤ a G x z := by
  by_contra! bad
  have lim (y) (hy : y ∈ S G x) : Small.cost G x y ≤ 2 * m G x y := by
    have eq : Small.single G x y = J G x y := filter_true_of_mem fun z hz =>
      show (A G x z).card ≤ 1 from Nat.le_of_lt_succ (bad z (mem_filter.mp hz).1)
    have b := Small.defect_of_indep info.h4 info.pure info.cap hy
      (empty_subset _) (by simp [IsIndepSet])
    unfold Small.cost
    rw [eq] at b ⊢
    omega
  have all : ∀ z ∈ Z G x, (A G x z).Nonempty :=
    fun z hz => card_pos.mp (info.positive z hz)
  have t := (Small.cost_sum all).trans (sum_le_sum lim)
  rw [← mul_sum] at t
  have := info.deflt
  omega

theorem no_prism (size : (Z G x).card = 10)
    (six : ∀ v ∈ Z G x, 2 ≤ a G x v → h G x v = 6) : False := by
  obtain ⟨v,hv,b⟩ := info.some_double size
  let L := link G x v
  let T := Z G x \ L
  have sub : L ⊆ Z G x := fun _ h => (small_mem.mp h).1
  have len : L.card = 6 := six v hv b
  have sz : T.card = 4 := by unfold T; rw [card_sdiff_of_subset sub,size,len]
  have cross (u) (hu : u ∈ L) (z) (hz : z ∈ T) : ¬ G.Adj u z := by
    obtain ⟨multi,adj⟩ := info.prism v hv len b u hu
    have deg : (link G x u).card = 6 := six u (sub hu) multi
    have dis : Disjoint (link G x u) (L.filter (G.Adj u)) :=
      disjoint_left.mpr fun _ ha hb => (small_mem.mp ha).2.2 (mem_filter.mp hb).2
    have inc : link G x u ∪ L.filter (G.Adj u) ⊆ (Z G x).erase u := by
      intro j hj
      rcases mem_union.mp hj with a|a
      · exact (mem_filter.mp a).1
      · exact mem_erase.mpr ⟨(mem_filter.mp a).2.ne.symm,sub (mem_filter.mp a).1⟩
    have eq := eq_of_subset_of_card_le inc (by
      rw [card_union_of_disjoint dis,deg,card_erase_of_mem (sub hu),size]
      change 3 ≤ (L.filter (G.Adj u)).card at adj
      omega)
    obtain ⟨zz,miss⟩ := mem_sdiff.mp hz
    have zin := mem_union.mp (eq.symm ▸ (mem_erase.mpr ⟨show z ≠ u from
      fun e => miss (e.symm ▸ hu),zz⟩) : z ∈ link G x u ∪ L.filter (G.Adj u))
    exact (small_mem.mp (zin.resolve_right fun f => miss (mem_filter.mp f).1)).2.2
  have closure (z) (hz : z ∈ T) : L = link G x z := by
    apply eq_of_subset_of_card_le _ ((info.bound z (mem_sdiff.mp hz).1).trans len.ge)
    intro u hu
    exact small_mem.mpr ⟨sub hu,fun e => (mem_sdiff.mp hz).2 (e ▸ hu),
      fun e => cross u hu z hz e.symm⟩
  obtain ⟨y,hy,z,hz,ne,no⟩ := four_miss info.h4 sz
  have mem : z ∈ link G x y := small_mem.mpr ⟨(mem_sdiff.mp hz).1,ne.symm,no⟩
  rw [← closure y hy] at mem
  exact (mem_sdiff.mp hz).2 mem

end Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
