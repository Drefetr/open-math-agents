import Order67ThirteenHighTenNineWidth
import Order67ThirteenHighTenPrivateFibre

/-! Four independent replacements sharing one low would give a nine with only one high. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J U : Finset (Fin 67)} {i p : Fin 67}

theorem nine_mixed_cap (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v, bareDegree G v≤9) (ji : G.IsIndepSet J) (js : J.card=10) (width : (J∩H).card=5)
    (il : i∈J \ H) (ui : G.IsIndepSet U) (out : U⊆lows H \ J)
    (only : ∀ u∈U, ∃ a∈J∩H, ∀ z∈J,G.Adj u z → z=i ∨ z=a) : U.card≤3 := by
  by_contra! big
  obtain ⟨R,ru,rs⟩ := exists_subset_card_eq (show 4≤U.card by omega)
  choose! f hf hit using only
  have small : (R.image f).card≤4 := card_image_le.trans_eq rs
  obtain ⟨a,aP,an⟩ := exists_mem_notMem_of_card_lt_card (show (R.image f).card<(J∩H).card by omega)
  obtain ⟨aj,ah⟩ := mem_inter.mp aP
  let L := (J \ H).erase i
  have ls : L.card=4 := by
    have := card_sdiff_add_card_inter J H
    unfold L
    rw [card_erase_of_mem il]
    omega
  have lj : L⊆J := (erase_subset _ _).trans sdiff_subset
  have al : a∉L := fun h => (mem_sdiff.mp (mem_erase.mp h).2).2 ah
  let T := insert a L
  have tj : T⊆J := insert_subset aj lj
  have ts : T.card=5 := by unfold T; rw [card_insert_of_notMem al,ls]
  have dis : Disjoint T R := Finset.disjoint_left.mpr fun u h m => (mem_sdiff.mp (out (ru m))).2 (tj h)
  have miss (u) (hu : u∈R) (v) (hv : v∈T) : ¬G.Adj u v := by
    intro edge
    rcases hit u (ru hu) v (tj hv) edge with e|e
    · subst v
      rcases mem_insert.mp hv with h|m
      · exact (mem_sdiff.mp il).2 (h.symm ▸ ah)
      exact (mem_erase.mp m).1 rfl
    subst v
    rcases mem_insert.mp hv with h|m
    · exact an (mem_image.mpr ⟨u,hu,h⟩)
    exact (mem_sdiff.mp (mem_erase.mp m).2).2 (mem_inter.mp (hf u (ru hu))).2
  have ind : G.IsIndepSet (T∪R : Finset (Fin 67)) := by
    intro u hu v hv ne edge
    rcases mem_union.mp hu with ut|ur <;> rcases mem_union.mp hv with vt|vr
    · exact ji (tj ut) (tj vt) ne edge
    · exact miss v vr u ut edge.symm
    · exact miss u ur v vt edge
    exact ui (ru ur) (ru vr) ne edge
  have size : (T∪R).card=9 := by rw [card_union_of_disjoint dis,ts,rs]
  have least := nine_grade_nine_width c ha cap ind size
  have sub : (T∪R)∩H⊆{a} := by
    intro v hv
    obtain ⟨m,vh⟩ := mem_inter.mp hv
    rcases mem_union.mp m with t|r
    · rcases mem_insert.mp t with e|l
      · exact mem_singleton.mpr e
      exact ((mem_sdiff.mp (mem_erase.mp l).2).2 vh).elim
    exact ((mem_sdiff.mp (mem_sdiff.mp (out (ru r))).1).2 vh).elim
  have := card_le_card sub
  rw [card_singleton] at this
  omega

theorem nine_mixed_common_private (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v, bareDegree G v≤9) (ji : G.IsIndepSet J) (js : J.card=10) (width : (J∩H).card=5)
    (il : i∈J \ H) (priv : OrdinaryPrivateAt G J i p) (out : U⊆lows H \ J)
    (only : ∀ u∈U, ∃ a∈J∩H, ∀ z∈J,G.Adj u z → z=i ∨ z=a)
    (both : ∀ u∈U,G.Adj u i ∧ G.Adj u p) : U.card≤3 := by
  apply nine_mixed_cap c ha cap ji js width il _ out only
  intro u hu v hv ne edge
  have cl : G.IsNClique 2 ({u,v} : Finset (Fin 67)) := by
    refine ⟨?_,by simp [ne]⟩
    intro a ma b mb ab
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ma mb
    rcases ma with rfl|rfl <;> rcases mb with rfl|rfl
    · exact (ab rfl).elim
    · exact edge
    · exact edge.symm
    exact (ab rfl).elim
  have ct := cl.insert (a:=p) (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (both _ hu).2.symm
    exact (both _ hv).2.symm)
  exact c.fourFree _ (ct.insert (a:=i) (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact priv.2.1.symm
    · exact (both _ hu).1.symm
    exact (both _ hv).1.symm))

#print axioms nine_mixed_cap
#print axioms nine_mixed_common_private
end Erdos151.Order67.TenSlack
