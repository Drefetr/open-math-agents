import Order67G11PureSmallRegular
import Order67G11PureWedge

/-! A triangle-free graph on five zero-contact outsiders has no
independent triple, so every vertex has two neighbours and two misses. -/
namespace Erdos151.Order67.G11.PureAnchor.Small.Five

open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x u v w z : V}

theorem join_misses (H : Five G x)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : ¬ G.Adj u v) (b : ¬ G.Adj u w) : G.Adj v w := by
  by_contra c
  rcases triple_support H.pure H.cap H.d hu hv hw uv uw vw (fun h => a h.1)
      (fun e => a e.1) (fun e => b e.1) (fun e => c e.1) with e | e | e
  · exact a e.1
  · exact b e.1
  · exact c e.1

private theorem two_each (H : Five G x) (free : TriangleFree G (Z G x))
    (hu : u ∈ Z G x) :
    rZ G x u = 2 ∧ ((Z G x).erase u \ (Z G x).filter (G.Adj u)).card = 2 := by
  let N := (Z G x).filter (G.Adj u)
  let D := (Z G x).erase u \ N
  have ninfo {a} (ha : a ∈ N) : a ∈ Z G x ∧ G.Adj u a := mem_filter.mp ha
  have dinfo {a} (ha : a ∈ D) : a ∈ Z G x ∧ u ≠ a ∧ ¬ G.Adj u a := by
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    obtain ⟨ne,m⟩ := mem_erase.mp ha
    exact ⟨m,ne.symm,fun e => h (mem_filter.mpr ⟨m,e⟩)⟩
  have nsmall : N.card ≤ 2 := by
    by_contra! many
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
    have no {i j} (hi : i ∈ N) (hj : j ∈ N) : ¬ G.Adj i j :=
      fun e => free u hu i (ninfo hi).1 j (ninfo hj).1 ⟨(ninfo hi).2,(ninfo hj).2,e⟩
    exact no hb hc (H.join_misses (ninfo ha).1 (ninfo hb).1 (ninfo hc).1
      ab ac bc (no ha hb) (no ha hc))
  have dsmall : D.card ≤ 2 := by
    by_contra! many
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
    have yes {i j} (hi : i ∈ D) (hj : j ∈ D) (ne : i ≠ j) : G.Adj i j :=
      H.join_misses hu (dinfo hi).1 (dinfo hj).1 (dinfo hi).2.1 (dinfo hj).2.1 ne
        (dinfo hi).2.2 (dinfo hj).2.2
    exact free a (dinfo ha).1 b (dinfo hb).1 c (dinfo hc).1
      ⟨yes ha hb ab,yes ha hc ac,yes hb hc bc⟩
  have sub : N ⊆ (Z G x).erase u :=
    fun a ha => mem_erase.mpr ⟨(ninfo ha).2.symm.ne,(ninfo ha).1⟩
  have sum : D.card + N.card = ((Z G x).erase u).card := card_sdiff_add_card_eq_card sub
  rw [card_erase_of_mem hu,H.five] at sum
  change N.card = 2 ∧ D.card = 2
  omega

theorem cycle_degree (H : Five G x) (free : TriangleFree G (Z G x))
    (hu : u ∈ Z G x) : rZ G x u = 2 :=
  (H.two_each free hu).1

theorem missed (H : Five G x) (free : TriangleFree G (Z G x)) (hu : u ∈ Z G x) :
    ∃ v ∈ Z G x, ∃ w ∈ Z G x, u ≠ v ∧ u ≠ w ∧ ¬ G.Adj u v ∧
      ¬ G.Adj u w ∧ G.Adj v w := by
  obtain ⟨v,w,vw,eq⟩ := card_eq_two.mp (H.two_each free hu).2
  have info {a} (ha : a ∈ ({v,w} : Finset V)) : a ∈ Z G x ∧ u ≠ a ∧ ¬ G.Adj u a := by
    rw [← eq] at ha
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    obtain ⟨ne,m⟩ := mem_erase.mp ha
    exact ⟨m,ne.symm,fun e => h (mem_filter.mpr ⟨m,e⟩)⟩
  obtain ⟨hv,uv,a⟩ := info (a := v) (by simp)
  obtain ⟨hw,uw,b⟩ := info (a := w) (by simp)
  exact ⟨v,hv,w,hw,uv,uw,a,b,H.join_misses hu hv hw uv uw vw a b⟩

theorem opposite (H : Five G x) (free : TriangleFree G (Z G x))
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (uv : G.Adj u v) :
    ∃ w ∈ Z G x, u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w := by
  let D := (Z G x).filter (G.Adj u) ∪ (Z G x).filter (G.Adj v)
  have small : D.card < (Z G x).card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    change rZ G x u + rZ G x v < _
    rw [H.cycle_degree free hu,H.cycle_degree free hv,H.five]
    decide
  obtain ⟨w,hw,miss⟩ := exists_mem_notMem_of_card_lt_card small
  have a : ¬ G.Adj u w := fun e => miss (mem_union.mpr (.inl (mem_filter.mpr ⟨hw,e⟩)))
  have b : ¬ G.Adj v w := fun e => miss (mem_union.mpr (.inr (mem_filter.mpr ⟨hw,e⟩)))
  exact ⟨w,hw,fun e => b (e ▸ uv.symm),fun e => a (e ▸ uv),a,b⟩

theorem no_square (H : Five G x) (free : TriangleFree G (Z G x))
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x) (hz : z ∈ Z G x)
    (uv : G.Adj u v) (vw : G.Adj v w) (wz : G.Adj w z) (zu : G.Adj z u)
    (uw : u ≠ w) (vz : v ≠ z) : False := by
  obtain ⟨a,ha,ua,_,na,nb⟩ := H.opposite free hu hv uv
  have wa : w ≠ a := fun e => nb (e ▸ vw)
  have sub : ({v,z} : Finset V) ⊆ (Z G x).filter (G.Adj w) :=
    insert_subset (mem_filter.mpr ⟨hv,vw.symm⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨hz,wz⟩))
  have eq := eq_of_subset_of_card_le sub (by
    change rZ G x w ≤ _
    rw [H.cycle_degree free hw,card_eq_two.mpr ⟨v,z,vz,rfl⟩])
  have gap : ¬ G.Adj u w := fun e => free u hu v hv w hw ⟨uv,e,vw⟩
  have mem : a ∈ (Z G x).filter (G.Adj w) :=
    mem_filter.mpr ⟨ha,H.join_misses hu hw ha uw ua wa gap na⟩
  rw [← eq,mem_insert,mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact na uv
  · exact na zu.symm

#print axioms cycle_degree
#print axioms missed
#print axioms opposite
#print axioms no_square
end Erdos151.Order67.G11.PureAnchor.Small.Five
