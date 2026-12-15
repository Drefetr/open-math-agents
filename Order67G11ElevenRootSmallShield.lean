import Order67G11ElevenRootSmallSingle

/-! With a single anchor per outsider, add the entire missed part
of an anchor to its private group. Each of the other ten groups
then needs a bare hit or a distinct marked witness at that anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

noncomputable def group (G : SimpleGraph (Fin 67)) (x y : Fin 67) := P G x y ∪ J G x y

namespace Quad
variable (Q : Quad G x)
include Q

theorem disjoint_groups {a b} (ha : a ∈ S G x) (hb : b ∈ S G x) (ne : a ≠ b) :
    Disjoint (group G x a) (group G x b) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨P_disjoint ha ne,(P_disjoint_Z ha).mono_right (filter_subset _ _)⟩,
    disjoint_union_right.mpr ⟨(P_disjoint_Z hb).symm.mono_left (filter_subset _ _),?_⟩⟩
  exact disjoint_left.mpr (fun _ h g => Q.one_common (mem_filter.mp g).1 g hb ha ne
    (mem_filter.mp h).2)

theorem shield (hz : z ∈ Z G x) {a} (az : a ∈ A G x z) (hy : y ∈ (S G x).erase a) :
    ∃ p ∈ group G x y, Bare G z p ∨ p ∈ slots G x a := by
  obtain ⟨ya,sy⟩ := mem_erase.mp hy
  have sa := (mem_filter.mp az).1
  have za := (mem_filter.mp az).2.symm
  have miss : z ∉ J G x y := fun h => Q.one_common hz h sy sa ya.symm za.symm
  let D := (S G x).erase y
  let B := D ∪ P G x y
  let U := J G x y
  have i : G.IsIndepSet D := fun _ ha _ hb =>
    independent Q.pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have j := private_independent G x y
  have safe : Safe G B :=
    safe_union_of_independent i j (fun a ha p hp => (private_contact hp).2 a ha)
  have adj (u) (hu : u ∈ U) : G.Adj y u := (mem_filter.mp hu).2
  have away (p) (hp : p ∈ B) (u) (hu : u ∈ U) : ¬ G.Adj p u := by
    rcases mem_union.mp hp with e|e
    · exact Q.one_common (mem_filter.mp hu).1 hu sy (mem_of_mem_erase e) (mem_erase.mp e).1
    exact fun h => (private_contact e).1.2 ⟨u,(adj u hu).symm,h.symm⟩
  have st : Safe G U := ⟨free_J G x y Q.h4,
    fun p hp q hq b => b.2 ⟨y,adj p hp,adj q hq⟩⟩
  have base := safe_union_of_no_cross_triangle safe st
    (fun _ h _ e b => away _ h _ e b.1)
    (fun _ h _ _ _ k t => away _ h _ k t.2.1)
    (fun _ h _ _ _ k t => away _ k _ h t.2.1.symm)
  by_contra no
  have pair {b p} (hb : b ∈ D) (hp : p ∈ P G x y)
      (zb : G.Adj z b) (zp : G.Adj z p) (bp : G.Adj b p) : False := by
    have ba : b = a := card_le_one.mp (Q.one hz).le b
      (mem_filter.mpr ⟨mem_of_mem_erase hb,zb.symm⟩) a az
    subst b
    exact no ⟨p,mem_union_left _ hp,Or.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,bp,fun bare => bare.2 ⟨z,za,zp⟩⟩,
       fun h => disjoint_left.mp (P_disjoint_Z sy) hp (mem_filter.mp h).1⟩)⟩
  have ext : Safe G (insert z (B ∪ U)) := by
    apply safe_insert base
    · intro p hp e
      rcases mem_union.mp hp with b|h
      · rcases mem_union.mp b with d|h
        · exact zero_contact (mem_of_mem_erase d) hz ⟨e.1.symm,fun ⟨w,u,v⟩ => e.2 ⟨w,v,u⟩⟩
        exact no ⟨p,mem_union_left _ h,Or.inl e⟩
      exact no ⟨p,mem_union_right _ h,Or.inl e⟩
    · rintro b hb p hp ⟨zb,zp,bp⟩
      rcases mem_union.mp hb with h|h <;> rcases mem_union.mp hp with k|k
      · rcases mem_union.mp h with c|c <;> rcases mem_union.mp k with e|e
        · exact i c e bp.ne bp
        · exact pair c e zb zp bp
        · exact pair e c zp zb bp.symm
        · exact j c e bp.ne bp
      · exact away b h p k bp
      · exact away p k b h bp.symm
      exact bp.ne (card_le_one.mp (Q.one_seen hz sy) b (mem_filter.mpr ⟨h,zb⟩)
        p (mem_filter.mpr ⟨k,zp⟩))
  have dis : Disjoint B (Z G x) :=
    disjoint_union_left.mpr ⟨(disjoint_Z G x).mono_left (erase_subset _ _),P_disjoint_Z sy⟩
  have fresh : z ∉ B ∪ U := fun h =>
    disjoint_left.mp dis ((mem_union.mp h).resolve_right miss) hz
  have num := Q.cap _ ext
  rw [card_insert_of_notMem fresh,card_union_of_disjoint (dis.mono_right
    (show U ⊆ Z G x from filter_subset _ _))] at num
  unfold B D U at num
  rw [card_union_of_disjoint ((disjoint_P G x y).mono_left (erase_subset _ _)),
    card_erase_of_mem sy,card_S,Q.d,Q.private_size sy] at num
  unfold m r at num
  rw [Q.d] at num
  omega

theorem ten (hz : z ∈ Z G x) {a} (az : a ∈ A G x z) :
    10 ≤ cheapBare G z + (slots G x a).card := by
  have get (y) (hy : y ∈ (S G x).erase a) := Q.shield hz az hy
  choose! p hp good using get
  let B := (univ.filter (Bare G z)).filter fun u => bareDegree G u ≤ 5
  have map (y) (hy : y ∈ (S G x).erase a) : p y ∈ B ∪ slots G x a := by
    rcases good y hy with e|e
    · have low : bareDegree G (p y) ≤ 5 := (mem_union.mp (hp y hy)).elim
        (fun h => Q.low_P h) (fun h => Q.low_Z (mem_filter.mp h).1)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,low⟩)
    exact mem_union_right _ e
  have inj : Set.InjOn p ↑((S G x).erase a) := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (Q.disjoint_groups (mem_of_mem_erase hi) (mem_of_mem_erase hj) ne)
      (hp i hi) (eq.symm ▸ hp j hj)
  have t := (card_le_card_of_injOn p map inj).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_filter.mp az).1,card_S,Q.d] at t
  exact t

theorem light (hz : z ∈ Z G x) {a} (az : a ∈ A G x z) (sat : load G x z = 13) :
    bareDegree G a ≤ 4 := by
  have c := Q.ten hz az
  have l := Q.capacity_slots (mem_filter.mp az).1
  have non := card_pos.mpr (show (J G x a).Nonempty from
    ⟨z,mem_filter.mpr ⟨hz,(mem_filter.mp az).2⟩⟩)
  have b := Q.price13 hz sat
  have h : (A G x z ∩ highSet G).card ≤ 1 := (card_le_card inter_subset_left).trans (Q.one hz).le
  have small : bareDegree G a ≤ 5 := by omega
  have e : A G x z ∩ highSet G = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨ay,high⟩ := mem_inter.mp hy
    have eq := card_le_one.mp (Q.one hz).le a az y ay
    subst y
    have := (mem_filter.mp high).2
    omega
  rw [e,card_empty] at b
  omega

end Quad
end Erdos151.Order67.G11.PureAnchor.Eleven
