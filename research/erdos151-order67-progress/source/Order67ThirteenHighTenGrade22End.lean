import Order67ThirteenHighTenFourEights

/-! At a tight endpoint the omitted high has four contacts and costs one unit. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes)
open scoped Classical

theorem thin_end {G : Graph} {H P K : Finset (Fin 67)} {x w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hP : P=H.filter (Bare G x))
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K)
    (cn : bareContacts G P w=2) (tn : bareContacts G K w=2)
    (sel : ∀ z∈K.erase x,bareContacts G H z=3 ∧ bareDegree G z=9)
    (cols : ∀ v∈H, v∉P → 2≤bareContacts G P v)
    (thin : ∀ v∈P,bareContacts G H v≤3)
    (top : ∀ v∈P,bareContacts G H v=2 → bareDegree G v≤8)
    (share : ∀ v∈P,bareContacts G H v=3 → Bare G v w)
    (few : (P.filter fun v => bareContacts G H v=2 ∧ 8≤bareDegree G v).card≤3) : False := by
  have ph : P⊆H := by rw [hP]; exact filter_subset _ _
  have kh : K⊆H \ P := by rw [hA]; exact subset_insert _ _
  have ks : K⊆H := kh.trans sdiff_subset
  have whp : w∈H \ P := by rw [hA]; simp
  obtain ⟨wh,wp⟩ := mem_sdiff.mp whp
  have wx : ¬Bare G w x := fun h => wp (by rw [hP]; exact mem_filter.mpr ⟨wh,bare_symm h⟩)
  have dw : bareContacts G H w=4 := by
    have eq : bareContacts G (insert w K) w=bareContacts G K w := by
      unfold bareContacts
      rw [filter_insert,if_neg (fun h => h.1.ne rfl)]
    have a := bareContacts_partition (G:=G) (I:=H) (H:=P) w
    rw [hA,eq,show H∩P=P from Subset.antisymm inter_subset_right (fun v hv => mem_inter.mpr ⟨ph hv,hv⟩)] at a
    omega
  have cost : 1≤15-(bareDegree G w+spokes G H w) := by
    have := grade_budget c hH ha cut wh
    have := ManyHigh.bare_row_cut (G:=G) (H:=H) w
    omega
  let Z := K.filter (Bare G w)
  have zx : x∉Z := fun h => wx (mem_filter.mp h).2
  have zh : Z⊆H := (filter_subset _ _).trans ks
  have many : 4≤(P.filter fun v => bareContacts G H v=2 ∧ 8≤bareDegree G v).card := by
    apply four_eights c hH ha cut (ks hx) wh wp ph
      (fun v hv => (mem_filter.mp (show v∈H.filter (Bare G x) by rw [←hP]; exact hv)).2) zh zx tn cost
    · intro z hz
      have zk := (mem_filter.mp hz).1
      have dz := sel z (mem_erase.mpr ⟨fun e => zx (e ▸ hz),zk⟩)
      exact ⟨bare_symm (mem_filter.mp hz).2,dz.2,dz.1,cols z (ks zk) (mem_sdiff.mp (kh zk)).2⟩
    · intro z hz v vp zv
      have xv := (mem_filter.mp (show v∈H.filter (Bare G x) by rw [←hP]; exact vp)).2
      have sub : ({x,z} : Finset (Fin 67))⊆H.filter (Bare G v) :=
        insert_subset (mem_filter.mpr ⟨ks hx,bare_symm xv⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨zh hz,bare_symm zv⟩))
      have low := card_le_card sub
      rw [card_insert_of_notMem (by simp [show x≠z from fun e => zx (e.symm ▸ hz)]),card_singleton] at low
      have b := thin v vp
      have n : bareContacts G H v≠3 := fun e =>
        (share v vp e).2 ⟨z,zv.1,(mem_filter.mp hz).2.1.symm⟩
      have d : bareContacts G H v=2 := by change 1+1≤bareContacts G H v at low; omega
      exact ⟨d,top v vp d⟩
  omega

#print axioms thin_end
end Erdos151.Order67.TenSlack
