import Order67G11ThreeAssignment

/-! On at most four marked vertices an edge with two non-leaf
endpoints lies in a spanning four-vertex path. Orient that path
cyclically, including the edge between its ends if present. -/
namespace Erdos151.Order67.G11.Three.Four
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v i j x y : Fin 67}

noncomputable def region (G : SimpleGraph (Fin 67)) (v : Fin 67) :=
  (G.neighborFinset v).filter fun w => ¬ Bare G v w

noncomputable def fan (G : SimpleGraph (Fin 67)) (v i : Fin 67) :=
  (G.neighborFinset v).filter (G.Adj i)

theorem mem_region (hi : i ∈ G.neighborFinset v) (hj : j ∈ G.neighborFinset v)
    (ij : G.Adj i j) : i ∈ region G v :=
  mem_filter.mpr ⟨hi,fun e => e.2 ⟨j,((G.mem_neighborFinset _ _).mp hj).symm,ij.symm⟩⟩

theorem fan_le (s : (region G v).card ≤ 4) (hi : i ∈ G.neighborFinset v) :
    (fan G v i).card ≤ 3 := by
  by_cases pos : (fan G v i).Nonempty
  · obtain ⟨a,ha⟩ := pos
    obtain ⟨av,ia⟩ := mem_filter.mp ha
    have sub : fan G v i ⊆ (region G v).erase i := by
      intro b hb
      obtain ⟨bv,ib⟩ := mem_filter.mp hb
      exact mem_erase.mpr ⟨ib.ne.symm,mem_region bv hi ib.symm⟩
    have e := card_le_card sub
    rw [card_erase_of_mem (mem_region hi av ia)] at e
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  decide

structure Orientation (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (W : Fin 67 → Fin 67 → Prop) : Prop where
  uniq : ∀ {a b c}, W a b → W a c → b = c
  small : ∀ {a b}, W a b → (fan G v a).card ≤ 2
  covers : ∀ {a b}, a ∈ G.neighborFinset v → b ∈ G.neighborFinset v →
    G.Adj a b → 2 ≤ (fan G v a).card → 2 ≤ (fan G v b).card → W a b ∨ W b a

theorem orientation (h4 : G.CliqueFree 4) (s : (region G v).card ≤ 4) :
    ∃ W, Orientation G v W := by
  by_cases pos : ∃ a ∈ G.neighborFinset v, ∃ b ∈ G.neighborFinset v,
      G.Adj a b ∧ 2 ≤ (fan G v a).card ∧ 2 ≤ (fan G v b).card
  case neg =>
    exact ⟨fun _ _ => False,fun h => h.elim,fun h => h.elim,
      fun ha hb ab p q => (pos ⟨_,ha,_,hb,ab,p,q⟩).elim⟩
  obtain ⟨a,ha,b,hb,ab,pa,pb⟩ := pos
  have bf : b ∈ fan G v a := mem_filter.mpr ⟨hb,ab⟩
  have af : a ∈ fan G v b := mem_filter.mpr ⟨ha,ab.symm⟩
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((fan G v b).erase a).card by
    rw [card_erase_of_mem af];omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((fan G v a).erase b).card by
    rw [card_erase_of_mem bf];omega)
  obtain ⟨ca,fc⟩ := mem_erase.mp hc
  obtain ⟨db,fd⟩ := mem_erase.mp hd
  obtain ⟨cv,bc⟩ := mem_filter.mp fc
  obtain ⟨dv,ad⟩ := mem_filter.mp fd
  have ac : ¬ G.Adj a c := fun e => no_triangle_in_neighborSet G v h4 ha hb cv ⟨ab,e,bc⟩
  have bd : ¬ G.Adj b d := fun e => no_triangle_in_neighborSet G v h4 ha hb dv ⟨ab,ad,e⟩
  have cd : c ≠ d := by rintro rfl; exact ac ad
  have eq : ({a,b,c,d} : Finset (Fin 67)) = region G v := by
    apply eq_of_subset_of_card_le (insert_subset (mem_region ha hb ab)
      (insert_subset (mem_region hb ha ab.symm) (insert_subset (mem_region cv hb bc.symm)
        (singleton_subset_iff.mpr (mem_region dv ha ad.symm)))))
    simpa [ab.ne,ca.symm,ad.ne,bc.ne,db.symm,cd] using s
  have list {z} (hz : z ∈ region G v) : z=a ∨ z=b ∨ z=c ∨ z=d := by
    simpa only [← eq,mem_insert,mem_singleton] using hz
  have short {p q} (hp : p ∈ G.neighborFinset v) (pm : p ∈ region G v)
      (qm : q ∈ region G v) (ne : p ≠ q) (pq : ¬ G.Adj p q) :
      (fan G v p).card ≤ 2 := by
    have sub : fan G v p ⊆ (region G v) \ {p,q} := by
      intro z hz
      obtain ⟨zv,pz⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨mem_region zv hp pz.symm,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact pz.ne rfl
      · exact pq pz
    have k := card_le_card sub
    rw [card_sdiff_of_subset (insert_subset pm (singleton_subset_iff.mpr qm)),
      card_eq_two.mpr ⟨p,q,ne,rfl⟩] at k
    omega
  have am := mem_region ha hb ab
  have bm := mem_region hb ha ab.symm
  have cm := mem_region cv hb bc.symm
  have dm := mem_region dv ha ad.symm
  let f := fun z => if z = a then b else if z = b then c else if z = c then d else a
  refine ⟨fun p q => q = f p ∧ p ∈ region G v,?_,?_,?_⟩
  · exact fun u w => u.1.trans w.1.symm
  · intro p q t
    rcases list t.2 with rfl|rfl|rfl|rfl
    · exact short ha am cm ca.symm ac
    · exact short hb bm dm db.symm bd
    · exact short cv cm am ca (fun e => ac e.symm)
    · exact short dv dm bm db (fun e => bd e.symm)
  intro p q hp hq pq _ _
  have pm := mem_region hp hq pq
  have qm := mem_region hq hp pq.symm
  suffices q = f p ∨ p = f q from this.imp (fun h => ⟨h,pm⟩) (fun h => ⟨h,qm⟩)
  rcases list pm with rfl|rfl|rfl|rfl <;> rcases list qm with rfl|rfl|rfl|rfl <;>
    first | exact (pq.ne rfl).elim | exact (ac pq).elim | exact (bd pq).elim |
      exact (ac pq.symm).elim | exact (bd pq.symm).elim |
      simp [f,ab.ne.symm,ca,bc.ne.symm,ad.ne.symm,db,cd.symm]
end Erdos151.Order67.G11.Three.Four
