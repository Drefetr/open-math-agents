import Order67Generalisation13SwapMissing
import Order67Generalisation11SmallCoreColouring

/-! With one missing label, the private vertices are all adjacent to the same neighbour.
Two bare exchanges would then make a four-clique. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : Graph} {v y : Fin 67} {A : Finset (Fin 67)}

theorem gap_exists (rt : Rules G v) (ba : Basis G v A) :
    ∃ y∈G.neighborFinset v, y∉represented G v A := by
  by_contra! h
  have le := card_le_card (show G.neighborFinset v⊆represented G v A from fun t ht => h t ht)
  rw [G.card_neighborFinset_eq_degree,rt.deg] at le
  exact (not_full rt ba).not_ge le

theorem gap_unique (rt : Rules G v) (ba : Basis G v A)
    (hy : y∈G.neighborFinset v) (ny : y∉represented G v A)
    {i} (hi : i∈G.neighborFinset v) (ne : i≠y) : i∈represented G v A := by
  have sub : represented G v A ⊆ (G.neighborFinset v).erase y := fun z hz =>
    mem_erase.mpr ⟨fun eq => ny (eq ▸ hz),(mem_filter.mp hz).1⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem hy,G.card_neighborFinset_eq_degree,rt.deg]
    exact rt.almost A ba)
  rw [eq]
  exact mem_erase.mpr ⟨ne,hi⟩

theorem private_at_gap (rt : Rules G v) (ba : Basis G v A)
    (hy : y∈G.neighborFinset v) (ny : y∉represented G v A)
    {a p} (ha : a∈A) (hp : p∈fibre G v A a) : G.Adj p y := by
  have cl := rt.allClean A ba (not_full rt ba) a ha
  by_cases br : Bare G a p
  · obtain ⟨j,vj,pj⟩ := rt.dom p (mem_filter.mp hp).1
    have hj := (G.mem_neighborFinset _ _).mpr vj
    have eq : j=y := by
      by_contra ne
      exact private_forces_gap rt ba ha cl hp br hj pj (gap_unique rt ba hy ny hj ne)
    exact eq ▸ pj
  obtain ⟨j,hj,aj,pj⟩ := rt.share A ba a ha cl p hp br
  have eq : j=y := by
    by_contra ne
    exact br (rt.edge A ba a ha cl j (gap_unique rt ba hy ny hj ne) aj p hp)
  exact eq ▸ pj

theorem get_private (rt : Rules G v) (ba : Basis G v A) {a} (ha : a∈A) :
    ∃ p, p∈fibre G v A a :=
  card_pos.mp (by rw [(rt.allClean A ba (not_full rt ba) a ha).2.2.1]; decide)

theorem bare_of_avoids (rt : Rules G v) (ba : Basis G v A)
    (hy : y∈G.neighborFinset v) (ny : y∉represented G v A)
    {a p} (ha : a∈A) (hp : p∈fibre G v A a) (ay : ¬ G.Adj a y) : Bare G a p := by
  obtain ⟨i,vi,ai⟩ := rt.dom a (ba.sub ha)
  have hi := (G.mem_neighborFinset _ _).mpr vi
  exact rt.edge A ba a ha (rt.allClean A ba (not_full rt ba) a ha) i
    (gap_unique rt ba hy ny hi (fun eq => ay (eq ▸ ai))) ai p hp

theorem only_one_avoids (rt : Rules G v) (ba : Basis G v A)
    (hy : y∈G.neighborFinset v) (ny : y∉represented G v A)
    {a} (ha : a∈A) (ay : ¬G.Adj a y) : ∀ b∈A.erase a, G.Adj b y := by
  intro b hb
  by_contra byMiss
  have hb' := (mem_erase.mp hb).2
  have size : 0<((A.erase a).erase b).card := by
    rw [card_erase_of_mem hb,card_erase_of_mem ha,ba.size]; decide
  obtain ⟨c,hc⟩ := card_pos.mp size
  have ca := (mem_erase.mp hc).2
  have hc' := (mem_erase.mp ca).2
  have cb : c∈A.erase b := mem_erase.mpr ⟨(mem_erase.mp hc).1,hc'⟩
  obtain ⟨p,hp⟩ := get_private rt ba ha
  obtain ⟨q,hq⟩ := get_private rt ba hb'
  obtain ⟨t,ht⟩ := get_private rt ba hc'
  have ap := bare_of_avoids rt ba hy ny ha hp ay
  have bq := bare_of_avoids rt ba hy ny hb' hq byMiss
  have pq := private_touches_private rt ba ha (rt.allClean A ba (not_full rt ba) a ha) hp ap hb hq
  have pt := private_touches_private rt ba ha (rt.allClean A ba (not_full rt ba) a ha) hp ap ca ht
  have qt := private_touches_private rt ba hb' (rt.allClean A ba (not_full rt ba) b hb') hq bq cb ht
  have py := private_at_gap rt ba hy ny ha hp
  have qy := private_at_gap rt ba hy ny hb' hq
  have ty := private_at_gap rt ba hy ny hc' ht
  exact G11Core.no_adj_on_common_pair rt.free pq pt qt py qy ty

theorem some_avoids (rt : Rules G v) (ba : Basis G v A)
    (hy : y∈G.neighborFinset v) : ∃ a∈A, ¬G.Adj a y := by
  by_contra! all
  have cross (a) (ha : a∈A) (x) (hx : x∈(G.neighborFinset v).erase y) : ¬G.Adj a x := by
    intro ax
    have one := (rt.allClean A ba (not_full rt ba) a ha).2.1
    exact (mem_erase.mp hx).1 (card_le_one.mp one.le x
      (mem_filter.mpr ⟨(mem_erase.mp hx).2,ax⟩) y (mem_filter.mpr ⟨hy,all a ha⟩))
  have dis : Disjoint A ((G.neighborFinset v).erase y) :=
    disjoint_left.mpr fun z hz hz' => (mem_filter.mp (ba.sub hz)).2.2
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz').2)
  have ind : G.IsIndepSet (A ∪ (G.neighborFinset v).erase y : Finset (Fin 67)) := by
    intro a ha b hb ne ab
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
    · exact ba.ind h k ne ab
    · exact cross a h b k ab
    · exact cross b k a h ab.symm
    · exact (rt.pure a (mem_erase.mp h).2).2
        ⟨b,((G.mem_neighborFinset _ _).mp (mem_erase.mp k).2).symm,ab.symm⟩
  have lim := ind.card_le_indepNum.trans rt.alpha
  rw [card_union_of_disjoint dis,ba.size,card_erase_of_mem hy,G.card_neighborFinset_eq_degree,rt.deg] at lim
  omega

theorem swap_contradiction (rt : Rules G v) (ba : Basis G v A) : False := by
  obtain ⟨y,hy,ny⟩ := gap_exists rt ba
  obtain ⟨a,ha,ay⟩ := some_avoids rt ba hy
  have others := only_one_avoids rt ba hy ny ha ay
  obtain ⟨p,hp⟩ := get_private rt ba ha
  have ap := bare_of_avoids rt ba hy ny ha hp ay
  have bb := ba.exchange_basis ha hp
  obtain ⟨z,hz,nz⟩ := gap_exists rt bb
  obtain ⟨i,vi,ai⟩ := rt.dom a (ba.sub ha)
  have hi := (G.mem_neighborFinset _ _).mpr vi
  have ne : y≠i := fun eq => ay (eq.symm ▸ ai)
  obtain ⟨x,hx,_⟩ := (exchange_labels rt ba ha (rt.allClean A ba (not_full rt ba) a ha) hp ap hi ai).1 y
    (mem_erase.mpr ⟨ne,hy⟩)
  have zy : z≠y := fun eq => nz (eq.symm ▸ (show y∈represented G v (exchange A a p) from
    mem_filter.mpr ⟨hy,⟨x,hx⟩⟩))
  have avoid (b) (hb : b∈A.erase a) : ¬G.Adj b z := by
    intro bz
    have one := (rt.allClean A ba (not_full rt ba) b (mem_erase.mp hb).2).2.1
    exact zy (card_le_one.mp one.le z (mem_filter.mpr ⟨hz,bz⟩) y (mem_filter.mpr ⟨hy,others b hb⟩))
  have size : (A.erase a).card=3 := by rw [card_erase_of_mem ha,ba.size]
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<(A.erase a).card)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<((A.erase a).erase b).card by rw [card_erase_of_mem hb,size]; decide)
  have cb := (mem_erase.mp hc).1
  have ca := (mem_erase.mp hc).2
  exact avoid c ca (only_one_avoids rt bb hz nz (mem_insert_of_mem hb) (avoid b hb) c
    (mem_erase.mpr ⟨cb,mem_insert_of_mem ca⟩))

#print axioms gap_exists
#print axioms gap_unique
#print axioms private_at_gap
#print axioms get_private
#print axioms bare_of_avoids
#print axioms only_one_avoids
#print axioms some_avoids
#print axioms swap_contradiction
end
end Erdos151.Order67.G13.Swap
