import Order67G11RepairBase
import Order67PrivateGroups

namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ y, SharedRoot G y 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (v : Fin 67) (d : G.degree v = 13)
  (raw : 2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) +
    ∑ y ∈ markedNbrs G v, markedPrice G X y v ≤ 186 + 2*excess G v)

private theorem join {T : Finset (Fin 67)} {x y : Fin 67}
    (a : Erdos151.Order67.Safe G (insert x T)) (b : Erdos151.Order67.Safe G (insert y T))
    (no : ¬Bare G x y) (avoid : ∀ z ∈ T, ¬(G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)) :
    Erdos151.Order67.Safe G (insert x (insert y T)) := by
  apply Erdos151.Order67.safe_insert b
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact no
    exact a.2 _ (mem_insert_self _ _) _ (mem_insert_of_mem hu)
  · intro u hu w hw tri
    rcases mem_insert.mp hu with eu|hu' <;> rcases mem_insert.mp hw with ew|hw' <;> subst_vars
    · exact G.irrefl tri.2.2
    · exact avoid _ hw' tri
    · exact avoid _ hu' ⟨tri.2.1,tri.1,tri.2.2.symm⟩
    exact a.1 _ (mem_insert_self _ _) _ (mem_insert_of_mem hu') _ (mem_insert_of_mem hw') tri

include cap in
private theorem joint {T : Finset (Fin 67)} {x y : Fin 67}
    (a : Erdos151.Order67.Safe G (insert x T)) (b : Erdos151.Order67.Safe G (insert y T))
    (no : ¬Bare G x y) (xt : x ∉ T) (yt : y ∉ T) (ne : x ≠ y) (size : T.card = 12) :
    ∃ z ∈ T, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  by_contra! bad
  have big := cap _ (join G a b no (fun z hz h => bad z hz h.1 h.2.1 h.2.2))
  rw [card_insert_of_notMem (by simp [ne,xt]),card_insert_of_notMem yt,size] at big
  omega

theorem out {i x : Fin 67} (hx : x ∈ repairGroup G v i) : x ∉ G.neighborFinset v := by
  simpa using (mem_coverOutsiders.mp (mem_repairGroup.mp hx).1).2

include h4 cap d in
theorem joint_support {i x y : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (hy : y ∈ repairGroup G v i) (ne : x ≠ y) :
    ∃ a ∈ (G.neighborFinset v).erase i, G.Adj x y ∧ G.Adj x a ∧ G.Adj y a := by
  have adj := fun z h => meets_of_mem_repairGroup G v i z
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v) hi h
  exact joint G cap (mem_repairGroup.mp hx).2.2 (mem_repairGroup.mp hy).2.2
    (not_bare_of_common (adj _ hx) (adj _ hy).symm)
    (fun h => out G v hx (mem_of_mem_erase h)) (fun h => out G v hy (mem_of_mem_erase h))
    ne (by rw [card_erase_of_mem hi,card_neighborFinset_eq_degree,d])

include h4 cap d raw in
theorem support_bare {i x y a : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (hy : y ∈ repairGroup G v i)
    (ha : a ∈ (G.neighborFinset v).erase i)
    (xy : G.Adj x y) (xa : G.Adj x a) (ya : G.Adj y a) : Bare G v a := by
  have adj := fun z h => meets_of_mem_repairGroup G v i z
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v) hi h
  have ai : ¬G.Adj a i := fun h => no_triangle_in_neighborSet G a h4
    ((G.mem_neighborFinset _ _).mpr xa.symm) ((G.mem_neighborFinset _ _).mpr ya.symm)
    ((G.mem_neighborFinset _ _).mpr h) ⟨xy,adj _ hx,adj _ hy⟩
  have lack (u) (hu : u ∈ repairGroup G v i) (ua : G.Adj u a) : a ∉ contactUTarget G v u := by
    intro bad
    obtain ⟨_,z,hz,az⟩ := mem_filter.mp bad
    have zi : z ≠ i := fun e => ai (e ▸ az)
    exact (mem_repairGroup.mp hu).2.2.1 u (mem_insert_self _ _) a (mem_insert_of_mem ha)
      z (mem_insert_of_mem (mem_erase.mpr ⟨zi,commonNeighbours_subset_neighbor hz⟩))
      ⟨ua,(mem_filter.mp hz).2.2,az⟩
  exact clean_of_raw G X h4 cap v d raw (mem_of_mem_erase ha)
    (mem_repairGroup.mp hx).1 (mem_repairGroup.mp hy).1 xa.symm ya.symm xy (lack _ hx xa) (lack _ hy ya)

include h4 cap d raw in
theorem support_twice {i x y : Fin 67} (hi : i ∈ G.neighborFinset v)
    (hx : x ∈ repairGroup G v i) (hy : y ∈ repairGroup G v i) (ne : x ≠ y) :
    ∃ a b, a ≠ b ∧ Bare G v a ∧ Bare G v b ∧
      G.Adj x y ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b := by
  obtain ⟨a,ha,xy,xa,ya⟩ := joint_support G h4 cap v d hi hx hy ne
  have ba := support_bare G X h4 cap v d raw hi hx hy ha xy xa ya
  obtain ⟨p,hp⟩ : (repairGroup G v a).Nonempty := by
    have eq := (paid G h4 cap v d ((charged G X v).trans raw)).2.1 a (mem_of_mem_erase ha)
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at eq
  have bp := bare_of_mem_repairGroup_of_bare_root G v a p
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v) ba hp
  let T := ((G.neighborFinset v).erase i).erase a
  have pt : p ∉ T := fun h => out G v hp (mem_of_mem_erase (mem_of_mem_erase h))
  have ps : Erdos151.Order67.Safe G (insert p T) := by
    apply safe_subset (mem_repairGroup.mp hp).2.2
    refine insert_subset_insert p ?_
    exact fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,mem_of_mem_erase (mem_of_mem_erase h)⟩
  have st (z) (hz : z ∈ repairGroup G v i) (za : G.Adj z a) (nb : ¬Bare G z a) :
      Erdos151.Order67.Safe G (insert z (insert p T)) ∧ z ∉ insert p T ∧ ¬G.Adj z p := by
    have zp : ¬G.Adj z p := fun h => bp.2 ⟨z,h,za⟩
    have diff : z ≠ p := fun e => nb (e.symm ▸ bp)
    refine ⟨join G (safe_subset (mem_repairGroup.mp hz).2.2
      (insert_subset_insert z (erase_subset _ _))) ps (fun h => zp h.1) (fun _ _ h => zp h.1),?_,zp⟩
    exact fun h => (mem_insert.mp h).elim diff (fun h => out G v hz (mem_of_mem_erase (mem_of_mem_erase h)))
  have sx := st x hx xa (not_bare_of_common xy ya)
  have sy := st y hy ya (not_bare_of_common xy.symm xa)
  obtain ⟨b,hb,_,xb,yb⟩ := joint G cap sx.1 sy.1 (not_bare_of_common xa ya.symm)
    sx.2.1 sy.2.1 ne (by rw [card_insert_of_notMem pt]; unfold T
                         rw [card_erase_of_mem ha,card_erase_of_mem hi,card_neighborFinset_eq_degree,d])
  have bt := (mem_insert.mp hb).resolve_left (fun e => sx.2.2 (e ▸ xb))
  have bb := support_bare G X h4 cap v d raw hi hx hy (mem_of_mem_erase bt) xy xb yb
  exact ⟨a,b,(mem_erase.mp bt).1.symm,ba,bb,xy,xa,ya,xb,yb⟩

end Erdos151.Order67.G11.Repair
