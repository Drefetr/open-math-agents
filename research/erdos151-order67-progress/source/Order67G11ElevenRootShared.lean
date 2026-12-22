import Order67G11PureSmallClaims

/-! After reserving two private vertices, adding two more outsiders
would exceed the cap. If they both avoid the reserved vertices,
they must be joined by a bare edge or share a supporting anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x y u v : Fin 67}

theorem pair_need (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (hy : y ∈ S G x) {D : Finset (Fin 67)} (sub : D ⊆ P G x y) (num : D.card = 2)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (left : ∀ p ∈ D, ¬ G.Adj u p) (right : ∀ p ∈ D, ¬ G.Adj v p)
    (mark : ¬ Bare G u v) :
    G.Adj u v ∧ (A G x u ∩ A G x v).Nonempty := by
  by_contra no
  let T := ({u,v} : Finset (Fin 67))
  let B := (S G x).erase y
  have zz : T ⊆ Z G x := insert_subset hu (singleton_subset_iff.mpr hv)
  have i : G.IsIndepSet B := fun _ ha _ hb =>
    independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have base : Safe G (B ∪ D) := safe_union_of_independent i
    (fun _ ha _ hb => private_independent G x y (sub ha) (sub hb))
    (fun a ha p hp => (private_contact (sub hp)).2 a ha)
  have safe : Safe G T := by
    constructor
    · rintro a ha b hb c hc ⟨ab,ac,bc⟩
      simp only [T,mem_insert,mem_singleton] at ha hb hc
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
        first | exact ab.ne rfl | exact ac.ne rfl | exact bc.ne rfl
    · intro a ha b hb e
      simp only [T,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact e.1.ne rfl
      · exact mark e
      · exact mark ⟨e.1.symm,fun ⟨w,wu,wv⟩ => e.2 ⟨w,wv,wu⟩⟩
      · exact e.1.ne rfl
  have away (a) (ha : a ∈ D) (t) (ht : t ∈ T) : ¬ G.Adj a t := by
    simp only [T,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact fun e => left _ ha e.symm
    · exact fun e => right _ ha e.symm
  have ext : Safe G ((B ∪ D) ∪ T) := by
    refine safe_union_of_no_cross_triangle base safe ?_ ?_ ?_
    · intro a ha t ht e
      rcases mem_union.mp ha with h|h
      · exact zero_contact (mem_of_mem_erase h) (zz ht) e
      · exact away _ h _ ht e.1
    · rintro a ha b hb t ht ⟨ab,at',bt⟩
      have l := (mem_union.mp ha).resolve_right fun h => away a h t ht at'
      have r := (mem_union.mp hb).resolve_right fun h => away b h t ht bt
      exact i l r ab.ne ab
    · rintro b hb c hc a ha ⟨bc,ba,ca⟩
      have h := mem_of_mem_erase ((mem_union.mp ha).resolve_right fun h => away a h b hb ba.symm)
      simp only [T,mem_insert,mem_singleton] at hb hc
      rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      · exact bc.ne rfl
      · exact no ⟨bc,a,mem_inter.mpr ⟨mem_filter.mpr ⟨h,ba.symm⟩,mem_filter.mpr ⟨h,ca.symm⟩⟩⟩
      · exact no ⟨bc.symm,a,mem_inter.mpr ⟨mem_filter.mpr ⟨h,ca.symm⟩,mem_filter.mpr ⟨h,ba.symm⟩⟩⟩
      · exact bc.ne rfl
  have dis : Disjoint (B ∪ D) T := disjoint_union_left.mpr
    ⟨(disjoint_Z G x).mono (erase_subset _ _) zz,(P_disjoint_Z hy).mono sub zz⟩
  have bound := cap _ ext
  rw [card_union_of_disjoint dis,
    card_union_of_disjoint ((disjoint_P G x y).mono (erase_subset _ _) sub),
    num,card_erase_of_mem hy,card_S,d] at bound
  simp [T,ne] at bound

private theorem only_one {p q : Fin 67} (one : hits G x y u = 1)
    (hp : p ∈ P G x y) (up : G.Adj u p) (hq : q ∈ P G x y) (uq : G.Adj u q) : q = p := by
  obtain ⟨b,e⟩ := card_eq_one.mp one
  have left : p ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hp,up⟩
  have right : q ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hq,uq⟩
  rw [e,mem_singleton] at left right
  exact right.trans left.symm

private theorem incomparable (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (uv : G.Adj u v) (one : hits G x y u = 1)
    {p : Fin 67} (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    ¬ A G x u ⊆ A G x v := by
  intro incl
  obtain ⟨q,hq,uq,h⟩ := protect pure cap hu hy
  obtain rfl := only_one one hp up hq uq
  rcases h with bare|⟨a,ha,ua,pa⟩
  · exact bare.2 ⟨v,uv.symm,vp⟩
  have av := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_of_mem_erase ha,ua.symm⟩))).2
  apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨uv,up,vp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact ua.symm
  · exact av
  · exact pa.symm

theorem collision (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (one : hits G x y u = 1) (two : hits G x y v = 1)
    {p : Fin 67} (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    Collision G x u v ∧ (A G x u ∩ A G x v).Nonempty := by
  have sz : ((P G x y).erase p).card = 2 := by
    rw [card_erase_of_mem hp,full_size pure cap hy,r,d]
  have mark : ¬ Bare G u v := fun e => e.2 ⟨p,up.symm,vp.symm⟩
  obtain ⟨uv,common⟩ := pair_need cap pure d (mem_filter.mp hy).1 (erase_subset _ _) sz hu hv ne
    (fun _ h e => (mem_erase.mp h).1 (only_one one hp up (mem_of_mem_erase h) e))
    (fun _ h e => (mem_erase.mp h).1 (only_one two hp vp (mem_of_mem_erase h) e)) mark
  exact ⟨⟨hu,hv,uv,mark,incomparable h4 cap pure hy hu uv one hp up vp,
    incomparable h4 cap pure hy hv uv.symm two hp vp up⟩,common⟩

theorem shared_hit_adj (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (one : hits G x y u = 1) (two : hits G x y v = 1)
    {p : Fin 67} (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    G.Adj u v :=
  (collision h4 cap pure d hy hu hv ne one two hp up vp).1.edge

#print axioms collision
end Erdos151.Order67.G11.PureAnchor.Eleven
