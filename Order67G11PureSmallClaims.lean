import Order67G11PureSmallTwins

/-! A private group of size two cannot be missed by two nonadjacent
outsiders. With three private vertices the same principle also applies
after reserving a common protector. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z a b u v w : V}


theorem Five.force_edge (H : Five G x) (hy : y ∈ S G x) {D : Finset V}
    (sub : D ⊆ P G x y) (num : D.card = 2)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (left : ∀ p ∈ D, ¬ G.Adj u p) (right : ∀ p ∈ D, ¬ G.Adj v p) : G.Adj u v := by
  by_contra no
  let B := D ∪ ({u,v} : Finset V)
  have ind : G.IsIndepSet B := by
    intro a ha b hb diff e
    change a ∈ B at ha
    change b ∈ B at hb
    simp only [B,mem_union,mem_insert,mem_singleton] at ha hb
    rcases ha with h|rfl|rfl <;> rcases hb with g|rfl|rfl
    · exact private_independent G x y (sub h) (sub g) diff e
    · exact left _ h e.symm
    · exact right _ h e.symm
    · exact left _ g e
    · exact e.ne rfl
    · exact no e
    · exact right _ g e
    · exact no e.symm
    · exact e.ne rfl
  have free : Safe G ((S G x).erase y ∪ B) := by
    refine safe_union_of_independent ?_ ind ?_
    · intro a ha b hb
      exact independent H.pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    intro a ha b hb
    simp only [B,mem_union,mem_insert,mem_singleton] at hb
    rcases hb with h|rfl|rfl
    · exact (private_contact (sub h)).2 a ha
    · exact zero_contact (mem_of_mem_erase ha) hu
    · exact zero_contact (mem_of_mem_erase ha) hv
  have zz : ({u,v} : Finset V) ⊆ Z G x := insert_subset hu (singleton_subset_iff.mpr hv)
  have dis : Disjoint ((S G x).erase y) B :=
    disjoint_union_right.mpr ⟨(disjoint_P G x y).mono (erase_subset _ _) sub,
      (disjoint_Z G x).mono (erase_subset _ _) zz⟩
  have bound := H.cap _ free
  rw [card_union_of_disjoint dis] at bound
  unfold B at bound
  rw [card_union_of_disjoint ((P_disjoint_Z hy).mono sub zz),
    num,card_erase_of_mem hy,card_S,H.d] at bound
  simp [ne] at bound

noncomputable def hits (G : SimpleGraph V) (x y z : V) :=
  ((P G x y).filter (G.Adj z)).card

noncomputable def spent (G : SimpleGraph V) (x y : V) := ∑ z ∈ Z G x, hits G x y z

theorem Five.second (H : Five G x) (free : TriangleFree G (Z G x))
    (hy : y ∈ S G x) (one : m G x y = 1) : 3 ≤ spent G x y := by
  have sz : (P G x y).card = 2 := by
    unfold m r at one
    rw [H.d] at one
    omega
  let F := (Z G x).filter fun z => hits G x y z = 0
  have small : F.card ≤ 2 := by
    by_contra! many
    have inZ : F ⊆ Z G x := filter_subset _ _
    have miss (z) (hz : z ∈ F) : ∀ p ∈ P G x y, ¬ G.Adj z p := by
      intro p hp e
      have pos : 0 < hits G x y z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
      exact pos.ne' (mem_filter.mp hz).2
    obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge (G:=G) (R:=F)
      (fun a ha b hb c hc => free a (inZ ha) b (inZ hb) c (inZ hc)) many
    exact no (H.force_edge hy Subset.rfl sz (inZ ha) (inZ hb) ne (miss a ha) (miss b hb))
  have le : (Z G x).card ≤ F.card + spent G x y := by
    unfold F spent
    rw [card_filter,← sum_add_distrib]
    simpa only [sum_const,smul_eq_mul,mul_one] using
      sum_le_sum (s:=Z G x) (f:=fun _ => (1 : Nat))
        (g:=fun z => (if hits G x y z = 0 then 1 else 0) + hits G x y z)
        (fun _ _ => by split <;> omega)
  rw [H.five] at le
  omega

structure Collision (G : SimpleGraph V) (x u v : V) : Prop where
  left : u ∈ Z G x
  right : v ∈ Z G x
  edge : G.Adj u v
  marked : ¬ Bare G u v
  first : ¬ A G x u ⊆ A G x v
  second : ¬ A G x v ⊆ A G x u

def Separated (G : SimpleGraph V) (x : V) : Prop :=
  ∀ {u v w z}, Collision G x u v → Collision G x w z → u ≠ w → u ≠ z → v ≠ w → v ≠ z → False

private theorem only_one {p q : V} (one : hits G x y u = 1)
    (hp : p ∈ P G x y) (up : G.Adj u p) (hq : q ∈ P G x y) (uq : G.Adj u q) : q = p := by
  obtain ⟨b,e⟩ := card_eq_one.mp one
  have left : p ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hp,up⟩
  have right : q ∈ (P G x y).filter (G.Adj u) := mem_filter.mpr ⟨hq,uq⟩
  rw [e,mem_singleton] at left right
  exact right.trans left.symm

private theorem Five.incomparable (H : Five G x) (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (uv : G.Adj u v) (one : hits G x y u = 1)
    {p : V} (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    ¬ A G x u ⊆ A G x v := by
  intro incl
  obtain ⟨q,hq,uq,h⟩ := protect H.pure H.cap hu hy
  obtain rfl := only_one one hp up hq uq
  rcases h with bare|⟨a,ha,ua,pa⟩
  · exact bare.2 ⟨v,uv.symm,vp⟩
  have av := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_of_mem_erase ha,ua.symm⟩))).2
  apply H.h4 _ ((G.is3Clique_triple_iff.mpr ⟨uv,up,vp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact ua.symm
  · exact av
  · exact pa.symm

theorem Five.collision (H : Five G x) (hy : y ∈ full G x)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v)
    (one : hits G x y u = 1) (two : hits G x y v = 1)
    {p : V} (hp : p ∈ P G x y) (up : G.Adj u p) (vp : G.Adj v p) :
    Collision G x u v := by
  have sz : ((P G x y).erase p).card = 2 := by
    rw [card_erase_of_mem hp,full_size H.pure H.cap hy,r,H.d]
  have uv := H.force_edge (mem_filter.mp hy).1 (erase_subset _ _) sz hu hv ne
    (fun _ h e => (mem_erase.mp h).1 (only_one one hp up (mem_of_mem_erase h) e))
    (fun _ h e => (mem_erase.mp h).1 (only_one two hp vp (mem_of_mem_erase h) e))
  exact ⟨hu,hv,uv,fun e => e.2 ⟨p,up.symm,vp.symm⟩,H.incomparable hy hu uv one hp up vp,
    H.incomparable hy hv uv.symm two hp vp up⟩

theorem Five.first (H : Five G x) (free : TriangleFree G (Z G x))
    (sep : Separated G x) (hy : y ∈ full G x) : 6 ≤ spent G x y := by
  by_contra! bad
  have one (z) (hz : z ∈ Z G x) : hits G x y z = 1 := by
    have low (u) (hu : u ∈ Z G x) : 1 ≤ hits G x y u := has_contact H.pure H.cap hu hy
    have rest := sum_le_sum (s := (Z G x).erase z) (fun u hu => low u (mem_of_mem_erase hu))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz,H.five] at rest
    unfold spent at bad
    rw [← add_sum_erase _ _ hz] at bad
    have := low z hz
    omega
  have choice (z) (hz : z ∈ Z G x) : ∃ p ∈ P G x y, G.Adj z p := by
    obtain ⟨p,hp,zp,_⟩ := protect H.pure H.cap hz hy
    exact ⟨p,hp,zp⟩
  choose! f mem adj using choice
  have same {u v} (hu : u ∈ Z G x) (hv : v ∈ Z G x) (ne : u ≠ v) (eq : f u = f v) :
      Collision G x u v :=
    H.collision hy hu hv ne (one _ hu) (one _ hv) (mem u hu) (adj u hu) (eq.symm ▸ adj v hv)
  have count : (P G x y).card = 3 := by rw [full_size H.pure H.cap hy,r,H.d]
  obtain ⟨u,hu,v,hv,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=f) (show (P G x y).card < (Z G x).card by rw [count,H.five]; decide) mem
  have uv := same hu hv ne eq
  let R := ((Z G x).erase u).erase v
  have vv := mem_erase.mpr ⟨ne.symm,hv⟩
  have smaller : ((P G x y).erase (f u)).card < R.card := by
    unfold R
    rw [card_erase_of_mem (mem u hu),card_erase_of_mem vv,card_erase_of_mem hu,H.five,count]
    decide
  have remaining (w) (hw : w ∈ R) : f w ∈ (P G x y).erase (f u) := by
    obtain ⟨wv,q⟩ := mem_erase.mp hw
    obtain ⟨wu,ww⟩ := mem_erase.mp q
    refine mem_erase.mpr ⟨fun e => ?_,mem _ ww⟩
    exact free w ww u hu v hv ⟨(same ww hu wu e).edge,(same ww hv wv (e.trans eq)).edge,uv.edge⟩
  obtain ⟨w,hw,z,hz,wz,eq'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to smaller remaining
  obtain ⟨wv,q⟩ := mem_erase.mp hw
  obtain ⟨wu,ww⟩ := mem_erase.mp q
  obtain ⟨zv,q'⟩ := mem_erase.mp hz
  obtain ⟨zu,zz⟩ := mem_erase.mp q'
  exact sep uv (same ww zz wz eq') wu.symm zu.symm wv.symm zv.symm

#print axioms Five.first
#print axioms Five.second
end Erdos151.Order67.G11.PureAnchor.Small
