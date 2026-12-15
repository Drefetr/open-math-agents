import Order67G11PureAnchorSupport

/-! For a pure degree-eleven root with five zero-contact outsiders, an
outsider triangle forces one with two edges supported by the anchors. -/

namespace Erdos151.Order67.G11.PureAnchor.Small

open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x u v w : V}

private theorem marked_of_common {a b c : V} (ac : G.Adj a c) (bc : G.Adj b c) :
    ¬ Bare G a b :=
  fun e => e.2 ⟨c,ac.symm,bc.symm⟩

private theorem not_bare_reverse {a b : V} (nab : ¬ Bare G a b) : ¬ Bare G b a :=
  fun e => nab ⟨e.1.symm,fun ⟨c,ca,cb⟩ => e.2 ⟨c,cb,ca⟩⟩

theorem triple_support (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (free : ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w))
    (au : ¬ Bare G u v) (bu : ¬ Bare G u w) (cu : ¬ Bare G v w) :
    (G.Adj u v ∧ (∃ y ∈ S G x, u ∈ J G x y ∧ v ∈ J G x y)) ∨
    (G.Adj u w ∧ (∃ y ∈ S G x, u ∈ J G x y ∧ w ∈ J G x y)) ∨
    (G.Adj v w ∧ (∃ y ∈ S G x, v ∈ J G x y ∧ w ∈ J G x y)) := by
  have card : ({u,v,w} : Finset V).card = 3 := by simp [uv,uw,vw]
  have sub : ({u,v,w} : Finset V) ⊆ Z G x := by simp [insert_subset_iff,hu,hv,hw]
  have tf : TriangleFree G {u,v,w} := by
    intro a ha b hb c hc tri
    have cl := G.is3Clique_triple_iff.mpr tri
    have eq : ({a,b,c} : Finset V) = {u,v,w} := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,ha,hb,hc]) (by rw [card,cl.card_eq])
    rw [eq] at cl
    exact free (G.is3Clique_triple_iff.mp cl)
  have marked : ∀ a ∈ ({u,v,w} : Finset V), ∀ b ∈ ({u,v,w} : Finset V), ¬ Bare G a b := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact fun h => h.1.ne rfl
    · exact au
    · exact bu
    · exact not_bare_reverse au
    · exact fun h => h.1.ne rfl
    · exact cu
    · exact not_bare_reverse bu
    · exact not_bare_reverse cu
    · exact fun h => h.1.ne rfl
  obtain ⟨y,hy,a,ha,b,hb,e,ay,by'⟩ :=
    support_Z pure cap sub (by rw [card,r,d]) tf marked
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (e.ne rfl).elim
  · exact .inl ⟨e,y,hy,ay,by'⟩
  · exact .inr (.inl ⟨e,y,hy,ay,by'⟩)
  · exact .inl ⟨e.symm,y,hy,by',ay⟩
  · exact (e.ne rfl).elim
  · exact .inr (.inr ⟨e,y,hy,ay,by'⟩)
  · exact .inr (.inl ⟨e.symm,y,hy,by',ay⟩)
  · exact .inr (.inr ⟨e.symm,y,hy,by',ay⟩)
  · exact (e.ne rfl).elim

private def Hit (G : SimpleGraph V) (x u v : V) : Prop :=
  G.Adj u v ∧ ∃ y ∈ S G x, u ∈ J G x y ∧ v ∈ J G x y

private theorem Hit.rev (h : Hit G x u v) : Hit G x v u := by
  obtain ⟨e,y,hy,a,b⟩ := h
  exact ⟨e.symm,y,hy,b,a⟩

private theorem forced_hit (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : ¬ Bare G u v) (no : ¬ Hit G x u v)
    (gap : ¬ G.Adj u w) (marked : ¬ Bare G v w) :
    Hit G x v w := by
  rcases triple_support pure cap d hu hv hw uv uw vw (fun h => gap h.2.1)
      au (fun h => gap h.1) marked with e | e | e
  · exact (no e).elim
  · exact (gap e.1).elim
  · exact e

private theorem forced_adj (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : ¬ Bare G u v) (no : ¬ Hit G x u v)
    (gap : ¬ G.Adj u w) : G.Adj v w := by
  by_contra n
  exact n (forced_hit pure cap d hu hv hw uv uw vw au no gap (fun h => n h.1)).1

theorem wedge (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (five : (Z G x).card = 5) (bad : ¬ TriangleFree G (Z G x)) :
    ∃ u ∈ Z G x, ∃ v ∈ Z G x, ∃ w ∈ Z G x,
      G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      (∃ y ∈ S G x, u ∈ J G x y ∧ v ∈ J G x y) ∧
      (∃ y ∈ S G x, u ∈ J G x y ∧ w ∈ J G x y) := by
  by_contra no
  have stop {a b c : V} (ha : a ∈ Z G x) (hb : b ∈ Z G x) (hc : c ∈ Z G x)
      (bc : G.Adj b c) (ab : Hit G x a b) (ac : Hit G x a c) : False :=
    no ⟨a,ha,b,hb,c,hc,ab.1,ac.1,bc,ab.2,ac.2⟩
  -- Choose the vertex of a triangle at which both incident edges lack support.
  obtain ⟨y,hy,a,ha,b,hb,ya,yb,ab,nay,nby⟩ :
      ∃ y ∈ Z G x, ∃ a ∈ Z G x, ∃ b ∈ Z G x,
        G.Adj y a ∧ G.Adj y b ∧ G.Adj a b ∧ ¬ Hit G x y a ∧ ¬ Hit G x y b := by
    unfold TriangleFree at bad
    push Not at bad
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := bad
    by_cases s : Hit G x a b
    · exact ⟨c,hc,a,ha,b,hb,ac.symm,bc.symm,ab,
        fun t => stop ha hb hc bc s t.rev,fun t => stop hb ha hc ac s.rev t.rev⟩
    by_cases t : Hit G x a c
    · exact ⟨b,hb,a,ha,c,hc,ab.symm,bc,ac,fun u => s u.rev,
        fun u => stop hc ha hb ab t.rev u.rev⟩
    exact ⟨a,ha,b,hb,c,hc,ab,ac,bc,s,t⟩
  let R := Z G x \ {y,a,b}
  have mem {p : V} (hp : p ∈ R) :
      p ∈ Z G x ∧ y ≠ p ∧ a ≠ p ∧ b ≠ p := by
    simp only [R,mem_sdiff,mem_insert,mem_singleton,not_or] at hp
    exact ⟨hp.1,Ne.symm hp.2.1,Ne.symm hp.2.2.1,Ne.symm hp.2.2.2⟩
  have card : R.card = 2 := by
    have h : ({y,a,b} : Finset V) ⊆ Z G x := by
      simp [insert_subset_iff,hy,ha,hb]
    unfold R
    rw [card_sdiff_of_subset h,five]
    simp [ya.ne,yb.ne,ab.ne]
  have mya : ¬ Bare G y a := marked_of_common yb ab
  have myb : ¬ Bare G y b := marked_of_common ya ab.symm
  -- If p misses y then it is forced into two supported edges through a and b.
  have touch {p : V} (hp : p ∈ R) : G.Adj y p := by
    obtain ⟨pz,yp,ap,bp⟩ := mem hp
    by_contra gap
    have ea := forced_adj pure cap d hy ha pz ya.ne yp ap mya nay gap
    have eb := forced_adj pure cap d hy hb pz yb.ne yp bp myb nby gap
    have sa := forced_hit pure cap d hy ha pz ya.ne yp ap mya nay gap
      (marked_of_common ab eb.symm)
    have sb := forced_hit pure cap d hy hb pz yb.ne yp bp myb nby gap
      (marked_of_common ab.symm ea.symm)
    exact stop pz ha hb ab sa.rev sb.rev
  have miss {p : V} (hp : p ∈ R) : ¬ G.Adj a p ∨ ¬ G.Adj b p := by
    by_contra! h
    apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨ya,yb,ab⟩).insert (a := p) ?_)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (touch hp).symm
    · exact h.1.symm
    · exact h.2.symm
  have supported {p : V} (hp : p ∈ R) (mark : ¬ Bare G y p) : Hit G x y p := by
    obtain ⟨pz,yp,ap,bp⟩ := mem hp
    rcases miss hp with gap | gap
    · exact forced_hit pure cap d ha hy pz ya.symm.ne ap yp (not_bare_reverse mya)
        (fun h => nay h.rev) gap mark
    · exact forced_hit pure cap d hb hy pz yb.symm.ne bp yp (not_bare_reverse myb)
        (fun h => nby h.rev) gap mark
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp card
  have hp : p ∈ R := by rw [eq]; simp
  have hq : q ∈ R := by rw [eq]; simp
  have yp := touch hp
  have yq := touch hq
  by_cases e : G.Adj p q
  · exact stop hy (mem hp).1 (mem hq).1 e
      (supported hp (marked_of_common yq e))
      (supported hq (marked_of_common yp e.symm))
  -- If q misses c on the original triangle, p must see c with support.
  have finish {c : V} (hc : c ∈ Z G x) (yc : G.Adj y c)
      (cp : c ≠ p) (cq : c ≠ q) (gap : ¬ G.Adj c q) : False := by
    have pc := forced_hit pure cap d (mem hq).1 (mem hp).1 hc pq.symm cq.symm cp.symm
      (fun h => e h.1.symm) (fun h => e h.1.symm) (fun h => gap h.symm)
      (marked_of_common yp.symm yc.symm)
    exact stop (mem hp).1 hy hc yc (supported hp (marked_of_common yc pc.1)).rev pc
  rcases miss hq with gap | gap
  · exact finish ha ya (mem hp).2.2.1 (mem hq).2.2.1 gap
  · exact finish hb yb (mem hp).2.2.2 (mem hq).2.2.2 gap

#print axioms triple_support
#print axioms wedge
end Erdos151.Order67.G11.PureAnchor.Small
