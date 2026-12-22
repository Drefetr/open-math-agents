import order67_lean.lower33.Lower33

/-! Edge-minimal failure with the two path edges retained. The prescribed
colour is true (Exterior41.Blue). All degrees and triangles here belong to the
individual witness or its subgraph, never to a relabelled host. -/

namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

def pathSet (x y z : V) : Set67 := fun i => i = x ∨ i = y ∨ i = z

structure BadPath (Q : Host) (v x y z : V) : Prop where
  vx : Q.adj v x
  vy : Q.adj v y
  vz : Q.adj v z
  xy : Q.adj x y
  yz : Q.adj y z
  xz : ¬ Q.adj x z
  ne : x ≠ z
  fails : ¬ Blue (minus Q v) (pathSet x y z)

structure PathCore (Q H : Host) (v x y z : V) : Prop where
  path : BadPath Q v x y z
  sub : Sub H (minus Q v)
  xy : H.adj x y
  yz : H.adj y z
  good : Colourable H
  fails : ¬ Blue H (pathSet x y z)
  restore : ∀ R, Sub R H → ¬ Sub H R → R.adj x y → R.adj y z → Blue R (pathSet x y z)

variable {Q H : Host} {v x y z w u : V}

private theorem right_ne {F : Host} {i j : V} (e : F.adj i j) : j ≠ i :=
  fun h => F.loopless i (h ▸ e)

/-- Minimise over subgraphs retaining both edges. Unrestricted colourability
comes from deleting v in Q, before imposing any prescription. -/
theorem BadPath.core (p : BadPath Q v x y z) (m : Minimal Q) :
    ∃ H, PathCore Q H v x y z := by
  let P (F : Host) := Sub F (minus Q v) ∧ F.adj x y ∧ F.adj y z ∧
    ¬ Blue F (pathSet x y z)
  obtain ⟨H,⟨s,a,b,h⟩,least⟩ := minimise (fun F => pairs F.adj) P (minus Q v)
    ⟨fun _ _ e => e,⟨p.xy,right_ne p.vx,right_ne p.vy⟩,
      ⟨p.yz,right_ne p.vy,right_ne p.vz⟩,p.fails⟩
  refine ⟨H,p,s,a,b,(unrestricted m (Q.symm p.vx)).mono s,h,?_⟩
  intro R sub proper xy yz
  exact Classical.byContradiction fun bad =>
    least R ⟨sub.trans s,xy,yz,bad⟩ (sub.proper_iff.mp proper)

namespace PathCore

theorem subQ (p : PathCore Q H v x y z) : Sub H Q := fun _ _ e => (p.sub e).1

theorem centre (p : PathCore Q H v x y z) : ¬ support H v :=
  fun ⟨_,e⟩ => (p.sub e).2.1 rfl

theorem supp (p : PathCore Q H v x y z) : ∀ i, pathSet x y z i → support H i := by
  rintro i (rfl | rfl | rfl)
  · exact ⟨_,p.xy⟩
  · exact ⟨_,p.yz⟩
  · exact ⟨_,H.symm p.yz⟩

theorem minimal (p : PathCore Q H v x y z) :
    ∀ R, Sub R H → ¬ Sub H R → Sub (cut H (pathSet x y z)) R → Blue R (pathSet x y z) :=
  fun R s n h => p.restore R s n (h ⟨p.xy,.inl rfl,.inr (.inl rfl)⟩)
    (h ⟨p.yz,.inr (.inl rfl),.inr (.inr rfl)⟩)

/-- The old colouring is prescribed even if edges of the path are chords
of the deleted star. Both are unchanged by the restoration. -/
theorem no_split (p : PathCore Q H v x y z) (hw : support H w)
    (out : ¬ pathSet x y z w) : ¬ WitnessCore.Split H (H.adj w) := by
  obtain ⟨j,wj⟩ := hw
  have keep : Sub (cut H (pathSet x y z)) (minus H w) :=
    fun _ _ e => ⟨e.1,fun eq => out (eq ▸ e.2.1),fun eq => out (eq ▸ e.2.2)⟩
  obtain ⟨c,hc,blue⟩ := p.minimal (minus H w) (cut_sub ..)
    (fun s => (s wj).2.1 rfl) keep
  intro split
  obtain ⟨f,hf,eq⟩ := WitnessCore.restore_vertex (Q := H) (v := w) hc split
  apply p.fails
  refine ⟨f,hf,?_⟩
  intro i j a b e
  have old := keep ⟨e,a,b⟩
  exact (eq i j old).trans (blue i j a b old)

theorem minimum (p : PathCore Q H v x y z) (k : K4Free Q) (hw : support H w)
    (out : ¬ pathSet x y z w) : 8 ≤ degree H w :=
  Nat.le_of_not_gt fun small => p.no_split hw out (WitnessCore.split_of_le_seven
    (WitnessCore.link_triangleFree (k.mono p.subQ) w) (show degree H w ≤ 7 by omega))

theorem omitted (p : PathCore Q H v x y z) (k : K4Free Q) (vu : Q.adj v u)
    (light : degree Q u = 8) (out : ¬ pathSet x y z u) : ¬ support H u := by
  intro hu
  have := p.minimum k hu out
  have lt : degree H u < degree Q u :=
    count_lt (fun _ e => p.subQ e) (Q.symm vu) (fun e => (p.sub e).2.2 rfl)
  omega

/-- The free-edge codegree restriction. At least one endpoint lies
outside the three positions, so deleting this edge keeps the prescription. -/
theorem two_triangles (p : PathCore Q H v x y z) (e : H.adj w u)
    (free : ¬ (pathSet x y z w ∧ pathSet x y z u)) :
    ∃ a b, a ≠ b ∧ H.adj w a ∧ H.adj u a ∧ H.adj w b ∧ H.adj u b := by
  have keep : Sub (cut H (pathSet x y z)) (withoutEdge H w u) := by
    rintro i j ⟨ij,hi,hj⟩
    refine ⟨ij,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact free ⟨hi,hj⟩
    · exact free ⟨hj,hi⟩
  obtain ⟨c,hc,blue⟩ := p.minimal (withoutEdge H w u) (fun _ _ t => t.1)
    (fun s => (s e).2 (.inl ⟨rfl,rfl⟩)) keep
  apply Classical.byContradiction
  intro few
  obtain ⟨f,hf,eq⟩ := hc.restore_edge (fun a b wa ua wb ub =>
    Classical.byContradiction fun ne => few ⟨a,b,ne,wa,ua,wb,ub⟩)
  apply p.fails
  refine ⟨f,hf,?_⟩
  intro i j a b ij
  have old := keep ⟨ij,a,b⟩
  exact (eq i j old).trans (blue i j a b old)

theorem total_path (p : PathCore Q H v x y z) (f : V → Int) :
    total (fun i => keep (pathSet x y z i) (f i)) = f x + f y + f z := by
  have h (i : V) : keep (pathSet x y z i) (f i) =
      keep (i = x) (f x) + keep (i = y) (f y) + keep (i = z) (f z) := by
    by_cases a : i = x
    · subst i
      simp [keep,pathSet,(right_ne p.xy).symm,p.path.ne]
    by_cases b : i = y
    · subst i
      simp [keep,pathSet,a,(right_ne p.yz).symm]
    by_cases c : i = z
    · subst i
      simp [keep,pathSet,a,b]
    simp [keep,pathSet,a,b,c]
  rw [total_congr h,total_add,total_add,total_keep,total_keep,total_keep]
  simp only [count_singleton,Int.natCast_one,Int.one_mul]

theorem count_path (p : PathCore Q H v x y z) : count (pathSet x y z) = 3 := by
  have eq := p.total_path (fun _ => 1)
  rw [indicator] at eq
  omega

theorem cut_degrees (p : PathCore Q H v x y z) :
    degree (cut H (pathSet x y z)) x = 1 ∧ degree (cut H (pathSet x y z)) y = 2 ∧
    degree (cut H (pathSet x y z)) z = 1 := by
  let J := cut H (pathSet x y z)
  have xy : J.adj x y := ⟨p.xy,.inl rfl,.inr (.inl rfl)⟩
  have yz : J.adj y z := ⟨p.yz,.inr (.inl rfl),.inr (.inr rfl)⟩
  have xz : ¬ J.adj x z := fun t => p.path.xz (p.subQ t.1)
  have a : J.adj x = (fun i => i = y) := by
    funext i
    apply propext
    refine ⟨fun t => ?_,fun e => e.symm ▸ xy⟩
    rcases t.2.2 with rfl|rfl|rfl
    · exact (J.loopless _ t).elim
    · rfl
    · exact (xz t).elim
  have b : J.adj z = (fun i => i = y) := by
    funext i
    apply propext
    refine ⟨fun t => ?_,fun e => e.symm ▸ J.symm yz⟩
    rcases t.2.2 with rfl|rfl|rfl
    · exact (xz (J.symm t)).elim
    · rfl
    · exact (J.loopless _ t).elim
  have lo := count_disjoint_le (U := J.adj y) (S := fun i => i = x) (T := fun i => i = z)
    (fun _ e => e.symm ▸ J.symm xy) (fun _ e => e.symm ▸ yz)
    (fun _ e f => p.path.ne (e.symm.trans f))
  have hi := count_cover_le (U := J.adj y) (S := fun i => i = x) (T := fun i => i = z)
    (fun _ e => e.2.2.imp_right fun h => h.resolve_left (right_ne e))
  rw [count_singleton,count_singleton] at lo hi
  change count (J.adj x) = 1 ∧ count (J.adj y) = 2 ∧ count (J.adj z) = 1
  rw [a,b,count_singleton]
  omega

theorem edges_cut (p : PathCore Q H v x y z) : edges (cut H (pathSet x y z)) = 2 := by
  let J := cut H (pathSet x y z)
  have h (i : V) : (degree J i : Int) = keep (pathSet x y z i) (degree J i) := by
    by_cases inX : pathSet x y z i
    · simp [keep,inX]
    have zero : ¬ support J i := fun ⟨_,e⟩ => inX e.2.1
    simp [keep,inX,isolated zero]
  have t := sum_degree J
  rw [total_congr h,p.total_path,twice_edges] at t
  obtain ⟨a,b,c⟩ := p.cut_degrees
  unfold J at t
  omega

private theorem invert {c : Paint} (hc : Good H c) :
    Good H (fun i j => !c i j) := by
  refine ⟨fun a d => congrArg Bool.not (hc.1 a d),?_⟩
  rintro a d e ad de ea ⟨u,t⟩
  exact hc.2 a d e ad de ea ⟨by simpa using u,by simpa using t⟩

theorem normalise (h : Colourable H) (i j : V) :
    ∃ c, Good H c ∧ c i j = true := by
  obtain ⟨c,hc⟩ := h
  by_cases b : c i j = true
  · exact ⟨c,hc,b⟩
  exact ⟨_,invert hc,by simp [b]⟩

theorem xz (p : PathCore Q H v x y z) : ¬ H.adj x z :=
  fun e => p.path.xz (p.subQ e)

private theorem blue_pair (nonedge : ¬ H.adj x z) {c : Paint} (hc : Good H c)
    (a : c x y = true) (b : c y z = true) : Blue H (pathSet x y z) := by
  refine ⟨c,hc,?_⟩
  rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) e
  · exact (H.loopless _ e).elim
  · exact a
  · exact (nonedge e).elim
  · exact (hc.1 ..).trans a
  · exact (H.loopless _ e).elim
  · exact b
  · exact (nonedge (H.symm e)).elim
  · exact (hc.1 ..).trans b
  · exact (H.loopless _ e).elim

/-- Colour interchange connects the two red edges in PathRank.md with
the fixed-true convention on the induced path. -/
theorem blue_iff_red (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) :
    Blue H (pathSet x y z) ↔ ∃ c, Good H c ∧ c x y = false ∧ c y z = false := by
  constructor
  · rintro ⟨c,hc,blue⟩
    have a := blue x y (.inl rfl) (.inr (.inl rfl)) xy
    have b := blue y z (.inr (.inl rfl)) (.inr (.inr rfl)) yz
    exact ⟨_,invert hc,by simp [a],by simp [b]⟩
  · rintro ⟨c,hc,a,b⟩
    exact blue_pair xz (invert hc) (by simp [a]) (by simp [b])

/-- On deleting a path position, at most one prescription remains.
Normalise the unrestricted colouring on that edge. Every assignment to the
deleted star fixing the prescribed spokes then has a conflict in its link. -/
theorem star_conflict (p : PathCore Q H v x y z) (hw : pathSet x y z w) :
    ∃ c, Good H c ∧ ∀ b : V → Bool, (∀ i, H.adj w i → pathSet x y z i → b i = true) →
      ∃ i j, H.adj w i ∧ H.adj w j ∧ H.adj i j ∧ b i = c i j ∧ c i j = b j := by
  obtain ⟨c,hc,norm⟩ := normalise p.good (if w = x then y else x) (if w = x then z else y)
  refine ⟨c,hc,?_⟩
  intro b fixed
  apply Classical.byContradiction
  intro no
  let f : Paint := fun i j => if i = w then b j else if j = w then b i else c i j
  have sym (i j : V) : f i j = f j i := by
    by_cases a : i = w <;> by_cases d : j = w <;> simp [f,a,d,hc.1 i j]
  have centre_bad (i j : V) (a : H.adj w i) (d : H.adj i j) (e : H.adj j w)
      (r : f w i = f i j) (s : f i j = f j w) : False := by
    rw [sym j w] at s
    simp only [f,if_true,right_ne a,right_ne (H.symm e),if_false] at r s
    exact no ⟨i,j,a,H.symm e,d,r,s⟩
  have hf : Good H f := by
    refine ⟨sym,?_⟩
    rintro i j k ij jk ki ⟨r,s⟩
    by_cases iw : i = w
    · subst i; exact centre_bad j k ij jk ki r s
    by_cases jw : j = w
    · subst j; exact centre_bad k i jk ki ij s (r.trans s).symm
    by_cases kw : k = w
    · subst k; exact centre_bad i j ki ij jk (r.trans s).symm r
    simp only [f,iw,jw,kw,if_false] at r s
    exact hc.2 i j k ij jk ki ⟨r,s⟩
  apply p.fails
  apply blue_pair p.xz hf
  · by_cases a : x = w
    · subst w; simpa [f] using fixed y p.xy (.inr (.inl rfl))
    by_cases d : y = w
    · subst w; rw [sym]; simpa [f] using fixed x (H.symm p.xy) (.inl rfl)
    simpa [f,a,d,Ne.symm a] using norm
  · by_cases a : y = w
    · subst w; simpa [f] using fixed z p.yz (.inr (.inr rfl))
    by_cases d : z = w
    · subst w; rw [sym]; simpa [f] using fixed y (H.symm p.yz) (.inr (.inl rfl))
    have wx := hw.resolve_right (fun h => h.elim (Ne.symm a) (Ne.symm d))
    simp only [if_pos wx] at norm; simpa [f,a,d] using norm

theorem no_cut (p : PathCore Q H v x y z) (hw : pathSet x y z w) (b : V → Bool)
    (fixed : ∀ i, H.adj w i → pathSet x y z i → b i = true)
    (proper : ∀ i j, H.adj w i → H.adj w j → H.adj i j → b i ≠ b j) : False := by
  obtain ⟨_,_,h⟩ := p.star_conflict hw
  obtain ⟨i,j,a,d,e,r,s⟩ := h b fixed
  exact proper i j a d e (r.trans s)

private theorem touches (p : PathCore Q H v x y z) (hw : pathSet x y z w)
    (one : ∀ i, H.adj w i → pathSet x y z i → i = y) : Common H w y := by
  obtain ⟨c,hc,h⟩ := p.star_conflict hw
  let b := fun i => if i = y then true else c w i
  obtain ⟨i,j,a,d,e,r,s⟩ := h b (fun i hi hi' => if_pos (one i hi hi'))
  by_cases iy : i = y
  · subst i; exact ⟨j,H.symm d,H.symm e⟩
  by_cases jy : j = y
  · subst j; exact ⟨i,H.symm a,e⟩
  simp only [b,iy,jy,if_false] at r s
  exact (hc.2 w i j a e (H.symm d) ⟨r,s.trans (hc.1 w j)⟩).elim

private theorem end_left (p : PathCore Q H v x y z) :
    ∀ i, H.adj x i → pathSet x y z i → i = y := by
  rintro i e (rfl|rfl|rfl)
  · exact (H.loopless _ e).elim
  · rfl
  · exact (p.xz e).elim

private theorem end_right (p : PathCore Q H v x y z) :
    ∀ i, H.adj z i → pathSet x y z i → i = y := by
  rintro i e (rfl|rfl|rfl)
  · exact (p.xz (H.symm e)).elim
  · rfl
  · exact (H.loopless _ e).elim

theorem triangles (p : PathCore Q H v x y z) : Common H x y ∧ Common H y z := by
  obtain ⟨u,uz,uy⟩ := p.touches (.inr (.inr rfl)) p.end_right
  exact ⟨p.touches (.inl rfl) p.end_left,u,uy,uz⟩

private theorem pair_count {S : Set67} {a b : V} (ha : S a) (hb : S b) (ne : a ≠ b) :
    2 ≤ count S := by
  have h := count_disjoint_le (U := S) (S := fun i => i = a) (T := fun i => i = b)
    (fun _ e => e.symm ▸ ha) (fun _ e => e.symm ▸ hb)
    (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at h
  exact h

/-- Choose a free spoke wt witnessing a triangle on the prescribed
spoke. The neighbours of t in the link are independent, of size at least
two. Since the partition fails, there is an edge disjoint from this set
and from t itself. These five positions are distinct. -/
private theorem endpoint (p : PathCore Q H v x y z) (k : K4Free Q)
    (hw : pathSet x y z w) (one : ∀ i, H.adj w i → pathSet x y z i → i = y) :
    5 ≤ degree H w := by
  obtain ⟨t,tw,ty⟩ := p.touches hw one
  have wt := H.symm tw
  have off : ¬ pathSet x y z t := fun h => right_ne (H.symm ty) (one t wt h)
  obtain ⟨a,b,ab,wa,ta,wb,tb⟩ := p.two_triangles wt (fun h => off h.2)
  obtain ⟨_,_,h⟩ := p.star_conflict hw
  obtain ⟨i,j,wi,wj,ij,r,s⟩ := h (fun i => decide (H.adj t i)) (by
    intro i wi hi
    rw [one i wi hi]
    exact decide_eq_true ty)
  have eq : H.adj t i ↔ H.adj t j := decide_eq_decide.mp (r.trans s)
  have ti : ¬ H.adj t i := fun e =>
    (k.mono p.subQ) w t i j wt wi wj ⟨e,ij,H.symm (eq.mp e)⟩
  have tj := mt eq.mpr ti
  have it : i ≠ t := fun e => tj (e ▸ ij)
  have jt : j ≠ t := fun e => ti (e ▸ H.symm ij)
  let A := fun u => H.adj w u ∧ H.adj t u
  let B := fun u => H.adj w u ∧ ¬ H.adj t u
  have two := pair_count (S := A) ⟨wa,ta⟩ ⟨wb,tb⟩ ab
  have two' := pair_count (S := fun u => B u ∧ u ≠ t) ⟨⟨wi,ti⟩,it⟩ ⟨⟨wj,tj⟩,jt⟩
    (right_ne (H.symm ij))
  have three := count_lt (S := fun u => B u ∧ u ≠ t) (T := B) (fun _ h => h.1)
    (show B t from ⟨wt,H.loopless _⟩) (fun h => h.2 rfl)
  have bound : 3 ≤ count B := Nat.lt_of_le_of_lt two' three
  have sum := count_disjoint_le (S := A) (T := B) (U := H.adj w)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h m => m.2 h.2)
  unfold degree
  omega

private theorem middle (p : PathCore Q H v x y z) : 4 ≤ degree H y := by
  let ends (i : V) := i = x ∨ i = z
  obtain ⟨_,_,h⟩ := p.star_conflict (w := y) (.inr (.inl rfl))
  obtain ⟨i,j,yi,yj,ij,r,s⟩ := h (fun i => decide (ends i)) (by
    intro i yi hi
    exact decide_eq_true (hi.imp_right (fun t => t.resolve_left (right_ne yi))))
  have eq : ends i ↔ ends j := decide_eq_decide.mp (r.trans s)
  have out : ¬ ends i := by
    intro ei
    have ej := eq.mp ei
    rcases ei with rfl|rfl <;> rcases ej with rfl|rfl
    · exact H.loopless _ ij
    · exact p.xz ij
    · exact p.xz (H.symm ij)
    · exact H.loopless _ ij
  let A := fun t => H.adj y t ∧ ends t
  let B := fun t => H.adj y t ∧ ¬ ends t
  have a := pair_count (S := A) ⟨H.symm p.xy,.inl rfl⟩ ⟨p.yz,.inr rfl⟩ p.path.ne
  have b := pair_count (S := B) ⟨yi,out⟩ ⟨yj,mt eq.mpr out⟩ (right_ne (H.symm ij))
  have sum := count_disjoint_le (S := A) (T := B) (U := H.adj y)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h m => m.2 h.2)
  unfold degree
  omega

theorem path_bounds (p : PathCore Q H v x y z) (k : K4Free Q) :
    5 ≤ degree H x ∧ 4 ≤ degree H y ∧ 5 ≤ degree H z :=
  ⟨p.endpoint k (.inl rfl) p.end_left,p.middle,p.endpoint k (.inr (.inr rfl)) p.end_right⟩

end PathCore

#print axioms BadPath.core
#print axioms PathCore.omitted
#print axioms PathCore.two_triangles
#print axioms PathCore.edges_cut
#print axioms PathCore.blue_iff_red
#print axioms PathCore.no_cut
#print axioms PathCore.triangles
#print axioms PathCore.path_bounds

end Erdos151.Order67.PathRank
