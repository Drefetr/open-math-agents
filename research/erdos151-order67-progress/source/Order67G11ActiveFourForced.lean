import Order67G11ActiveFourPath

/-! The two required degree-four vertices are the centre of the
two-edge path and the vertex outside it. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds RootedColoring G12
open scoped Classical

variable {V : Type} [Fintype V] {L F : SimpleGraph V} {A B : Finset V}


theorem forced_four (order : Fintype.card V = 8) (tri : F.CliqueFree 3)
    (diam : DiameterTwo F) (ind : F.IsIndepSet A) (mx : ∀ T : Finset V, F.IsIndepSet T → T.card ≤ A.card)
    (size : A.card = 4) (sub : L ≤ F) (bad : ¬ DegreeEight.NearBipartite L)
    (two : ∀ a : V, ∃ b c, b ≠ c ∧ L.Adj a b ∧ L.Adj a c) :
    ∃ x w, x ≠ w ∧ 4 ≤ L.degree x ∧ 4 ≤ L.degree w := by
  let B := univ \ A
  have mem (a : V) : a ∈ B ↔ a ∉ A := by simp [B]
  have card : B.card = 4 := by rw [show B = univ \ A from rfl,
    card_sdiff_of_subset (subset_univ A),card_univ,order,size]
  have no (x y z w : V) (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hw : w ∉ A)
      (xy : L.Adj x y) (zw : L.Adj z w) : x=z ∨ x=w ∨ y=z ∨ y=w := by
    by_contra! ne
    exact no_two_pairs tri diam ind mx size (fun v => (mem v).mpr) (fun v => (mem v).mp)
      card ((mem _).mpr hx) ((mem _).mpr hy) ((mem _).mpr hz) ((mem _).mpr hw)
      (sub xy) (sub zw) ne.1 ne.2.1 ne.2.2.1 ne.2.2.2
  have sep (a b) (ha : a ∈ A) (hb : b ∈ A) (ab : L.Adj a b) :=
    ind ha hb ab.ne (sub ab)
  obtain ⟨x,y,z,hx,hy,hz,yz,xy,xz⟩ := path_in_four bad
    (fun _ ha _ hb ne e => ind ha hb ne (sub e)) no (card_pos.mp (by omega))
  have nt {a b c : V} (ab : L.Adj a b) (ac : L.Adj a c) (bc : L.Adj b c) :=
    tri _ (is3Clique_triple_iff.mpr ⟨sub ab,sub ac,sub bc⟩)
  have centre (a b) (ha : a ∉ A) (hb : b ∉ A) (ab : L.Adj a b) : a=x ∨ b=x := by
    have p := no a b x y ha hb hx hy ab xy
    have q := no a b x z ha hb hx hz ab xz
    by_contra! ne
    rcases p with g|g|h|h <;> rcases q with i|i|j|j <;> subst_vars <;>
      first | exact ne.1 rfl | exact ne.2 rfl | exact yz rfl | exact nt xy xz ab | exact nt xz xy ab
  have line : ({x,y,z} : Finset V) ⊆ B := by
    simp [insert_subset_iff,mem,hx,hy,hz]
  have rest : (B \ {x,y,z}).card = 1 := by
    rw [card_sdiff_of_subset line,card]
    simp [xy.ne,xz.ne,yz]
  obtain ⟨w,hw⟩ := card_eq_one.mp rest
  have unique (t) (ht : t ∉ A) (tx : t ≠ x) (ty : t ≠ y) (tz : t ≠ z) : t = w := by
    have h : t ∈ B \ {x,y,z} := mem_sdiff.mpr ⟨(mem _).mpr ht,by simp [tx,ty,tz]⟩
    rwa [hw,mem_singleton] at h
  have wm : w ∈ B \ {x,y,z} := by simp [hw]
  obtain ⟨out,xw,yw,zw⟩ : w ∉ A ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w := by
    simp only [mem_sdiff,mem,mem_insert,mem_singleton,not_or] at wm
    exact ⟨wm.1,Ne.symm wm.2.1,Ne.symm wm.2.2.1,Ne.symm wm.2.2.2⟩
  have common {a} (ha : a ∈ A) (xa : L.Adj x a) : L.Adj w a := by
    have one (t) (tx : t ≠ x) (at' : L.Adj a t) : t=w :=
      unique t (fun m => sep a t ha m at') tx
        (fun e => nt xa xy (e ▸ at')) (fun e => nt xa xz (e ▸ at'))
    obtain ⟨b,c,ne,ab,ac⟩ := two a
    by_cases bx : b=x
    · exact (one c (fun h => ne (bx.trans h.symm)) ac) ▸ ac.symm
    exact (one b bx ab) ▸ ab.symm
  let f := fun v => decide (v ∈ A ∨ v=x)
  have first (a b) (ab : L.Adj a b) (e : f a = f b) :
      a=x ∧ b ∈ A ∧ L.Adj x b ∨ b=x ∧ a ∈ A ∧ L.Adj x a := by
    simp only [f,decide_eq_decide] at e
    by_cases ha : a ∈ A
    · have hb := (e.mp (Or.inl ha)).resolve_left (fun h => sep a b ha h ab)
      exact Or.inr ⟨hb,ha,hb ▸ ab.symm⟩
    by_cases hb : b ∈ A
    · have h := (e.mpr (Or.inl hb)).resolve_left ha
      exact Or.inl ⟨h,hb,h ▸ ab⟩
    rcases centre a b ha hb ab with h|h
    · exact (ab.ne (h.trans ((e.mp (Or.inr h)).resolve_left hb).symm)).elim
    · exact (ab.ne (((e.mpr (Or.inr h)).resolve_left ha).trans h.symm)).elim
  obtain ⟨a,b,ab,⟨ha,xa⟩,⟨hb,xb⟩⟩ :=
    two_same bad f (fun v => v ∈ A ∧ L.Adj x v) x first
  have wa := common ha xa
  have wb := common hb xb
  have non : ¬L.Adj x w := fun e => nt e xa wa
  let g := fun v => decide (v=x ∨ v=w ∨ (v ∈ A ∧ ¬L.Adj x v))
  have across {u v} (hu : u ∈ A) (hv : v ∉ A) (uv : L.Adj u v) (e : g u = g v) :
      v=w ∧ (u ∈ A ∧ ¬L.Adj x u ∧ L.Adj w u) := by
    have ux : u ≠ x := fun h => hx (h ▸ hu)
    have uw : u ≠ w := fun h => out (h ▸ hu)
    simp only [g,decide_eq_decide] at e
    simp only [hu,hv,ux,uw,false_and,or_false,false_or,true_and] at e
    by_cases xu : L.Adj x u
    · have ne := fun ev => (e.mpr ev) xu
      have vw := unique v (by exact hv) (fun h => ne (Or.inl h))
        (fun t => nt xu xy (t ▸ uv)) (fun t => nt xu xz (t ▸ uv))
      exact (ne (Or.inr vw)).elim
    have vw := (e.mp xu).resolve_left (fun h => xu (h ▸ uv.symm))
    exact ⟨vw,hu,xu,vw ▸ uv.symm⟩
  have second {u v} (uv : L.Adj u v) (e : g u = g v) :
      u=w ∧ (v ∈ A ∧ ¬L.Adj x v ∧ L.Adj w v) ∨ v=w ∧ (u ∈ A ∧ ¬L.Adj x u ∧ L.Adj w u) := by
    by_cases hu : u ∈ A
    · exact Or.inr (across hu (fun h => sep u v hu h uv) uv e)
    by_cases hv : v ∈ A
    · exact Or.inl (across hv hu uv.symm e.symm)
    simp only [g,decide_eq_decide] at e
    simp only [hu,hv,false_and,or_false] at e
    rcases centre u v hu hv uv with h|h
    · have vw := (e.mp (Or.inl h)).resolve_left (fun t => uv.ne (h.trans t.symm))
      exact (non (h ▸ vw ▸ uv)).elim
    · have uw := (e.mpr (Or.inl h)).resolve_left (fun t => uv.ne (t.trans h.symm))
      exact (non (h ▸ uw ▸ uv.symm)).elim
  obtain ⟨c,d,cd,⟨_,nc,wc⟩,⟨_,nd,wd⟩⟩ :=
    two_same bad g (fun v => v ∈ A ∧ ¬L.Adj x v ∧ L.Adj w v) w (fun _ _ => second)
  refine ⟨x,w,xw,four_degree ab ?_ ?_ ?_ ?_ yz xa xb xy xz,
    four_degree ab ?_ ?_ ?_ ?_ cd wa wb wc wd⟩
  · exact fun e => hy (e ▸ ha)
  · exact fun e => hz (e ▸ ha)
  · exact fun e => hy (e ▸ hb)
  · exact fun e => hz (e ▸ hb)
  · exact fun e => nc (e ▸ xa)
  · exact fun e => nd (e ▸ xa)
  · exact fun e => nc (e ▸ xb)
  · exact fun e => nd (e ▸ xb)

#print axioms forced_four
end Erdos151.Order67.G11Core
