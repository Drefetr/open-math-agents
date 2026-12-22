import order67_lean.pathrank.Numbering

/-! A prescribed path gives an ordinary minimal obstruction.
Every unrestricted colouring of the path core gives its two path
edges opposite colours. Duplicate the first endpoint in a fresh copy.
The two copies of the first edge must now have the same colour. Glue
these edges to the prescribed path, then minimise the union. -/

namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q H B M : Host} {v x y z i j : V}

private theorem fresh_labels (H : Host) (size : order H ≤ 33) :
    ∃ f g : V → V, ∀ i, support H i → outside H (f i) ∧ g (f i) = i := by
  let A := (List.finRange 67).filter (fun i => decide (support H i))
  let D := (List.finRange 67).filter (fun i => decide (outside H i))
  have len : A.length ≤ D.length := by
    change order H ≤ count (outside H)
    have := outside_count H
    omega
  have nod : D.Nodup := (List.nodup_finRange 67).sublist List.filter_sublist
  have code (i : V) (h : support H i) : ∃ a : Fin A.length, A.get a = i :=
    List.mem_iff_get.mp (by simp [A,h])
  let f := fun i => if h : support H i then
    D.get (Fin.castLE len (Classical.choose (code i h))) else i
  have decode (j : V) : ∃ k, ∀ i, support H i → f i = j → k = i := by
    by_cases some : ∃ i, support H i ∧ f i = j
    · obtain ⟨k,s,rfl⟩ := some
      refine ⟨k,?_⟩
      intro i t e
      simp only [f,dif_pos s,dif_pos t] at e
      have eq : Classical.choose (code i t) = Classical.choose (code k s) :=
        Fin.ext ((List.getElem_inj nod).mp e)
      exact (Classical.choose_spec (code k s)).symm.trans
        ((congrArg A.get eq.symm).trans (Classical.choose_spec (code i t)))
    exact ⟨j,fun i h e => (some ⟨i,h,e⟩).elim⟩
  refine ⟨f,fun j => Classical.choose (decode j),fun i h => ⟨?_,Classical.choose_spec
    (decode (f i)) i h rfl⟩⟩
  have mem : f i ∈ D := by
    simp only [f,dif_pos h]
    exact D.get_mem _
  exact of_decide_eq_true (List.mem_filter.mp mem).2

private theorem unequal (p : PathCore Q H v x y z) {c : Paint} (ok : Good H c) :
    c x y ≠ c y z := by
  intro same
  apply p.fails
  apply (PathCore.blue_iff_red p.xy p.yz p.xz).mpr
  by_cases h : c x y = false
  · exact ⟨_,ok,h,same.symm.trans h⟩
  refine ⟨fun a b => !c a b,⟨fun a b => congrArg Bool.not (ok.1 a b),?_⟩,
    by simp [h],by simp [← same,h]⟩
  rintro a b d ab bd da ⟨u,t⟩
  exact ok.2 _ _ _ ab bd da ⟨by simpa using u,by simpa using t⟩

private def region (H : Host) (x y z : V) (a : V) : Prop :=
  outside H a ∨ pathSet x y z a

private structure Sender (H B : Host) (x y z : V) : Prop where
  k4 : K4Free B
  separate : ∀ {i j}, B.adj i j → region H x y z i
  overlap : ∀ {i j}, pathSet x y z i → pathSet x y z j → (B.adj i j ↔ H.adj i j)
  equality : ∀ c, Good B c → c x y = c y z
  paint : Colourable B

private theorem sender (p : PathCore Q H v x y z) (k : K4Free H) (size : order H ≤ 33) :
    ∃ B, Sender H B x y z := by
  obtain ⟨f,g,spec⟩ := fresh_labels H size
  have xy : x ≠ y := fun e => H.loopless _ (e ▸ p.xy)
  have yz : y ≠ z := fun e => H.loopless _ (e ▸ p.yz)
  have xz := p.path.ne
  let d := fun a => if a = x ∨ a = z then x else if a = y then y else g a
  let B := cut (pull H d) (region H x y z)
  have dx : d x = x := by simp [d]
  have dy : d y = y := by simp [d,Ne.symm xy,yz]
  have dz : d z = x := by simp [d]
  have inside (a b : V) (ha : pathSet x y z a) (hb : pathSet x y z b) :
      B.adj a b ↔ H.adj a b := by
    have ea : region H x y z a := .inr ha
    have eb : region H x y z b := .inr hb
    change H.adj (d a) (d b) ∧ region H x y z a ∧ region H x y z b ↔ _
    rw [and_iff_left ⟨ea,eb⟩]
    have zx : ¬ H.adj z x := fun t => p.xz (H.symm t)
    have exy := p.xy
    have eyz := p.yz
    have exz := p.xz
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      simp_all only [H.loopless,Graph.symm H exy,Graph.symm H eyz]
  refine ⟨B,⟨?_,fun e => e.2.1,fun a b => inside _ _ a b,?_,?_⟩⟩
  · intro a b c e ab ac ae t
    exact k (d a) (d b) (d c) (d e) ab.1 ac.1 ae.1 ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  · intro c hc
    have opp (u : V) (hu : u = x ∨ u = z) : c u y ≠ c y (f z) := by
      let e := fun a => if a = x then u else if a = y then y else f a
      have spec' (a : V) (sa : support H a) : region H x y z (e a) ∧ d (e a) = a := by
        by_cases hx : a = x
        · subst a
          simp only [e,if_true]
          rcases hu with rfl|rfl
          · exact ⟨.inr (.inl rfl),dx⟩
          · exact ⟨.inr (.inr (.inr rfl)),dz⟩
        by_cases hy : a = y
        · subst a
          simp only [e,if_neg hx,if_true]
          exact ⟨.inr (.inr (.inl rfl)),dy⟩
        obtain ⟨out,back⟩ := spec a sa
        have off : ¬ pathSet x y z (f a) := fun t => out (p.supp _ t)
        unfold pathSet at off
        simp only [e,if_neg hx,if_neg hy]
        refine ⟨.inl out,?_⟩
        unfold d
        rw [if_neg (fun w => off (w.imp_right Or.inr)),if_neg (fun w => off (.inr (.inl w)))]
        exact back
      have edge {a b} (h : H.adj a b) : B.adj (e a) (e b) := by
        obtain ⟨s,t⟩ := spec' _ ⟨_,h⟩
        obtain ⟨u',v'⟩ := spec' _ ⟨_,H.symm h⟩
        exact ⟨show H.adj (d (e a)) (d (e b)) by rwa [t,v'],s,u'⟩
      have ok : Good H (fun a b => c (e a) (e b)) :=
        ⟨fun _ _ => hc.1 ..,fun _ _ _ a b l => hc.2 _ _ _ (edge a) (edge b) (edge l)⟩
      simpa [e,Ne.symm xy,Ne.symm xz,Ne.symm yz] using unequal p ok
    have a := opp x (.inl rfl)
    have b := opp z (.inr rfl)
    rw [hc.1 z y] at b
    cases h : c y (f z) <;> simp [h] at a b <;> exact a.trans b.symm
  · obtain ⟨c,hc⟩ := p.good
    exact ⟨fun i j => c (d i) (d j),fun _ _ => hc.1 ..,
      fun _ _ _ a b e => hc.2 _ _ _ a.1 b.1 e.1⟩

private def junction (H B : Host) : Host where
  adj i j := H.adj i j ∨ B.adj i j
  symm := fun e => e.imp H.symm B.symm
  loopless := fun i e => e.elim (H.loopless i) (B.loopless i)

private theorem Sender.sides (s : Sender H B x y z) {A : Set67}
    (cl : CliqueOn (junction H B) A) :
    (∀ i, A i → support H i) ∨ (∀ i, A i → region H x y z i) := by
  by_cases h : ∃ i, A i ∧ ¬ support H i
  · obtain ⟨i,a,n⟩ := h
    right
    intro j b
    by_cases e : j = i
    · exact .inl (e.symm ▸ n)
    exact s.separate ((cl b a e).resolve_left (fun t => n ⟨_,H.symm t⟩))
  exact .inl fun i a => Classical.byContradiction fun n => h ⟨i,a,n⟩

private theorem Sender.left (s : Sender H B x y z)
    (a : support H i) (b : support H j) (e : (junction H B).adj i j) : H.adj i j := by
  rcases e with e|e
  · exact e
  exact (s.overlap ((s.separate e).resolve_left (fun h => h a))
    ((s.separate (B.symm e)).resolve_left (fun h => h b))).mp e

private theorem Sender.right (s : Sender H B x y z)
    (a : region H x y z i) (b : region H x y z j) (e : (junction H B).adj i j) : B.adj i j := by
  rcases e with e|e
  · exact (s.overlap (a.resolve_left (fun h => h ⟨_,e⟩))
      (b.resolve_left (fun h => h ⟨_,H.symm e⟩))).mpr e
  exact e

private theorem Sender.four (s : Sender H B x y z) (k : K4Free H) :
    K4Free (junction H B) := by
  rw [k4free_iff]
  intro A n cl
  rcases s.sides cl with a|a
  · exact k4free_iff.mp k A n fun i j h e ne => s.left (a i h) (a j e) (cl h e ne)
  · exact k4free_iff.mp s.k4 A n fun i j h e ne => s.right (a i h) (a j e) (cl h e ne)

private theorem Sender.bad (s : Sender H B x y z) (p : PathCore Q H v x y z) :
    ¬ Colourable (junction H B) := by
  rintro ⟨c,hc⟩
  exact unequal p (c := c) ⟨hc.1,fun _ _ _ a b d =>
    hc.2 _ _ _ (.inl a) (.inl b) (.inl d)⟩
    (s.equality c ⟨hc.1,fun _ _ _ a b d => hc.2 _ _ _ (.inr a) (.inr b) (.inr d)⟩)

private theorem partial_blue (p : PathCore Q H v x y z) {R : Host} (sub : Sub R H)
    (missing : ¬ Sub H R) : Blue R (pathSet x y z) := by
  have prep : ∃ c, Good R c ∧ (R.adj x y → c x y = true) ∧ (R.adj y z → c y z = true) := by
    by_cases left : R.adj x y
    · by_cases right : R.adj y z
      · obtain ⟨c,h,b⟩ := p.restore R sub missing left right
        exact ⟨_,h,b _ _ (.inl rfl) (.inr (.inl rfl)),b _ _ (.inr (.inl rfl)) (.inr (.inr rfl))⟩
      obtain ⟨c,h,b⟩ := PathCore.normalise (p.good.mono sub) x y
      exact ⟨_,h,fun _ => b,fun e => (right e).elim⟩
    obtain ⟨c,h,b⟩ := PathCore.normalise (p.good.mono sub) y z
    exact ⟨_,h,fun e => (left e).elim,fun _ => b⟩
  obtain ⟨c,h,a,b⟩ := prep
  refine ⟨_,h,?_⟩
  rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) e
  · exact (R.loopless _ e).elim
  · exact a e
  · exact (p.xz (sub e)).elim
  · exact (h.1 ..).trans (a (R.symm e))
  · exact (R.loopless _ e).elim
  · exact b e
  · exact (p.xz (sub (R.symm e))).elim
  · exact (h.1 ..).trans (b (R.symm e))
  · exact (R.loopless _ e).elim

private theorem Sender.blue (s : Sender H B x y z) (p : PathCore Q H v x y z) :
    Blue B (pathSet x y z) := by
  obtain ⟨c,h,a⟩ := PathCore.normalise s.paint x y
  have b := (s.equality c h).symm.trans a
  refine ⟨_,h,?_⟩
  intro i j hi hj e
  have f := (s.overlap hi hj).mp e
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · exact (H.loopless _ f).elim
  · exact a
  · exact (p.xz f).elim
  · exact (h.1 ..).trans a
  · exact (H.loopless _ f).elim
  · exact b
  · exact (p.xz (H.symm f)).elim
  · exact (h.1 ..).trans b
  · exact (H.loopless _ f).elim

private theorem Sender.contains (s : Sender H B x y z) (p : PathCore Q H v x y z)
    (sub : Sub M (junction H B)) (bad : ¬ Colourable M) : Sub H M := by
  apply Classical.byContradiction
  intro missing
  let R := cut M (support H)
  have rh : Sub R H := fun _ _ e => s.left e.2.1 e.2.2 (sub e.1)
  obtain ⟨c,hc,bc⟩ := partial_blue p rh (fun full => missing (full.trans (cut_sub ..)))
  obtain ⟨d,hd,bd⟩ := s.blue p
  let f := fun i j => if support H i ∧ support H j then c i j else d i j
  have sym (i j : V) : f i j = f j i := by
    unfold f
    by_cases a : support H i <;> by_cases b : support H j <;> simp [a,b,hc.1 i j,hd.1 i j]
  have fromB {i j} (a : region H x y z i) (b : region H x y z j)
      (e : M.adj i j) : f i j = d i j := by
    unfold f
    split
    · rename_i t
      have ai := a.resolve_left (fun h => h t.1)
      have bj := b.resolve_left (fun h => h t.2)
      exact (bc i j ai bj ⟨e,t⟩).trans (bd i j ai bj (s.right a b (sub e))).symm
    rfl
  have alt {i j} (a : ¬ support H i) (e : M.adj i j) : region H x y z j :=
    s.separate (((junction H B).symm (sub e)).resolve_left (fun h => a ⟨_,H.symm h⟩))
  apply bad
  refine ⟨f,sym,?_⟩
  rintro i j l ij jl li ⟨u,t⟩
  have second (a : region H x y z i) (b : region H x y z j)
      (e : region H x y z l) : False := by
    rw [fromB a b ij,fromB b e jl] at u
    rw [fromB b e jl,fromB e a li] at t
    exact hd.2 i j l (s.right a b (sub ij)) (s.right b e (sub jl))
      (s.right e a (sub li)) ⟨u,t⟩
  by_cases a : support H i
  · by_cases b : support H j
    · by_cases e : support H l
      · simp only [f,a,b,e,and_self,if_true] at u t
        exact hc.2 i j l ⟨ij,a,b⟩ ⟨jl,b,e⟩ ⟨li,e,a⟩ ⟨u,t⟩
      exact second (alt e li) (alt e (M.symm jl)) (.inl e)
    exact second (alt b (M.symm ij)) (.inl b) (alt b jl)
  exact second (.inl a) (alt a ij) (alt a (M.symm li))

/-- The auxiliary obstruction agrees on the full induced support,
and retains each entire neighbourhood outside the prescribed path. -/
structure PathExtension (H M : Host) (X : Set67) : Prop where
  free : K4Free M
  minimal : Minimal M
  sub : Sub H M
  induced : ∀ {i j}, support H i → support H j → M.adj i j → H.adj i j
  same : ∀ {i}, support H i → ¬ X i → M.adj i = H.adj i

theorem extend_path (p : PathCore Q H v x y z) (k : K4Free H) (size : order H ≤ 33) :
    ∃ M, PathExtension H M (pathSet x y z) := by
  obtain ⟨B,s⟩ := sender p k size
  obtain ⟨M,sub,m⟩ := exists_minimal (s.bad p)
  have inc := s.contains p sub m.1
  refine ⟨M,(s.four k).mono sub,m,inc,fun hi hj e => s.left hi hj (sub e),?_⟩
  intro i hi oi
  funext j
  apply propext
  exact ⟨fun e => (sub e).resolve_right (fun f =>
    oi ((s.separate f).resolve_left (fun n => n hi))),fun e => inc e⟩

/-- The path masks and degree-ten fees in the prescribed graph
are recovered from the unprescribed obstruction. -/
structure ShortTables : Prop where
  words : ∀ Q, K4Free Q → Minimal Q → WordTest Q
  pivots : ∀ H x y z, H.adj x y → H.adj y z → ¬ H.adj x z → x ≠ z →
    Failure.Critical H (pathSet x y z) → PivotCensus H x y z

end Erdos151.Order67.Master
