import order67_lean.failure65.Side

/-! The subdivided-edge exception in the ten-position orientation census.
The three classes need no cardinality constraints. Isolates in X are allowed. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

/-- A is joined to B,C,z. Only bc can be missing between B and C.
The only neighbours of z in B and C are b and c. -/
structure Jay (K : Host) (W A B C : Set67) (b c z : V) : Prop where
  cover : ∀ i, W i → A i ∨ B i ∨ C i ∨ i = z
  ca : ClassSet K A
  cb : ClassSet K B
  cc : ClassSet K C
  ab : Joined K A B
  ac : Joined K A C
  az : ∀ ⦃i⦄, A i → K.adj i z
  bc : ∀ ⦃i j⦄, B i → C j → ¬ K.adj i j → i = b ∧ j = c
  zb : ∀ ⦃i⦄, B i → K.adj i z → i = b
  zc : ∀ ⦃i⦄, C i → K.adj i z → i = c
  bb : B b
  cc' : C c
  ne : b ≠ c
  bz : K.adj b z
  cz : K.adj c z

variable {K : Host} {W X A B C : Set67} {b c z : V}

namespace Jay

theorem swap (j : Jay K W A B C b c z) : Jay K W A C B c b z := by
  refine ⟨?_,j.ca,j.cc,j.cb,j.ac,j.ab,j.az,?_,j.zc,j.zb,j.cc',j.bb,Ne.symm j.ne,j.cz,j.bz⟩
  · intro i wi
    rcases j.cover i wi with a|b|c|z
    · exact .inl a
    · exact .inr (.inr (.inl b))
    · exact .inr (.inl c)
    · exact .inr (.inr (.inr z))
  · intro u v cu bv uv
    exact And.symm (j.bc bv cu (fun vu => uv (K.symm vu)))

theorem dis (j : Jay K W A B C b c z) (i : V) (bi : B i) (ci : C i) : False := by
  obtain ⟨ib,ic⟩ := j.bc bi ci (K.loopless i)
  exact j.ne (ib.symm.trans ic)

private noncomputable def tint (A B : Set67) (z i : V) : Fin 4 :=
  if i = z then 3 else if A i then 0 else if B i then 1 else 2

private theorem spec (j : Jay K W A B C b c z) {i : V} (wi : W i) :
    (tint A B z i = 0 ↔ A i) ∧ (tint A B z i = 1 ↔ B i) ∧
    (tint A B z i = 2 ↔ C i) ∧ (tint A B z i = 3 ↔ i = z) := by
  have az : A i → i ≠ z := fun ai h => K.loopless z (h ▸ j.az ai)
  have bz : B i → i ≠ z := fun bi h => j.cb j.bb (h ▸ bi) j.bz
  have cz : C i → i ≠ z := fun ci h => j.cc j.cc' (h ▸ ci) j.cz
  have ab : A i → ¬ B i := fun ai bi => K.loopless i (j.ab ai bi)
  have ac : A i → ¬ C i := fun ai ci => K.loopless i (j.ac ai ci)
  rcases j.cover i wi with ai|bi|ci|iz
  · simp [tint,ai,az ai,ab ai,ac ai]
  · simp [tint,bi,bz bi,show ¬ A i from fun ai => ab ai bi,show ¬ C i from j.dis i bi]
  · simp [tint,ci,cz ci,show ¬ A i from fun ai => ac ai ci,show ¬ B i from fun bi => j.dis i bi ci]
  · simp [tint,iz,show ¬ A z from fun h => K.loopless _ (j.az h),
      show ¬ B z from fun h => j.cb j.bb h j.bz,show ¬ C z from fun h => j.cc j.cc' h j.cz]

private theorem proper (j : Jay K W A B C b c z) {u v : V}
    (uv : (cut K W).adj u v) : tint A B z u ≠ tint A B z v := by
  obtain ⟨ua,ub,uc,uz⟩ := j.spec uv.2.1
  obtain ⟨va,vb,vc,vz⟩ := j.spec uv.2.2
  intro eq
  rcases j.cover u uv.2.1 with au|bu|cu|hu
  · exact j.ca au (va.mp (eq.symm.trans (ua.mpr au))) uv.1
  · exact j.cb bu (vb.mp (eq.symm.trans (ub.mpr bu))) uv.1
  · exact j.cc cu (vc.mp (eq.symm.trans (uc.mpr cu))) uv.1
  · have hv := vz.mp (eq.symm.trans (uz.mpr hu))
    exact K.loopless v ((hu.trans hv.symm) ▸ uv.1)

/-- The red pairs on the four classes are BC and Az, or AB, Bz and Cz. -/
private def arrow (mode : Bool) (i k : Fin 4) : Bool :=
  if mode then decide ((i = 1 ∧ k = 2) ∨ (i = 0 ∧ k = 3))
  else decide ((i = 0 ∧ k = 1) ∨ ((i = 1 ∨ i = 2) ∧ k = 3))

private def tone (mode : Bool) (i k : Fin 4) : Bool :=
  !(arrow mode i k || arrow mode k i)

private theorem check : ∀ m i k t, i ≠ k → k ≠ t → t ≠ i →
    ¬ (tone m i k = tone m k t ∧ tone m k t = tone m t i) := by decide

private noncomputable def paint (A B : Set67) (z : V) (m : Bool) : Paint :=
  fun u v => tone m (tint A B z u) (tint A B z v)

private theorem good (j : Jay K W A B C b c z) (m : Bool) :
    Good (cut K W) (paint A B z m) := by
  refine ⟨fun u v => by simp [paint,tone,Bool.or_comm],?_⟩
  exact fun _ _ _ uv vw wu => check m _ _ _ (j.proper uv) (j.proper vw) (j.proper wu)

private theorem red_first (j : Jay K W A B C b c z) {u v} (wu : W u) (wv : W v) :
    paint A B z true u v = false ↔
      (B u ∧ C v ∨ A u ∧ v = z) ∨ (B v ∧ C u ∨ A v ∧ u = z) := by
  obtain ⟨ua,ub,uc,uz⟩ := j.spec wu
  obtain ⟨va,vb,vc,vz⟩ := j.spec wv
  simp only [paint,tone,Bool.not_eq_false',Bool.or_eq_true,arrow,if_true,decide_eq_true_eq,ua,ub,uc,uz,va,vb,vc,vz]

private theorem red_second (j : Jay K W A B C b c z) {u v} (wu : W u) (wv : W v) :
    paint A B z false u v = false ↔
      (A u ∧ B v ∨ (B u ∨ C u) ∧ v = z) ∨ (A v ∧ B u ∨ (B v ∨ C v) ∧ u = z) := by
  obtain ⟨ua,ub,uc,uz⟩ := j.spec wu
  obtain ⟨va,vb,vc,vz⟩ := j.spec wv
  simp only [paint,tone,Bool.not_eq_false',Bool.or_eq_true,arrow,Bool.false_eq_true,if_false,decide_eq_true_eq,ua,ub,uc,uz,va,vb,vc,vz]

private theorem no_a (j : Jay K W A B C b c z) (h4 : K4Free K)
    {u i} (g : Group K X B C u) (ai : A i) (ui : K.adj u i) : False := by
  obtain ⟨_,v,w,bv,cw,vw,uv,uw⟩ := g
  exact h4 u i v w ui uv uw ⟨j.ab ai bv,vw,K.symm (j.ac ai cw)⟩

/-- Red BC and Az. Rows seeing BC cannot see A. The chosen endpoints
of red Az edges lie in A and have a common neighbour z. -/
theorem first (j : Jay K W A B C b c z) (h4 : K4Free K) (tf : NoTriangle K X)
    (cover : ∀ i, support K i → ¬ X i → W i) {f} (side : Side K X B C f) :
    Blue K X := by
  let P := Pick K X B C f
  let extra := fun u i => A i ∧ K.adj u z
  apply blue_of_rows (A := fun u i => P u i ∨ extra u i) tf cover (j.good true)
  constructor
  · intro u i k xu wi wk ui uk ik red
    rcases (j.red_first wi wk).mp red with (⟨bi,ck⟩|⟨ai,rfl⟩)|(⟨bk,ci⟩|⟨ak,rfl⟩)
    · exact (pick_hit f xu bi ck ik ui uk).imp Or.inl Or.inl
    · exact .inl (.inr ⟨ai,uk⟩)
    · exact (pick_hit f xu bk ci (K.symm ik) uk ui).symm.imp Or.inl Or.inl
    · exact .inr (.inr ⟨ak,ui⟩)
  · rintro u i k _ _ _ ui uk ik _ (pi|ei) (pk|ek)
    · exact pick_avoid j.cb j.cc pi pk ik
    · exact j.no_a h4 pi.1 ek.1 uk
    · exact j.no_a h4 pk.1 ei.1 ui
    · exact j.ca ei.1 ek.1 ik
  · rintro u v i _ _ _ uv ui vi (pi|ei) (qi|fi)
    · exact side u v i uv ui vi pi qi
    · exact j.no_a h4 pi.1 fi.1 ui
    · exact j.no_a h4 qi.1 ei.1 vi
    · exact label_independent h4 (j.az ei.1) ui ei.2 vi fi.2 uv

/-- Red AB together with bz and cz. Select z at rows seeing bz and c at
rows seeing cz. If both are selected, the edge between them is red. -/
theorem second (j : Jay K W A B C b c z) (h4 : K4Free K) (tf : NoTriangle K X)
    (cover : ∀ i, support K i → ¬ X i → W i) {f} (side : Side K X A B f) :
    Blue K X := by
  let P := Pick K X A B f
  let extra := fun u i => (i = z ∧ K.adj u b) ∨ (i = c ∧ K.adj u z)
  have miss {u i k} (p : P u i) (e : extra u k) (uk : K.adj u k) : False := by
    obtain ⟨_,r,_,ar,_,_,ur,_⟩ := p.1
    rcases e with ⟨rfl,ub⟩|⟨rfl,uz⟩
    · exact h4 u r b k ur ub uk ⟨j.ab ar j.bb,j.bz,K.symm (j.az ar)⟩
    · exact h4 u r k z ur uk uz ⟨j.ac ar j.cc',j.cz,K.symm (j.az ar)⟩
  have separate {u v i} (p : P u i) (e : extra v i) : False := by
    rcases p.2 with ⟨ai,_⟩|⟨bi,_⟩ <;> rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact K.loopless _ (j.az ai)
    · exact K.loopless _ (j.ac ai j.cc')
    · exact j.cb j.bb bi j.bz
    · exact j.dis _ bi j.cc'
  apply blue_of_rows (A := fun u i => P u i ∨ extra u i) tf cover (j.good false)
  constructor
  · intro u i k xu wi wk ui uk ik red
    rcases (j.red_second wi wk).mp red with (⟨ai,bk⟩|⟨bi|ci,rfl⟩)|(⟨ak,bi⟩|⟨bk|ck,rfl⟩)
    · exact (pick_hit f xu ai bk ik ui uk).imp Or.inl Or.inl
    · exact .inr (.inr (.inl ⟨rfl,j.zb bi ik ▸ ui⟩))
    · exact .inl (.inr (.inr ⟨j.zc ci ik,uk⟩))
    · exact (pick_hit f xu ak bi (K.symm ik) uk ui).symm.imp Or.inl Or.inl
    · exact .inl (.inr (.inl ⟨rfl,j.zb bk (K.symm ik) ▸ uk⟩))
    · exact .inr (.inr (.inr ⟨j.zc ck (K.symm ik),ui⟩))
  · rintro u i k _ wi wk ui uk ik blue (pi|ei) (pk|ek)
    · exact pick_avoid j.ca j.cb pi pk ik
    · exact miss pi ek uk
    · exact miss pk ei ui
    · apply Bool.noConfusion (blue.symm.trans ((j.red_second wi wk).mpr ?_))
      rcases ei with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases ek with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (K.loopless _ ik).elim
      · exact .inr (.inr ⟨.inr j.cc',rfl⟩)
      · exact .inl (.inr ⟨.inr j.cc',rfl⟩)
      · exact (K.loopless _ ik).elim
  · rintro u v i _ _ _ uv ui vi (pi|ei) (qi|fi)
    · exact side u v i uv ui vi pi qi
    · exact separate pi fi
    · exact separate qi ei
    · rcases ei with ⟨rfl,ub⟩|⟨rfl,uz⟩
      · rcases fi with ⟨_,vb⟩|⟨rfl,_⟩
        · exact label_independent h4 j.bz ub ui vb vi uv
        · exact K.loopless _ j.cz
      · rcases fi with ⟨rfl,_⟩|⟨_,vz⟩
        · exact K.loopless _ j.cz
        · exact label_independent h4 j.cz ui uz vi vz uv

/-- Once every AB row is an AC row, the only missing BC pair forces
b to be present in every AB row. Hence the A side works throughout. -/
theorem forced (j : Jay K W A B C b c z) (h4 : K4Free K)
    (same : ∀ u, Group K X A B u → Group K X A C u) :
    Side K X A B (fun _ => true) := by
  have sees {u} (h : Group K X A B u) : K.adj u b := by
    obtain ⟨_,_,k,_,ck,_,_,uk⟩ := same u h
    obtain ⟨_,r,s,ar,bs,rs,ur,us⟩ := h
    have miss : ¬ K.adj s k :=
      fun sk => h4 u r s k ur us uk ⟨rs,sk,K.symm (j.ac ar ck)⟩
    exact (j.bc bs ck miss).1 ▸ us
  intro u v i uv ui vi p q
  have ai : A i := (p.2.resolve_right (fun h => Bool.noConfusion h.2)).1
  exact label_independent h4 (j.ab ai j.bb) ui (sees p.1) vi (sees q.1) uv

end Jay

/-- The BC rows are disjoint from both sets of rows involving A. Five
BC rows and eight AC rows exhaust X, so any remaining AB row sees AC. -/
theorem jay_blue (h4 : K4Free K) (tf : NoTriangle K X)
    (cover : ∀ i, support K i → ¬ X i → W i) (small : count X ≤ 13)
    (j : Jay K W A B C b c z) : Blue K X := by
  by_cases few : count (Group K X B C) ≤ 4
  · obtain ⟨_,f⟩ := side_four tf j.dis (.inl few)
    exact j.first h4 tf cover f
  by_cases less : count (Group K X A C) ≤ 7
  · obtain ⟨_,f⟩ := side_seven h4 tf j.ac less
    exact j.swap.second h4 tf cover f
  apply j.second h4 tf cover
    (f := fun _ => true)
  apply j.forced h4
  intro u g
  apply Classical.byContradiction
  intro miss
  let R := fun v => Group K X A C v ∨ Group K X A B v
  have more : count (Group K X A C) < count R :=
    count_lt (fun _ h => .inl h) (show R u from .inr g) miss
  have bound := count_disjoint_le (U := X) (S := Group K X B C) (T := R)
    (fun _ h => h.1) (fun _ h => h.elim (fun a => a.1) (fun a => a.1)) (by
      rintro v vc (⟨_,_,_,ai,_,_,vi,_⟩ | ⟨_,_,_,ai,_,_,vi,_⟩) <;>
        exact j.no_a h4 vc ai vi)
  omega

end Erdos151.Order67.Failure
