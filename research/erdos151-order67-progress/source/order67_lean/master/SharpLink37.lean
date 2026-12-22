import order67_lean.master.LinkUpper

/-! Equality in the usual nonbipartite triangle-free bound is impossible
for a critical link. Each vertex outside the maximum neighbourhood and
the chosen edge would have all its neighbours in this smaller set.
A further edge then forces a star outside the independent set, and its
centre can be moved across the cut at a cost of at most one edge. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices PathRank
open scoped Classical
open private LinkUpper.shrink LinkUpper.add LinkUpper.one LinkUpper.bound
  from order67_lean.master.LinkUpper
variable {G M : Host} {P A S : Set67}

namespace SharpLink

def rigid (M : Host) (P : Set67) : Prop :=
  ∀ (B : Set67) (x : V) (Y : Set67), count Y ≤ 1 →
  (∀ i j, P i → P j → M.adj i j → (B i ↔ B j) →
    (i = x ∧ Y j) ∨ (j = x ∧ Y i)) → False

private theorem critical (v : V) (hv : active G v) :
    rigid (marked G) ((marked G).adj v) := by
  intro B x Y lim hits
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hv
  apply WitnessCore.no_split w.2 s
  refine ⟨fun i => decide (B i),?_⟩
  have test (i j : V) (a : Q.adj v i) (b : Q.adj v j) (e : Q.adj i j)
      (same : decide (B i) = decide (B j)) : (i = x ∧ Y j) ∨ (j = x ∧ Y i) := by
    apply hits i j (w.1 a) (w.1 b) (w.1 e)
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp same
  intro i j k l ai aj ij a ak al kl b
  rcases test _ _ ai aj ij a with ⟨m,n⟩|⟨m,n⟩ <;>
    rcases test _ _ ak al kl b with ⟨r,t⟩|⟨r,t⟩
  · exact .inl ⟨m.trans r.symm,Exterior41.one lim n t⟩
  · exact .inr ⟨m.trans r.symm,Exterior41.one lim n t⟩
  · exact .inr ⟨Exterior41.one lim n t,m.trans r.symm⟩
  exact .inl ⟨Exterior41.one lim n t,m.trans r.symm⟩

private theorem star (R : rigid M P) (ind : ∀ i j, A i → A j → ¬ M.adj i j)
    (x : V) (u : into M A x ≤ 1)
    (hit : ∀ i j, P i → P j → M.adj i j → ¬ A i → ¬ A j → i = x ∨ j = x) : False := by
  apply R (fun i => A i ∨ i = x) x _ u
  intro i j pi pj ij eq
  by_cases h : A i ∨ i = x
  · rcases h with ai | rfl
    · rcases eq.mp (.inl ai) with aj|rfl
      · exact False.elim (ind i j ai aj ij)
      exact .inr ⟨rfl,ai,M.symm ij⟩
    rcases eq.mp (.inr rfl) with aj|rfl
    · exact .inl ⟨rfl,aj,ij⟩
    exact False.elim (M.loopless _ ij)
  have t := mt eq.mpr h
  exact False.elim ((hit i j pi pj ij (fun a => h (.inl a)) (fun a => t (.inl a))).elim
    (fun e => h (.inr e)) (fun e => t (.inr e)))

private theorem full (sub : ∀ i, S i → P i) (top : ∀ i, P i → into M P i ≤ count A)
    (tight : ((count P:Int)-count S)*count A ≤ mass M P S - mass M S S)
    (i : V) (pi : P i) (si : ¬ S i) : count A ≤ into M S i := by
  by_contra bad
  have save : mass M P S - mass M S S + Exterior41.total (fun j => keep (j=i) 1) ≤
      (count P:Int)*count A - (count S:Int)*count A := by
    unfold mass
    rw [← total_keep,← total_keep,← total_sub,← total_sub,← total_add]
    apply Exterior41.total_le
    intro j
    by_cases h : j = i
    · subst j
      simp only [keep,if_pos pi,if_neg si]
      omega
    by_cases e : S j
    · simp [keep,h,e,sub _ e]
    by_cases p : P j
    · have le : into M S j ≤ into M P j := count_mono fun k t => ⟨sub k t.1,t.2⟩
      have := top j p
      simp only [keep,if_neg h,if_neg e,if_pos p]
      omega
    simp [keep,h,e,p]
  rw [indicator,count_singleton] at save
  rw [Int.sub_mul] at tight
  omega

set_option maxHeartbeats 2500000 in
private theorem outside {x y : V} (R : rigid M P)
    (ind : ∀ i j, A i → A j → ¬ M.adj i j)
    (tf : ∀ i j k, P i → P j → P k → ¬ Tri M i j k)
    (sub : ∀ i, A i → P i) (top : ∀ i, P i → into M P i ≤ count A)
    (px : P x) (py : P y) (nx : ¬ A x) (ny : ¬ A y) (xy : M.adj x y)
    (size : count A ≤ into M A x + into M A y)
    (all : ∀ i, P i → ¬ A i → i ≠ x → i ≠ y →
      count A ≤ into M (fun j => (A j ∨ j=x) ∨ j=y) i) : False := by
  let B := fun j => (A j ∨ j=x) ∨ j=y
  have smaller : ∀ j, B j → P j := by
    rintro _ ((a|rfl)|rfl)
    · exact sub _ a
    · exact px
    exact py
  have restrict (i j) (pi : P i) (pj : P j) (ei : ¬ A i) (ix : i ≠ x)
      (iy : i ≠ y) (ij : M.adj i j) : B j := by
    by_contra no
    have lt : into M B i < into M P i :=
      count_lt (fun _ h => ⟨smaller _ h.1,h.2⟩) ⟨pj,ij⟩ (fun h => no h.1)
    have := all _ pi ei ix iy
    have := top i pi
    unfold B at lt
    omega
  have extra (r s : V) (pr : P r) (ps : P s) (_nr : ¬ A r) (ns : ¬ A s) (rs : M.adj r s)
      (order : (r=x ∧ s=y) ∨ (r=y ∧ s=x)) (i : V) (pi : P i)
      (ei : ¬ A i) (ix : i ≠ x) (iy : i ≠ y) (ri : M.adj r i) :
      into M A r ≤ 1 ∧ into M A r + 2 ≤ count A := by
    have si : ¬ M.adj i s := fun is' => tf r i s pr pi ps ⟨ri,is',M.symm rs⟩
    have le : into M B i ≤ into M A i + count (fun j => j = r) := by
      apply count_cover_le
      intro j e
      rcases e with ⟨(aj|h)|h,t⟩
      · exact .inl ⟨aj,t⟩
      · rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inr h
        exact False.elim (si (h ▸ t))
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (si (h ▸ t))
      exact .inr h
    rw [count_singleton] at le
    have dis : into M A i + into M A r ≤ count A := by
      apply count_disjoint_le (fun _ e => e.1) (fun _ e => e.1)
      intro j e h
      exact tf r i j pr pi (sub _ e.1) ⟨ri,e.2,M.symm h.2⟩
    let Z := fun j => j = s ∨ j = i
    have two : 2 ≤ count Z := by
      have pair : count (fun j => j=s) + count (fun j => j=i) ≤ count Z :=
        count_disjoint_le (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e h =>
          by rcases order with ⟨_,r⟩|⟨_,r⟩ <;> first | exact iy (h.symm.trans (e.trans r)) | exact ix (h.symm.trans (e.trans r)))
      rwa [count_singleton,count_singleton] at pair
    have more : into M A r + count Z ≤ into M P r := by
      apply count_disjoint_le (fun j e => ⟨sub j e.1,e.2⟩)
      · rintro j (rfl|rfl)
        · exact ⟨ps,rs⟩
        exact ⟨pi,ri⟩
      rintro _ a (rfl|rfl)
      · exact ns a.1
      exact ei a.1
    have := all _ pi ei ix iy
    have := top r pr
    unfold B at le
    omega
  have sx (i : V) (pi : P i) (ei : ¬ A i) (ix : i ≠ x) (iy : i ≠ y) (xi : M.adj x i) :=
    extra x y px py nx ny xy (.inl ⟨rfl,rfl⟩) i pi ei ix iy xi
  have sy (i : V) (pi : P i) (ei : ¬ A i) (ix : i ≠ x) (iy : i ≠ y) (yi : M.adj y i) :=
    extra y x py px ny nx (M.symm xy) (.inr ⟨rfl,rfl⟩) i pi ei ix iy yi
  have single (i j : V) (pi : P i) (pj : P j) (ij : M.adj i j) (ei : ¬ A i) (ej : ¬ A j) :
      (i=x ∧ j=y) ∨ (j=x ∧ i=y) := by
    have ex (r s) (pr : P r) (ps : P s) (rs : M.adj r s) (er : ¬ A r) (es : ¬ A s) :
        r=x ∨ r=y := by
      by_cases rx : r=x
      · exact .inl rx
      by_cases ry : r=y
      · exact .inr ry
      have pair := restrict _ _ pr ps er rx ry rs
      have branch (a b) (_pa : P a) (_pb : P b) (_ab : M.adj a b) (_na : ¬ A a)
          (sa : into M A a ≤ 1) (lb : 2 ≤ into M A b)
          (un : ∀ z, P z → ¬ A z → z ≠ x → z ≠ y → M.adj b z → into M A b ≤ 1)
          (ord : (a=x ∧ b=y) ∨ (a=y ∧ b=x)) : False := by
        apply star R ind a sa
        intro u v pu pv uv nu nv
        by_cases ua : u=a
        · exact .inl ua
        by_cases va : v=a
        · exact .inr va
        have off (k) (ka : k ≠ a) (kb : k ≠ b) : k ≠ x ∧ k ≠ y := by
          rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨ka,kb⟩
          exact ⟨kb,ka⟩
        have ub : u ≠ b := by
          intro e
          have vb : v ≠ b := fun t => M.loopless _ (e.trans t.symm ▸ uv)
          have h := off v va vb
          have := un v pv nv h.1 h.2 (e ▸ uv)
          omega
        have vb : v ≠ b := by
          intro e
          have h := off u ua ub
          have := un u pu nu h.1 h.2 (e ▸ M.symm uv)
          omega
        have h := off u ua ub
        have t := off v va vb
        rcases restrict _ _ pu pv nu h.1 h.2 uv with (av|q)|q
        · exact False.elim (nv av)
        · exact False.elim (t.1 q)
        exact False.elim (t.2 q)
      rcases pair with (t|rfl)|rfl
      · exact False.elim (es t)
      · have e := sx _ pr er rx ry (M.symm rs)
        exact False.elim (branch _ _ px py xy nx e.1 (by omega)
          (fun i a b c d f => (sy i a b c d f).1) (.inl ⟨rfl,rfl⟩))
      have e := sy _ pr er rx ry (M.symm rs)
      exact False.elim (branch _ _ py px (M.symm xy) ny e.1 (by omega)
        (fun i a b c d f => (sx i a b c d f).1) (.inr ⟨rfl,rfl⟩))
    have ne : i ≠ j := fun e => M.loopless _ (e ▸ ij)
    rcases ex _ _ pi pj ij ei ej with h|h <;> rcases ex _ _ pj pi (M.symm ij) ej ei with t|t
    · exact False.elim (ne (h.trans t.symm))
    · exact .inl ⟨h,t⟩
    · exact .inr ⟨t,h⟩
    exact False.elim (ne (h.trans t.symm))
  apply R A x (fun i => i=y) (count_singleton y).le
  intro i j pi pj ij same
  have na : ¬ A i := fun h => ind i j h (same.mp h) ij
  exact single _ _ pi pj ij na (mt same.mpr na)

private theorem sharpen (R : rigid M P)
    (sub : ∀ v, A v → P v) (ind : ∀ x y, A x → A y → ¬ M.adj x y)
    (top : ∀ v, P v → into M P v ≤ count A)
    (tf : ∀ x y z, P x → P y → P z → ¬ Tri M x y z)
    {x y : V} (px : P x) (py : P y) (nx : ¬ A x) (ny : ¬ A y) (xy : M.adj x y) :
    edges (cut M P) ≤ ((count P : Int) - 1)^2 / 4 := by
  let T : Set67 := fun z => A z ∨ z = x
  let S : Set67 := fun z => T z ∨ z = y
  have ne : y ≠ x := fun h => M.loopless _ (h ▸ xy)
  have nt : ¬ T y := fun p => p.elim ny ne
  have smaller (v) : S v → P v := by
    rintro ((a|rfl)|rfl)
    · exact sub v a
    · exact px
    exact py
  have size : (count S : Int) = (count A : Int) + 2 := by
    have t : count S = count T + 1 := LinkUpper.one nt
    have u : count T = count A + 1 := LinkUpper.one nx
    omega
  have both : into M A x + into M A y ≤ count A := by
    apply count_disjoint_le (fun _ e => e.1) (fun _ e => e.1)
    intro z a b
    exact tf x y z px py (sub _ a.1) ⟨xy,b.2,M.symm a.2⟩
  have base : mass M S S ≤ 2 * ((into M A x : Int) + into M A y) + 2 := by
    have nil : mass M A A = 0 := by
      unfold mass
      rw [← total_zero]
      apply total_congr
      intro i
      by_cases t : A i
      · have eq : into M A i = 0 := count_empty fun j e => ind _ _ t e.1 e.2
        simp [keep,t,eq]
      simp [keep,t]
    have more : into M T y ≤ into M A y + 1 := by
      rw [← count_singleton x]
      exact count_cover_le fun _ h => h.1.imp_left fun a => ⟨a,h.2⟩
    have first : mass M T T = _ := LinkUpper.add (M := M) nx
    have second : mass M S S = _ := LinkUpper.add (M := M) nt
    omega
  have p := LinkUpper.shrink M smaller top
  have q := LinkUpper.shrink M smaller (fun v h => Nat.le_trans
    (count_mono (fun _ e => And.intro (smaller _ e.1) e.2) :
      into M S v ≤ into M P v) (top v h))
  rw [mass_eq,mass_symm] at p

  by_contra bad
  have lower : ((count P:Int)-count S)*count A ≤ mass M P S - mass M S S := by
    by_contra no
    have improve := LinkUpper.bound (n := (count P:Int)) (m := edges (cut M P) + 1) size (by omega)
    omega
  have exactSize : count A ≤ into M A x + into M A y := by
    by_contra no
    have improve := LinkUpper.bound (n := (count P:Int)) (m := edges (cut M P) + 1) size (by omega)
    omega
  apply outside R ind tf sub top px py nx ny xy exactSize
  intro i pi ei ix iy
  apply full smaller top lower i pi
  rintro ((a|e)|e)
  · exact ei a
  · exact ix e
  exact iy e

end SharpLink

theorem sharp_link (k : K4Free G) (v : V)
    (hv : active G v) :
    linkEdges (marked G) v ≤ ((degree (marked G) v : Int)-1)^2 / 4 := by
  let M := marked G
  let P := M.adj v
  have pos : ∃ u, P u := by
    have m := minJ k v hv
    have d := degree_mono (G := J G) (H := M) (cut_sub ..) v
    exact WitnessCore.support_iff_degree_pos.mpr (by omega : 0 < degree M v)
  obtain ⟨A,_,z,pz,top,a,_,_⟩ := maxcut M P pos
  have tf : ∀ x y z, P x → P y → P z → ¬ Tri M x y z :=
    (k.mono (marked_sub G)) v
  have ind (x y) (ax : A x) (ay : A y) : ¬ M.adj x y :=
    fun e => tf z x y pz (a _ ax).1 (a _ ay).1 ⟨(a _ ax).2,e,M.symm (a _ ay).2⟩
  have edge : ∃ x y, P x ∧ P y ∧ ¬ A x ∧ ¬ A y ∧ M.adj x y := by
    apply Classical.byContradiction
    intro none
    obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hv
    apply WitnessCore.no_split w.2 s
    refine ⟨fun i => decide (A i),?_⟩
    intro x y i j qx qy xy eq
    exfalso
    have vx : P x := w.1 qx
    have vy : P y := w.1 qy
    have hit : M.adj x y := w.1 xy
    by_cases ax : A x
    · have ay : ¬ A y := fun h => ind _ _ ax h hit
      simp [ax,ay] at eq
    have ay : A y := Classical.byContradiction (fun b => none ⟨x,y,vx,vy,ax,b,hit⟩)
    simp [ax,ay] at eq
  obtain ⟨x,y,px,py,nx,ny,xy⟩ := edge
  exact SharpLink.sharpen (SharpLink.critical v hv) (fun i t => (a i t).1) ind top tf px py nx ny xy


end Erdos151.Order67.Master
