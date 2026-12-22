import order67_lean.hall27.NineParts

namespace Erdos151.Order67.LocalHall.NineData
open Reduction Exterior41

variable {F : Host} {W T R : Set67} {a b c r s t u v x y : V}

private theorem off (m : missed F W T a) (tt : T t) (p : L F W t x) : a ≠ x :=
  fun e => m.2 t tt (e.symm ▸ p.2)

private theorem free (h : NineData F W T) (ay : F.adj a y) (ax : F.adj a x) :
    ¬ F.adj y x := fun e => h.tf a y x ⟨ay,e,F.symm ax⟩

variable (h : NineData F W T)
include h

private theorem three_parts (tr : T r) (ts : T s) (tt : T t) (rs : r ≠ s) (rt : r ≠ t)
    (st : s ≠ t) (ma : missed F W T a) :
    into F (missed F W T) a + into F (L F W r) a +
      into F (L F W s) a + into F (L F W t) a = 4 :=
  (h.parts tr ts tt rs rt st (F.adj a)).trans (h.regular ma).2

private theorem adj_singles (q : count (missed F W T) = 3) (ma : missed F W T a)
    (mb : missed F W T b) (ab : F.adj a b) (tr : T r) :
    into F (L F W r) a = 1 ∧ into F (missed F W T) a = 1 := by
  obtain ⟨s,ts,rs,_⟩ := third h.n r r
  obtain ⟨t,tt,rt,st⟩ := third h.n r s
  have lo : count (fun i => i = b) ≤ into F (missed F W T) a :=
    count_mono fun _ e => e.symm ▸ And.intro mb ab
  rw [count_singleton] at lo
  have := h.three_parts tr ts tt rs rt st ma
  have := h.mask_pos tr (h.full q tr) ma
  have := h.mask_pos ts (h.full q ts) ma
  have := h.mask_pos tt (h.full q tt) ma
  omega

private theorem shared (ma : missed F W T a) (wx : W x)
    (na : ¬ F.adj a x) : ∃ y, W y ∧ F.adj a y ∧ F.adj x y := by
  apply Classical.byContradiction
  intro none
  let P := fun i => i = x ∨ L F W a i
  have e := h.alpha P (fun _ m => m.elim (fun e => e.symm ▸ wx) (·.1)) (by
    intro i j a' b' edge
    rcases a' with ie|ip <;> rcases b' with je|jp
    · rw [ie,je] at edge; exact F.loopless _ edge
    · exact none ⟨j,jp.1,jp.2,ie ▸ edge⟩
    · exact none ⟨i,ip.1,ip.2,F.symm (je ▸ edge)⟩
    · exact h.tf a i j ⟨ip.2,edge,F.symm jp.2⟩)
  have lt : into F W a < count P :=
    count_lt (v := x) (fun _ p => .inr p) (.inl rfl) (fun e => na e.2)
  have := (h.regular ma).2
  omega

private theorem double (q : count (missed F W T) = 3)
    (ma : missed F W T a) (mb : missed F W T b) (mc : missed F W T c)
    (ac : a ≠ c) (bc : b ≠ c) (ab : F.adj a b) :
    ∃ r s t, T r ∧ T s ∧ T t ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      into F (L F W r) c = 2 ∧ into F (L F W s) c = 1 ∧ into F (L F W t) c = 1 ∧
      into F (missed F W T) c = 0 := by
  obtain ⟨u,tu⟩ := elem (R := T) (by have := h.n; omega)
  obtain ⟨v,tv,uv,_⟩ := third h.n u u
  obtain ⟨t,tt,ut,vt⟩ := third h.n u v
  have bad : a ≠ b := fun e => F.loopless b (e ▸ ab)
  have zero : into F (missed F W T) c = 0 := by
    apply count_empty
    intro i p
    have e := triple_cover q ma mb mc bad ac bc p.1
    rcases e with ia|ib|ic
    · exact bc (one (A := L F (missed F W T) a)
        (Nat.le_of_eq (h.adj_singles q ma mb ab tu).2) ⟨mb,ab⟩ ⟨mc,F.symm (ia ▸ p.2)⟩)
    · exact ac (one (A := L F (missed F W T) b)
        (Nat.le_of_eq (h.adj_singles q mb ma (F.symm ab) tu).2) ⟨ma,F.symm ab⟩ ⟨mc,F.symm (ib ▸ p.2)⟩)
    · exact F.loopless c (ic ▸ p.2)
  have := h.three_parts tu tv tt uv ut vt mc
  have := h.mask_pos tu (h.full q tu) mc
  have := h.mask_pos tv (h.full q tv) mc
  have := h.mask_pos tt (h.full q tt) mc
  by_cases i : into F (L F W u) c = 2
  · exact ⟨u,v,t,tu,tv,tt,uv,ut,vt,i,by omega,by omega,zero⟩
  by_cases j : into F (L F W v) c = 2
  · exact ⟨v,u,t,tv,tu,tt,uv.symm,vt,ut,j,by omega,by omega,zero⟩
  exact ⟨t,u,v,tt,tu,tv,ut.symm,vt.symm,uv,by omega,by omega,by omega,zero⟩

private theorem hitr (q : count (missed F W T) = 3) (ma : missed F W T a)
    (mb : missed F W T b) (mc : missed F W T c) (ab : F.adj a b)
    (ac : a ≠ c) (zero : into F (missed F W T) c = 0)
    (tr : T r) (ts : T s) (tt : T t) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (cs : into F (L F W s) c = 1) (ct : into F (L F W t) c = 1) :
    ∃ u, L F W r u ∧ F.adj a u ∧ F.adj c u := by
  have offc (i) (m : missed F W T i) (ci : F.adj c i) : False := by
    have low : count (fun j => j = i) ≤ into F (missed F W T) c :=
      count_mono fun _ e => e.symm ▸ And.intro m ci
    rw [count_singleton,zero] at low
    omega
  obtain ⟨u,wu,au,cu⟩ := h.shared ma mc.1 (fun e => offc a ma (F.symm e))
  have hit : ∃ i, T i ∧ F.adj i u := Classical.byContradiction
    (fun n => offc u ⟨wu,fun i p e => n ⟨i,p,e⟩⟩ cu)
  obtain ⟨i,ti,iu⟩ := hit
  have e := triple_cover h.n tr ts tt rs rt st ti
  have clash (ci : into F (L F W i) c = 1) :=
    h.single_diff ti (h.full q ti) ma mc ac (h.adj_singles q ma mb ab ti).1 ci
      ⟨wu,iu⟩ ⟨wu,iu⟩ au cu rfl
  rcases e with ir|is|it
  · exact ⟨u,⟨wu,ir ▸ iu⟩,au,cu⟩
  · exact (clash (is.symm ▸ cs)).elim
  · exact (clash (it.symm ▸ ct)).elim

private theorem one_side {d m n p : V}
    (mb : missed F W T b)
    (tr : T r) (ts : T s) (tt : T t) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (rd : L F W r d) (rx : L F W r x) (sm : L F W s m) (sn : L F W s n) (tp : L F W t p)
    (dx : d ≠ x) (mn : m ≠ n) (ad : F.adj a d) (cd : F.adj c d)
    (am : F.adj a m) (cn : F.adj c n) (cp : F.adj c p)
    (bd : ¬ F.adj b d) (bx : ¬ F.adj b x) (bm : ¬ F.adj b m)
    (bn : ¬ F.adj b n) (bp : ¬ F.adj b p)
    (xp : F.adj x p) : F.adj x n ∧ ¬ F.adj x m := by
  have mp := h.force_edge mb.1 rd.1 sn.1 sm.1 tp.1
    (off mb tr rd) (off mb ts sn) (off mb ts sm) (off mb tt tp)
    (h.mask_diff tr ts rs rd sn) (h.mask_diff tr ts rs rd sm) (h.mask_diff tr tt rt rd tp)
    mn.symm (h.mask_diff ts tt st sn tp) (h.mask_diff ts tt st sm tp)
    bd bn bm bp (free h cd cn) (free h ad am) (free h cd cp)
    (free h sn.2 sm.2) (free h cn cp)
  have xm := free h (F.symm xp) (F.symm mp)
  exact ⟨h.force_edge mb.1 rd.1 sm.1 rx.1 sn.1
    (off mb tr rd) (off mb ts sm) (off mb tr rx) (off mb ts sn)
    (h.mask_diff tr ts rs rd sm) dx (h.mask_diff tr ts rs rd sn)
    (h.mask_diff tr ts rs rx sm).symm mn (h.mask_diff tr ts rs rx sn)
    bd bm bx bn (free h ad am) (free h rd.2 rx.2) (free h cd cn)
    (fun e => xm (F.symm e)) (free h sm.2 sn.2),xm⟩

private theorem shared_split
    (ma : missed F W T a) (tr : T r) (ts : T s) (tt : T t)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (rx : L F W r x) (na : ¬ F.adj a x)
    (offR : ∀ i, missed F W T i → F.adj a i → ¬ F.adj x i)
    (su : L F W s u) (tv : L F W t v) (au : F.adj a u) (av : F.adj a v)
    (sa : into F (L F W s) a = 1) (ta : into F (L F W t) a = 1) :
    F.adj x u ∨ F.adj x v := by
  obtain ⟨i,wi,ai,xi⟩ := h.shared ma rx.1 na
  have hit : ∃ j, T j ∧ F.adj j i := Classical.byContradiction
    (fun n => offR i ⟨wi,fun j p e => n ⟨j,p,e⟩⟩ ai xi)
  obtain ⟨j,tj,ji⟩ := hit
  rcases triple_cover h.n tr ts tt rs rt st tj with jr|js|jt
  · exact (free h rx.2 (jr ▸ ji) xi).elim
  · have e := one (A := L F (L F W s) a) (Nat.le_of_eq sa) ⟨⟨wi,js ▸ ji⟩,ai⟩ ⟨su,au⟩
    exact .inl (e ▸ xi)
  · have e := one (A := L F (L F W t) a) (Nat.le_of_eq ta) ⟨⟨wi,jt ▸ ji⟩,ai⟩ ⟨tv,av⟩
    exact .inr (e ▸ xi)

/-- The third vertex x of the doubled mask has no missed neighbour.
It must have a length-two path to each of a and c. In either other
mask, an edge from x to c's single forces the same edge on the
remaining mask and forbids the edge from x to a's single there. -/
theorem not_three (q : count (missed F W T) = 3) : False := by
  have edge : ∃ a b, missed F W T a ∧ missed F W T b ∧ F.adj a b := by
    apply Classical.byContradiction
    intro no
    have e := h.missed_small _ (fun _ p => p)
      (fun a b ma mb ab => no ⟨a,b,ma,mb,ab⟩)
    omega
  obtain ⟨a,b,ma,mb,ab⟩ := edge
  obtain ⟨c,mc,ac,bc⟩ := third q a b
  obtain ⟨r,s,t,tr,ts,tt,rs,rt,st,cr,cs,ct,zero⟩ := h.double q ma mb mc ac bc ab
  obtain ⟨d,rd,ad,cd⟩ := h.hitr q ma mb mc ab ac zero tr ts tt rs rt st cs ct
  obtain ⟨e,re,be,ce⟩ := h.hitr q mb ma mc (F.symm ab) bc zero tr ts tt rs rt st cs ct
  obtain ⟨x,rx,dx,ex⟩ := third (h.full q tr) d e
  have bd : ¬ F.adj b d := free h ab ad
  have de : d ≠ e := fun eq => bd (eq.symm ▸ be)
  have ax : ¬ F.adj a x := fun f => dx (one (A := L F (L F W r) a)
    (Nat.le_of_eq (h.adj_singles q ma mb ab tr).1) ⟨rd,ad⟩ ⟨rx,f⟩)
  have bx : ¬ F.adj b x := fun f => ex (one (A := L F (L F W r) b)
    (Nat.le_of_eq (h.adj_singles q mb ma (F.symm ab) tr).1) ⟨re,be⟩ ⟨rx,f⟩)
  have cx : ¬ F.adj c x := fun f =>
    (two_count (A := L F (L F W r) c) ⟨rd,cd⟩ ⟨re,ce⟩ de cr ⟨rx,f⟩).elim dx.symm ex.symm
  have sa := (h.adj_singles q ma mb ab ts).1
  have ta := (h.adj_singles q ma mb ab tt).1
  obtain ⟨m,sm,am⟩ := elem (R := L F (L F W s) a) (Nat.le_of_eq sa.symm)
  obtain ⟨n,sn,cn⟩ := elem (R := L F (L F W s) c) (Nat.le_of_eq cs.symm)
  obtain ⟨p,tp,cp⟩ := elem (R := L F (L F W t) c) (Nat.le_of_eq ct.symm)
  obtain ⟨k,tk,ak⟩ := elem (R := L F (L F W t) a) (Nat.le_of_eq ta.symm)
  have mn := h.single_diff ts (h.full q ts) ma mc ac sa cs sm sn am cn
  have kp := h.single_diff tt (h.full q tt) ma mc ac ta ct tk tp ak cp
  have bn : ¬ F.adj b n := fun f => h.single_diff ts (h.full q ts) mb mc bc
    (h.adj_singles q mb ma (F.symm ab) ts).1 cs sn sn f cn rfl
  have bp : ¬ F.adj b p := fun f => h.single_diff tt (h.full q tt) mb mc bc
    (h.adj_singles q mb ma (F.symm ab) tt).1 ct tp tp f cp rfl
  have left := h.one_side mb tr ts tt rs rt st rd rx sm sn tp dx mn ad cd am cn cp
    bd bx (free h ab am) bn bp
  have right := h.one_side mb tr tt ts rt rs st.symm rd rx tk tp sn dx kp ad cd ak cp cn
    bd bx (free h ab ak) bp bn
  have xcp := h.shared_split mc tr ts tt rs rt st rx cx (by
    intro i mi ci
    have lo : count (fun j => j = i) ≤ into F (missed F W T) c :=
      count_mono fun _ eq => eq.symm ▸ And.intro mi ci
    rw [count_singleton,zero] at lo
    omega) sn tp cn cp cs ct
  have xn : F.adj x n := xcp.elim id (fun f => (left f).1)
  have xp := (right xn).1
  have xak := h.shared_split ma tr ts tt rs rt st rx ax (by
    intro i mi ai xi
    have eq := one (A := L F (missed F W T) a)
      (Nat.le_of_eq (h.adj_singles q ma mb ab tr).2) ⟨mi,ai⟩ ⟨mb,ab⟩
    exact bx (F.symm (eq ▸ xi))) sm tk am ak sa ta
  exact xak.elim (left xp).2 (right xn).2

end Erdos151.Order67.LocalHall.NineData
