import order67_lean.private41.FiveQuads
import order67_lean.private41.Cost

/-! A pair of full groups at a matching on six positions. All
constraints use one comparison and its actual cross edges. -/

namespace Erdos151.Order67.Private41.FiveQuads
open Reduction Exterior41 Eighteen Rows

variable {F : Host} {A W S : Set67} {D : V → Set67} {x u y z a b c d p q : V}

private theorem twoIn (big : 2 ≤ count S) :
    ∃ i j, S i ∧ S j ∧ i ≠ j := by
  obtain ⟨i,si⟩ := pick (show 0 < count S by omega)
  have cut := more si
  obtain ⟨j,sj,ne⟩ := pick (show 0 < count (fun v => S v ∧ v ≠ i) by omega)
  exact ⟨i,j,si,sj,Ne.symm ne⟩

/-- An independent pair of base positions cannot coexist with
two independent pairs in different groups if all cross pairs miss. -/
private theorem noSix (f : Family F A W D) (h : count A = 10)
    (ax : A x) (au : A u) (xu : x ≠ u) (wb : W b) (wd : W d) (bd : b ≠ d)
    (nbd : ¬ F.adj b d) (xp : D x p) (xq : D x q) (pq : p ≠ q)
    {r s : V} (ur : D u r) (us : D u s) (rs : r ≠ s)
    (bp : ¬ F.adj b p) (bq : ¬ F.adj b q) (br : ¬ F.adj b r) (bs : ¬ F.adj b s)
    (dp : ¬ F.adj d p) (dq : ¬ F.adj d q) (dr : ¬ F.adj d r) (ds : ¬ F.adj d s)
    (pr : ¬ F.adj p r) (ps : ¬ F.adj p s) (qr : ¬ F.adj q r) (qs : ¬ F.adj q s) :
    False := by
  let I := fun i => i = x ∨ i = u
  let T := zone W I D
  have bound (P : Set67) (sub : ∀ i, P i → T i) (ind : Independent F P) : count P ≤ 5 := by
    have hi := f.bound I (fun _ a => a.elim (fun e => e.symm ▸ ax) (fun e => e.symm ▸ au))
      P sub ind
    have n := count_cover_le (S := fun i => i = x) (T := fun i => i = u) (U := I)
      (fun _ h => h)
    rw [count_singleton,count_singleton] at n
    omega
  have b1 := remote_bound (h := 4) bound (x := b) (.inl wb)
  have b2 := remote_bound (h := 3) b1 (x := d) ⟨.inl wd,Ne.symm bd,nbd⟩
  have left (i) (hi : D x i) (bi : ¬ F.adj b i) (di : ¬ F.adj d i) :
      remote F (remote F T b) d i :=
    ⟨⟨.inr ⟨x,.inl rfl,hi⟩,fun e => f.dis x _ ax hi (e.symm ▸ wb),bi⟩,
      fun e => f.dis x _ ax hi (e.symm ▸ wd),di⟩
  have b3 := remote_bound (h := 2) b2 (left p xp bp dp)
  have b4 := remote_bound (h := 1) b3 (x := q) ⟨left q xq bq dq,Ne.symm pq,f.ind x ax p q xp xq⟩
  let H := remote F (remote F (remote F (remote F T b) d) p) q
  have right (i) (hi : D u i) (bi : ¬ F.adj b i) (di : ¬ F.adj d i)
      (pi : ¬ F.adj p i) (qi : ¬ F.adj q i) : H i :=
    ⟨⟨⟨⟨.inr ⟨u,.inr rfl,hi⟩,fun e => f.dis u _ au hi (e.symm ▸ wb),bi⟩,
      fun e => f.dis u _ au hi (e.symm ▸ wd),di⟩,
      fun e => xu (f.unique x u p ax au xp (e ▸ hi)),pi⟩,
      fun e => xu (f.unique x u q ax au xq (e ▸ hi)),qi⟩
  have rr := right r ur br dr pr qr
  have ss := right s us bs ds ps qs
  let P := fun i => H i ∧ D u i
  have oneP := b4 P (fun _ k => k.1) (fun i j a b => f.ind u au i j a.2 b.2)
  exact rs (one (A := P) oneP ⟨rr,ur⟩ ⟨ss,us⟩)

/-- If a base position misses all X-neighbours of y, it must meet
a Y-neighbour of y whenever it can be added to y's mate. -/
private theorem touches (f : Family F A W D) (h : count A = 10)
    (ax : A x) (au : A u) (xu : x ≠ u)
    (xy : 2 ≤ into F (D x) y) (uy : 2 ≤ into F (D u) y)
    (wz : W z) (wc : W c) (yz : F.adj y z) (zc : z ≠ c) (nzc : ¬ F.adj z c)
    (offx : ∀ i, D x i → F.adj y i → ¬ F.adj c i) :
    ∃ i, D u i ∧ F.adj y i ∧ F.adj c i := by
  obtain ⟨p,q,⟨xp,yp⟩,⟨xq,yq⟩,pq⟩ := twoIn xy
  obtain ⟨r,s,⟨ur,yr⟩,⟨us,ys⟩,rs⟩ := twoIn uy
  apply Classical.byContradiction
  intro no
  have tf := f.tf
  exact noSix f h ax au xu wz wc zc nzc xp xq pq ur us rs
    (noCommon tf yz yp) (noCommon tf yz yq) (noCommon tf yz yr) (noCommon tf yz ys)
    (offx p xp yp) (offx q xq yq) (fun e => no ⟨r,ur,yr,e⟩) (fun e => no ⟨s,us,ys,e⟩)
    (noCommon tf yp yr) (noCommon tf yp ys) (noCommon tf yq yr) (noCommon tf yq ys)

/-- The independent triple y,a,d must hit at least three labels of u.
The singleton d already meets one of the two labels of y, so a must
hit some other label. -/
private theorem fresh (f : Family F A W D) (h : count A = 10)
    (au : A u) (hu : count (D u) = 4)
    (wy : W y) (wa : W a) (wd : W d)
    (ya : y ≠ a) (yd : y ≠ d) (ad : a ≠ d)
    (nya : ¬ F.adj y a) (nyd : ¬ F.adj y d) (nad : ¬ F.adj a d)
    (uy : into F (D u) y = 2) (ud : into F (D u) d ≤ 1)
    {s : V} (us : D u s) (ys : F.adj y s) (ds : F.adj d s) :
    ∃ i, D u i ∧ F.adj a i ∧ ¬ F.adj y i := by
  apply Classical.byContradiction
  intro none
  let P := fun i => i = a ∨ i = d
  let R := fun i => i = y ∨ P i
  have ind : Independent F R := by
    rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl)
    · exact F.loopless _
    · exact nya
    · exact nyd
    · exact fun e => nya (F.symm e)
    · exact F.loopless _
    · exact nad
    · exact fun e => nyd (F.symm e)
    · exact fun e => nad (F.symm e)
    · exact F.loopless _
  have high : count R ≤ into F (D u) y := by
    apply saturatedExchange f au (by omega) _ ind
    · rintro i v (rfl|rfl|rfl) hv e
      · exact ⟨hv,e⟩
      · exact ⟨hv,Classical.byContradiction fun no => none ⟨v,hv,e,no⟩⟩
      · have eq := one (A := fun j => D u j ∧ F.adj _ j) ud ⟨hv,e⟩ ⟨us,ds⟩
        exact ⟨hv,eq.symm ▸ ys⟩
    · rintro _ (rfl|rfl|rfl) <;> assumption
  have low := count_lt (S := P) (T := R) (fun _ t => .inr t) (v := y)
    (.inl rfl) (fun t => t.elim ya yd)
  exact ad (one (A := P) (by omega) (.inl rfl) (.inr rfl))

/-- Both b and z avoid all labels of y. They must together meet
the two remaining labels. Thus a label seen by a but not y must
be seen by z, since b is adjacent to a. -/
private theorem finishLabel (f : Family F A W D) (h : count A = 10)
    (au : A u) (hu : count (D u) = 4)
    (wb : W b) (wz : W z) (bz : b ≠ z) (nbz : ¬ F.adj b z)
    (yz : F.adj y z) (ab : F.adj a b)
    (uy : into F (D u) y = 2)
    (miss : ∀ i, D u i → F.adj b i → ¬ F.adj y i)
    {r : V} (ur : D u r) (ar : F.adj a r) (nyr : ¬ F.adj y r) : F.adj z r := by
  apply Classical.byContradiction
  intro nzr
  let P := fun i => i = b ∨ i = z
  let R := fun i => restGroup F A D y u i ∧ i ≠ r
  have size := restCount F A D au y
  have less := count_lt (S := R) (T := restGroup F A D y u)
    (fun _ t => t.1) (v := r) ⟨au,ur,nyr⟩ (fun t => t.2 rfl)
  have sub : ∀ i, P i → W i := by rintro _ (rfl|rfl) <;> assumption
  have ind : Independent F P := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact F.loopless _
    · exact nbz
    · exact fun e => nbz (F.symm e)
    · exact F.loopless _
  have hi := saturatedExchange f au (by omega) (R := R) sub ind (by
    rintro i v (rfl|rfl) hv e
    · exact ⟨⟨au,hv,miss v hv e⟩,fun eq => noCommon f.tf ab ar (eq ▸ e)⟩
    · exact ⟨⟨au,hv,noCommon f.tf (F.symm yz) e⟩,fun eq => nzr (eq ▸ e)⟩)
  exact bz (one (A := P) (by omega) (.inl rfl) (.inr rfl))

/-- The two-group obstruction at a shared double contact. Take p from
the first group at y,a and q at z,c. In the second group choose s at
y,c and r at a,z. Then b,d,p,q,r,s are independent. -/
theorem clash : Clash := by
  intro F A W D f h reg x u ax au xu _ hu y z a b c d wy wz wa wb wc wd
    yz ab cd nzc nzd nbd nyb nyd nya nad yb ya yd ad bd zc zd _ _ _ _
    xy uy _ _ _ ub ud missed p q xp xq yp ap zq cq ndp nbq
  have tc := touches f h ax au xu (Nat.le_of_eq xy.symm) (Nat.le_of_eq uy.symm)
    wz wc yz zc nzc (fun i xi yi => (missed i xi yi).1)
  have td := touches f h ax au xu (Nat.le_of_eq xy.symm) (Nat.le_of_eq uy.symm)
    wz wd yz zd nzd (fun i xi yi => (missed i xi yi).2)
  obtain ⟨s,us,ys,cs⟩ := tc
  obtain ⟨t,ut,yt,dt⟩ := td
  obtain ⟨r,ur,ar,nyr⟩ := fresh f h au hu wy wa wd ya yd ad nya nyd nad uy ud ut yt dt
  obtain ⟨v,uv,bv,nyv⟩ := fresh f h au hu wy wb wd yb yd bd nyb nyd nbd uy ud ut yt dt
  have miss (i) (ui : D u i) (bi : F.adj b i) : ¬ F.adj y i := by
    have iv := one (A := fun j => D u j ∧ F.adj b j) ub ⟨ui,bi⟩ ⟨uv,bv⟩
    exact iv.symm ▸ nyv
  have bz : b ≠ z := fun eq => nyb (eq.symm ▸ yz)
  have nbz : ¬ F.adj b z := fun e => yb (one (A := fun j => W j ∧ F.adj z j)
    (Nat.le_of_eq (reg z wz)) ⟨wy,F.symm yz⟩ ⟨wb,F.symm e⟩)
  have zr := finishLabel f h au hu wb wz bz nbz yz ab uy miss ur ar nyr
  have pq : p ≠ q := fun e => noCommon f.tf yz yp (e.symm ▸ zq)
  have rs : r ≠ s := fun e => nyr (e.symm ▸ ys)
  have dr : ¬ F.adj d r := fun e => nyr
    ((one (A := fun j => D u j ∧ F.adj d j) ud ⟨ur,e⟩ ⟨ut,dt⟩).symm ▸ yt)
  exact noSix f h ax au xu wb wd bd nbd xp xq pq ur us rs
    (noCommon f.tf ab ap) nbq (noCommon f.tf ab ar) (fun e => miss s us e ys)
    ndp (noCommon f.tf cd cq) dr (noCommon f.tf cd cs)
    (noCommon f.tf ap ar) (noCommon f.tf yp ys) (noCommon f.tf zq zr) (noCommon f.tf cq cs)

end Erdos151.Order67.Private41.FiveQuads
