import order67_lean.hall27.NineParts

/-! Four missed positions, at nine anchors. Pair the missed positions as
ab and cd. A short mask hits a and b. The other two masks have size
three and c and d take their singleton hits in different masks. -/
namespace Erdos151.Order67.LocalHall.NineData
open Reduction Exterior41

variable {F : Host} {W T : Set67} {a b c d t u v i j p : V}

private theorem get_hit {M : Set67} (pos : 0 < into F M a) : ∃ u, M u ∧ F.adj a u := by
  apply Classical.byContradiction
  intro no
  have zero : into F M a = 0 := count_empty fun u h => no ⟨u,h⟩
  omega

private theorem off_mask (r : missed F W T a) (tt : T t) (mu : L F W t u) : a ≠ u :=
  fun e => r.2 t tt (e.symm ▸ mu.2)

private theorem via (h : NineData F W T) (ua : F.adj a u) (va : F.adj a v) : ¬ F.adj u v :=
  fun e => h.tf a u v ⟨ua,e,F.symm va⟩

private theorem unique_miss {M : Set67} (size : into F M a = 1)
    (mu : M u) (mv : M v) (au : F.adj a u) (ne : u ≠ v) : ¬ F.adj a v :=
  fun av => ne (one (A := L F M a) (Nat.le_of_eq size) ⟨mu,au⟩ ⟨mv,av⟩)

private theorem other_hit {M : Set67} (h : NineData F W T) (size : count M = 3)
    (double : into F M c = 2) (cd : F.adj c d)
    (mu : M u) (du : F.adj d u) (mv : M v) (ne : u ≠ v) : F.adj c v := by
  apply Classical.byContradiction
  intro miss
  let R := fun z => L F M c z ∨ z = u
  have first : into F M c < count R :=
    count_lt (v := u) (fun _ l => .inl l) (.inr rfl) (fun l => via h (F.symm cd) du l.2)
  have second : count R < count M :=
    count_lt (v := v) (fun _ l => l.elim (fun a => a.1) (fun e => e.symm ▸ mu)) mv
      (fun l => l.elim (fun a => miss a.2) (Ne.symm ne))
  omega

private structure Arm (F : Host) (W : Set67) (t a b c d r s w : V) : Prop where
  mr : L F W t r
  ms : L F W t s
  mw : L F W t w
  sw : s ≠ w
  ar : F.adj a r
  bs : F.adj b s
  cr : F.adj c r
  cs : F.adj c s
  dw : F.adj d w
  nas : ¬ F.adj a s
  naw : ¬ F.adj a w
  nbr : ¬ F.adj b r
  nbw : ¬ F.adj b w
  ncw : ¬ F.adj c w
  ndr : ¬ F.adj d r

private theorem arm (h : NineData F W T) (tt : T t) (size : count (L F W t) = 3)
    (ra : missed F W T a) (rb : missed F W T b) (rd : missed F W T d)
    (ab : F.adj a b) (cd : F.adj c d) (ad : a ≠ d) (bd : b ≠ d)
    (sa : into F (L F W t) a = 1) (sb : into F (L F W t) b = 1)
    (sc : into F (L F W t) c = 2) (sd : into F (L F W t) d = 1) :
    ∃ r s w, Arm F W t a b c d r s w := by
  obtain ⟨r,mr,ar⟩ := get_hit (h.mask_pos tt size ra)
  obtain ⟨s,ms,bs⟩ := get_hit (h.mask_pos tt size rb)
  obtain ⟨w,mw,dw⟩ := get_hit (h.mask_pos tt size rd)
  have rw' := h.single_diff tt size ra rd ad sa sd mr mw ar dw
  have sw := h.single_diff tt size rb rd bd sb sd ms mw bs dw
  exact ⟨r,s,w,mr,ms,mw,sw,ar,bs,other_hit h size sc cd mw dw mr rw'.symm,
    other_hit h size sc cd mw dw ms sw.symm,dw,via h (F.symm ab) bs,
    unique_miss sa mr mw ar rw',via h ab ar,unique_miss sb ms mw bs sw,
    via h (F.symm cd) dw,unique_miss sd mw mr dw rw'.symm⟩

variable {r s w r' s' w' : V}

/-- The two late singletons see one another, or a and the four mask
positions in the proof form an independent five. -/
private theorem closing (h : NineData F W T) (ti : T i) (tj : T j) (ij : i ≠ j)
    (ra : missed F W T a)
    (l : Arm F W i a b c d r s w) (m : Arm F W j a b d c r' s' w') : F.adj w w' := by
  exact h.force_edge ra.1 l.ms.1 m.ms.1 l.mw.1 m.mw.1
    (off_mask ra ti l.ms) (off_mask ra tj m.ms) (off_mask ra ti l.mw) (off_mask ra tj m.mw)
    (h.mask_diff ti tj ij l.ms m.ms) l.sw (h.mask_diff ti tj ij l.ms m.mw)
    (h.mask_diff tj ti ij.symm m.ms l.mw) m.sw (h.mask_diff ti tj ij l.mw m.mw)
    l.nas m.nas l.naw m.naw (via h l.bs m.bs) (via h l.ms.2 l.mw.2)
    (via h l.cs m.dw) (via h m.cs l.dw) (via h m.ms.2 m.mw.2)

/-- The same independent-five argument forces each late singleton
to meet the short-mask position hit by a. -/
private theorem short_edge (h : NineData F W T) (ti : T i) (tj : T j) (tt : T t)
    (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
    (rb : missed F W T b) (rc : missed F W T c) (bc : b ≠ c) (nbc : ¬ F.adj b c)
    (mp : L F W t p) (ap : F.adj a p) (nbp : ¬ F.adj b p) (ncp : ¬ F.adj c p)
    (l : Arm F W i a b c d r s w) (m : Arm F W j a b d c r' s' w') : F.adj w p := by
  exact h.force_edge rb.1 rc.1 m.mr.1 l.mw.1 mp.1
    bc (off_mask rb tj m.mr) (off_mask rb ti l.mw) (off_mask rb tt mp)
    (off_mask rc tj m.mr) (off_mask rc ti l.mw) (off_mask rc tt mp)
    (h.mask_diff tj ti ij.symm m.mr l.mw) (h.mask_diff tj tt jt m.mr mp)
    (h.mask_diff ti tt it l.mw mp) nbc m.nbr l.nbw nbp m.ndr l.ncw ncp
    (via h m.cr l.dw) (via h m.ar ap)

private theorem mask_pair (h : NineData F W T) (cd : F.adj c d)
    (size : count (L F W t) = 3) :
    into F (L F W t) c + into F (L F W t) d ≤ 3 := by
  rw [← size]
  exact count_disjoint_le (fun _ a => a.1) (fun _ a => a.1) (fun _ a b => via h cd a.2 b.2)

private theorem no_hit {M : Set67} (zero : into F M c = 0) (mp : M p) : ¬ F.adj c p := by
  intro cp
  have le : count (fun i => i = p) ≤ into F M c :=
    count_mono (fun _ e => e.symm ▸ And.intro mp cp)
  rw [count_singleton] at le
  omega

private theorem finish (h : NineData F W T) (ti : T i) (tj : T j) (tt : T t)
    (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
    (ui : count (L F W i) = 3) (uj : count (L F W j) = 3)
    (ra : missed F W T a) (rb : missed F W T b)
    (rc : missed F W T c) (rd : missed F W T d)
    (ab : F.adj a b) (cd : F.adj c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (nbc : ¬ F.adj b c) (nbd : ¬ F.adj b d)
    (mp : L F W t p) (ap : F.adj a p) (ncp : ¬ F.adj c p) (ndp : ¬ F.adj d p)
    (ai : into F (L F W i) a = 1) (bi : into F (L F W i) b = 1)
    (ci : into F (L F W i) c = 2) (di : into F (L F W i) d = 1)
    (aj : into F (L F W j) a = 1) (bj : into F (L F W j) b = 1)
    (cj : into F (L F W j) c = 1) (dj : into F (L F W j) d = 2) : False := by
  obtain ⟨r,s,w,l⟩ := arm h ti ui ra rb rd ab cd ad bd ai bi ci di
  obtain ⟨r',s',w',m⟩ := arm h tj uj ra rb rc ab (F.symm cd) ac bc aj bj dj cj
  have left := short_edge h ti tj tt ij it jt rb rc bc nbc mp ap (via h ab ap) ncp l m
  have right := short_edge h tj ti tt ij.symm jt it rb rd bd nbd mp ap (via h ab ap) ndp m l
  exact h.tf w w' p ⟨closing h ti tj ij ra l m,right,F.symm left⟩

private theorem impossible (h : NineData F W T) (q : count (missed F W T) = 4)
    (ti : T i) (tj : T j) (tt : T t)
    (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
    (ui : count (L F W i) = 3) (uj : count (L F W j) = 3) (ut : count (L F W t) = 2)
    (row : ∀ x, missed F W T x → into F (L F W i) x + into F (L F W j) x +
      into F (L F W t) x = 3) : False := by
  obtain ⟨a,b,c,d,ra,rb,rc,rd,ab,cd,ac,ad,bc,bd,sa,sb,sc,sd⟩ := h.pairing q tt ut
  have nbc := unique_miss (h.matching q rb) ra rc (F.symm ab) ac
  have nbd := unique_miss (h.matching q rb) ra rd (F.symm ab) ad
  obtain ⟨p,mp,ap⟩ := get_hit (show 0 < into F (L F W t) a by omega)
  have ncp := no_hit sc mp
  have ndp := no_hit sd mp
  have singles (x) (rx : missed F W T x) (sx : into F (L F W t) x = 1) :
      into F (L F W i) x = 1 ∧ into F (L F W j) x = 1 := by
    have := row x rx
    have := h.mask_pos ti ui rx
    have := h.mask_pos tj uj rx
    omega
  obtain ⟨ai,aj⟩ := singles a ra sa
  obtain ⟨bi,bj⟩ := singles b rb sb
  have orientation :
      (into F (L F W i) c = 2 ∧ into F (L F W i) d = 1 ∧
       into F (L F W j) c = 1 ∧ into F (L F W j) d = 2) ∨
      (into F (L F W i) c = 1 ∧ into F (L F W i) d = 2 ∧
       into F (L F W j) c = 2 ∧ into F (L F W j) d = 1) := by
    have := row c rc
    have := row d rd
    have := h.mask_pos ti ui rc
    have := h.mask_pos tj uj rc
    have := h.mask_pos ti ui rd
    have := h.mask_pos tj uj rd
    have := mask_pair h cd ui
    have := mask_pair h cd uj
    omega
  rcases orientation with ⟨ci,di,cj,dj⟩|⟨ci,di,cj,dj⟩
  · exact finish h ti tj tt ij it jt ui uj ra rb rc rd ab cd ac ad bc bd nbc nbd
      mp ap ncp ndp ai bi ci di aj bj cj dj
  · exact finish h tj ti tt ij.symm jt it uj ui ra rb rc rd ab cd ac ad bc bd nbc nbd
      mp ap ncp ndp aj bj cj dj ai bi ci di

theorem not_four (h : NineData F W T) (q : count (missed F W T) = 4) : False := by
  have done (i j t : V) (ti : T i) (tj : T j) (tt : T t)
      (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
      (ui : count (L F W i) = 3) (uj : count (L F W j) = 3) (ut : count (L F W t) = 2) :
      False := by
    apply impossible h q ti tj tt ij it jt ui uj ut
    intro x rx
    have p := h.parts ti tj tt ij it jt (F.adj x)
    change into F (missed F W T) x + into F (L F W i) x + into F (L F W j) x +
      into F (L F W t) x = into F W x at p
    rw [h.matching q rx,(h.regular rx).2] at p
    omega
  obtain ⟨i,ti⟩ := elem (R := T) (by rw [h.n]; decide)
  obtain ⟨j,tj,ij,_⟩ := third h.n i i
  obtain ⟨t,tt,it,jt⟩ := third h.n i j
  have p := h.parts ti tj tt ij it jt (fun _ => True)
  simp only [and_true] at p
  rw [q,h.twelve] at p
  change 4 + count (L F W i) + count (L F W j) + count (L F W t) = 12 at p
  have := h.mask_size ti
  have := h.mask_size tj
  have := h.mask_size tt
  by_cases ui : count (L F W i) = 2
  · exact done j t i tj tt ti jt ij.symm it.symm (by omega) (by omega) ui
  by_cases uj : count (L F W j) = 2
  · exact done i t j ti tt tj it ij jt.symm (by omega) (by omega) uj
  exact done i j t ti tj tt ij it jt (by omega) (by omega) (by omega)

end Erdos151.Order67.LocalHall.NineData
