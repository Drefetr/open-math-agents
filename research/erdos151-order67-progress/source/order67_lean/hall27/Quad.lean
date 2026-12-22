import order67_lean.hall27.Seven
import order67_lean.hall27.QuadEnd
import order67_lean.hall27.Eight

/-! One quad Q and one uncharged triple T at seven positions W.
When each member of T has a two-position mask in W, the disjoint masks
cover six positions. The seventh position w has three neighbours in W. -/
namespace Erdos151.Order67.LocalHall.Quad
open Reduction Exterior41

structure Data (F : Host) (W Q T : Set67) (w : V) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 3
  nw : count W = 7
  nq : count Q = 4
  nt : count T = 3
  base : W w
  gap : ∀ i, T i → ¬ F.adj w i
  dw : into F W w = 3
  single : ∀ v, W v → into F T v ≤ 1
  twiceM : ∀ i, T i → into F W i = 2
  no : ∀ v, Q v → into F T v ≤ 1
  qtest : ∀ C U : Set67, (∀ b, C b → Q b) → (∀ y, U y → W y) → Independent F U →
    (∀ b y, C b → U y → ¬ F.adj b y) → count C + count U ≤ 4
  ttest : ∀ C U : Set67, (∀ b, C b → T b) → (∀ y, U y → W y) → Independent F U →
    (∀ b y, C b → U y → ¬ F.adj b y) → count C + count U ≤ 4
  pair : ∀ C D U : Set67, (∀ b, C b → Q b) → (∀ t, D t → T t) → (∀ y, U y → W y) →
    Independent F U → avoids F C U → avoids F D U → avoids F C D →
    count C + count D + count U ≤ 5

variable {F : Host} {W Q T : Set67} {w i j p r : V}

def dropV (T : Set67) (i : V) : Set67 := fun j => T j ∧ j ≠ i
def duo (p r : V) : Set67 := fun j => j = p ∨ j = r

theorem duo_size (ne : p ≠ r) : 2 ≤ count (duo p r) := by
  have a := count_lt (S := fun j => j = p) (T := duo p r) (v := r)
    (fun _ u => .inl u) (.inr rfl) (Ne.symm ne)
  rw [count_singleton] at a
  exact a

theorem nn (tf : ∀ i j k, ¬ Tri F i j k) {x y z : V} (xy : F.adj x y)
    (xz : F.adj x z) : ¬ F.adj y z :=
  fun e => tf x y z ⟨xy,e,F.symm xz⟩

namespace Data
variable (h : Data F W Q T w)
include h

theorem rest (ti : T i) : 2 ≤ count (dropV T i) := by
  have a := h.nt
  have b := Eight.erase_count (A := T) ti
  change count (dropV T i) + 1 = count T at b
  omega

theorem apart (ti : T i) : avoids F (dropV T i) (L F W i) := by
  intro b y db ly e
  exact db.2 (one (A := L F T y) (h.single y ly.1) ⟨db.1,F.symm e⟩ ⟨ti,F.symm ly.2⟩)

theorem isolated (ti : T i) (qp : Q p) (pi : F.adj p i) :
    ∀ j, dropV T i j → ¬ F.adj p j := by
  intro j tj pj
  exact tj.2 (one (A := L F T p) (h.no p qp) ⟨tj.1,pj⟩ ⟨ti,pi⟩)

theorem force (ti : T i) (qp : Q p) (pi : F.adj p i)
    (qr : Q r) (ne : p ≠ r) (free : ∀ j, dropV T i j → ¬ F.adj r j)
    {U : Set67} (sub : ∀ x, U x → W x) (ind : Independent F U) (size : 2 ≤ count U)
    (miss : avoids F (dropV T i) U) (silent : ∀ x, U x → ¬ F.adj p x) :
    ∃ x, U x ∧ F.adj r x := by
  apply Classical.byContradiction
  intro no
  have b := h.pair (duo p r) (dropV T i) U
    (by rintro _ (rfl|rfl) <;> assumption) (fun _ a => a.1) sub ind
    (by
      rintro _ x (rfl|rfl) a
      · exact silent x a
      · exact fun e => no ⟨x,a,e⟩)
    miss (by
      rintro _ j (rfl|rfl) a
      · exact h.isolated ti qp pi j a
      · exact free j a)
  have := duo_size ne
  have := h.rest ti
  omega

theorem meet_mask (ti : T i) (qp : Q p) (pi : F.adj p i)
    (qr : Q r) (ne : p ≠ r) (free : ∀ j, dropV T i j → ¬ F.adj r j) :
    ∃ x, L F W i x ∧ F.adj r x :=
  h.force ti qp pi qr ne free (fun _ a => a.1)
    (fun _ _ a b => nn h.tf a.2 b.2) (Nat.le_of_eq (h.twiceM i ti).symm)
    (h.apart ti) (fun _ m => nn h.tf (F.symm pi) m.2)

theorem partner_unique (ti : T i) (qp : Q p) (pi : F.adj p i)
    (qr : Q r) (ri : F.adj r i) : p = r := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,m,e⟩ := h.meet_mask ti qp pi qr ne (h.isolated ti qr ri)
  exact nn h.tf (F.symm ri) m.2 e

def dark (F : Host) (Q T : Set67) : Set67 := fun q => Q q ∧ ∀ t, T t → ¬ F.adj q t

theorem low_dark (C : Set67) (ct : ∀ i, C i → T i) :
    count Q ≤ count (dark F Q C) + count C := by
  have lo : (count Q : Int) ≤ (count (dark F Q C) : Int) + mass F Q C := by
    unfold mass
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro q
    by_cases qq : Q q
    · by_cases hit : ∃ t, C t ∧ F.adj q t
      · obtain ⟨t,m⟩ := hit
        have a : count (fun i => i = t) ≤ into F C q := count_mono fun _ e => e.symm ▸ m
        rw [count_singleton] at a
        simp only [keep,if_pos qq]
        split <;> omega
      · have b : dark F Q C q := ⟨qq,fun t tt e => hit ⟨t,tt,e⟩⟩
        simp [keep,qq,b]; omega
    · simp [keep,qq,dark]
  have hi : mass F C Q ≤ (count C : Int) := by
    rw [← indicator]
    apply total_le
    intro t
    by_cases tt : C t
    · have small : into F Q t ≤ 1 := by
        by_cases edge : ∃ q, Q q ∧ F.adj t q
        · obtain ⟨q,qq,e⟩ := edge
          have c : into F Q t ≤ count (fun z => z = q) :=
            count_mono fun _ z => h.partner_unique (ct t tt) z.1 (F.symm z.2) qq (F.symm e)
          rwa [count_singleton] at c
        · rw [show into F Q t = 0 from count_empty fun q a => edge ⟨q,a⟩]
          decide
      simp only [keep,if_pos tt]
      omega
    · simp [keep,tt]
  rw [mass_symm] at lo
  omega

theorem mask_hits (ti : T i) : ∃ a, L F W i a ∧ F.adj w a := by
  apply Classical.byContradiction
  intro no
  let U := fun x => x = w ∨ L F W i x
  have e := h.ttest (dropV T i) U (fun _ k => k.1)
    (fun _ u => u.elim (fun e => e.symm ▸ h.base) (fun k => k.1)) (by
      rintro a b (rfl|a) (rfl|b)
      · exact F.loopless _
      · exact fun e => no ⟨_,b,e⟩
      · exact fun e => no ⟨_,a,F.symm e⟩
      · exact nn h.tf a.2 b.2)
    (by
      rintro j _ k (rfl|a)
      · exact fun e => h.gap j k.1 (F.symm e)
      · exact h.apart ti _ _ k a)
  have more := count_lt (v := w) (S := L F W i) (T := U)
    (fun _ m => .inr m) (.inl rfl) (fun m => h.gap i ti (F.symm m.2))
  have size : count (L F W i) = 2 := h.twiceM i ti
  have := h.rest ti
  omega

theorem wq : ∃ p, Q p ∧ F.adj w p ∧ ∀ q, Q q → F.adj w q → q = p := by
  have meet : ∃ p, Q p ∧ F.adj w p := by
    apply Classical.byContradiction
    intro no
    have b := h.qtest Q (fun x => x = w) (fun _ a => a) (fun _ e => e.symm ▸ h.base)
      (by rintro _ _ rfl rfl; exact F.loopless _)
      (by rintro q _ qq rfl e; exact no ⟨q,qq,F.symm e⟩)
    rw [count_singleton,h.nq] at b
    omega
  obtain ⟨p,qp,wp⟩ := meet
  have small : into F Q w ≤ 1 := by
    have lo := h.qtest (L F Q w) (L F W w) (fun _ a => a.1) (fun _ a => a.1)
      (fun _ _ a b => nn h.tf a.2 b.2) (fun _ _ a b => nn h.tf a.2 b.2)
    change into F Q w + into F W w ≤ 4 at lo
    rw [h.dw] at lo
    omega
  exact ⟨p,qp,wp,fun _ qq e => one (A := L F Q w) small ⟨qq,e⟩ ⟨qp,wp⟩⟩

theorem mask_total (r : V) :
    mass F T (L F W r) + keep (F.adj r w) 1 ≤ 3 := by
  have hi : into F W r ≤ 3 := h.alpha _ (fun _ a => a.1) (fun _ _ a b => nn h.tf a.2 b.2)
  have a : mass F (L F W r) T + total (fun x => keep (x = w) (keep (F.adj r w) 1)) ≤
      (count (L F W r) : Int) := by
    unfold mass
    rw [← indicator,← total_add]
    apply total_le
    intro x
    by_cases eq : x = w
    · subst x
      have z : into F T w = 0 := count_empty fun t a => h.gap t a.1 a.2
      by_cases e : F.adj r w <;> simp [L,keep,h.base,e,z]
    · by_cases hx : L F W r x
      · have := h.single x hx.1
        simp only [keep,if_pos hx,if_neg eq]
        omega
      · simp [keep,eq,hx]
  rw [mass_symm,total_keep,count_singleton,Int.natCast_one,Int.one_mul] at a
  exact Int.le_trans a (Int.ofNat_le.mpr hi)

theorem at_most_one (r : V) (hits : ∀ i, T i → ∃ x, L F W i x ∧ F.adj r x) :
    ¬ F.adj r w ∧ ∀ i, T i → into F (L F W r) i ≤ 1 := by
  have lo (i) (ti : T i) : 1 ≤ into F (L F W r) i := by
    obtain ⟨x,m,e⟩ := hits i ti
    have a : count (fun z => z = x) ≤ into F (L F W r) i :=
      count_mono fun _ u => u.symm ▸ (show L F W r x ∧ F.adj i x from ⟨⟨m.1,e⟩,m.2⟩)
    rwa [count_singleton] at a
  have b := h.mask_total r
  have n := h.nt
  constructor
  · have le : (count T : Int) ≤ mass F T (L F W r) := by
      rw [← indicator]
      apply total_le
      intro i
      by_cases ti : T i
      · simp only [keep,if_pos ti]
        exact Int.ofNat_le.mpr (lo i ti)
      · simp [keep,ti]
    intro rw'
    simp [keep,rw'] at b
    omega
  · intro i ti
    by_cases small : into F (L F W r) i ≤ 1
    · exact small
    have le : (count T : Int) + count (fun z => z = i) ≤ mass F T (L F W r) := by
      rw [← indicator,← indicator,← total_add]
      apply total_le
      intro j
      by_cases ji : j = i
      · subst j
        simp only [keep,if_pos ti,if_true]
        omega
      · by_cases tj : T j
        · have := lo j tj
          simp only [keep,if_pos tj,if_neg ji]
          omega
        · simp [keep,tj,ji]
    rw [count_singleton] at le
    unfold keep at b
    split at b <;> omega

theorem away {q x : V} (ti : T i) (qq : Q q) (qi : F.adj q i)
    (qr : Q r) (free : ∀ j, T j → ¬ F.adj r j) (rw' : ¬ F.adj r w)
    (qw : ¬ F.adj q w) (mx : L F W i x) (wx : ¬ F.adj w x) : F.adj r x := by
  have ne : w ≠ x := fun e => h.gap i ti (F.symm (e.symm ▸ mx.2))
  obtain ⟨v,hv,ev⟩ := h.force ti qq qi qr (fun e => free i ti (e ▸ qi))
    (fun _ a => free _ a.1) (U := duo w x)
    (by rintro _ (rfl|rfl); exact h.base; exact mx.1)
    (by
      rintro _ _ (rfl|rfl) (rfl|rfl)
      · exact F.loopless _
      · exact wx
      · exact fun e => wx (F.symm e)
      · exact F.loopless _)
    (duo_size ne)
    (by
      rintro j _ tj (rfl|rfl)
      · exact fun e => h.gap _ tj.1 (F.symm e)
      · exact h.apart ti _ _ tj mx)
    (by rintro _ (rfl|rfl); exact qw; exact nn h.tf (F.symm qi) mx.2)
  exact (hv.resolve_left (fun e => rw' (e ▸ ev))) ▸ ev

omit h in
theorem erase (U : Set67) (v) (uv : U v) : count (dropV U v) + 1 = count U :=
  Eight.erase_count uv

theorem matched (i) (ti : T i) : ∃ p, Q p ∧ F.adj p i := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨p,qp,wp,uniq⟩ := h.wq
  let D := dark F Q T
  have two : 2 ≤ count D := by
    have low := h.low_dark (dropV T i) (fun _ t => t.1)
    have sub : count (dark F Q (dropV T i)) ≤ count D :=
      count_mono (fun q k => ⟨k.1,fun j tj e =>
        k.2 j ⟨tj,fun eq => miss ⟨q,k.1,eq ▸ e⟩⟩ e⟩)
    have rem := erase _ _ ti
    rw [h.nq] at low
    rw [h.nt] at rem
    omega
  have oneD : count (dropV D p) ≤ 1 := by
    have a := h.pair (dropV D p) T (fun x => x = w) (fun _ a => a.1.1)
      (fun _ a => a) (fun _ e => e.symm ▸ h.base)
      (by rintro _ _ rfl rfl; exact F.loopless _)
      (by rintro _ _ q rfl e; exact q.2 (uniq _ q.1.1 (F.symm e)))
      (by rintro _ _ t rfl e; exact h.gap _ t (F.symm e))
      (fun _ _ q t => q.1.2 _ t)
    rw [count_singleton,h.nt] at a
    omega
  have dp : D p := by
    apply Classical.byContradiction
    intro no
    have a : count D ≤ count (dropV D p) := count_mono fun _ d => ⟨d,fun e => no (e ▸ d)⟩
    omega
  have er : ∃ r, dropV D p r := by
    apply Classical.byContradiction
    intro no
    have a : count D ≤ count (fun q => q = p) :=
      count_mono fun q d => Classical.byContradiction fun e => no ⟨q,d,e⟩
    rw [count_singleton] at a
    omega
  obtain ⟨r,dr,rp⟩ := er
  have rw' : ¬ F.adj r w := fun e => rp (uniq _ dr.1 (F.symm e))
  have high : (count (dropV T i) : Int)*2 ≤ mass F T (L F W r) := by
    rw [← total_keep]
    apply total_le
    intro j
    by_cases dj : dropV T i j
    · have meet : ∃ q, Q q ∧ F.adj q j := by
        apply Classical.byContradiction
        intro no
        have low := h.low_dark (dropV (dropV T i) j) (fun _ a => a.1.1)
        have sub : count (dark F Q (dropV (dropV T i) j)) ≤ count D :=
          count_mono (fun q k => ⟨k.1,fun v tv e =>
            k.2 v ⟨⟨tv,fun eq => miss ⟨q,k.1,eq ▸ e⟩⟩,fun eq => no ⟨q,k.1,eq ▸ e⟩⟩ e⟩)
        have := erase _ _ ti
        have := erase _ _ dj
        have := erase _ _ dp
        have := h.nq
        have := h.nt
        omega
      obtain ⟨q,qq,qj⟩ := meet
      have pq : p ≠ q := fun e => dp.2 j dj.1 (e.symm ▸ qj)
      have rq : r ≠ q := fun e => dr.2 j dj.1 (e.symm ▸ qj)
      have qw : ¬ F.adj q w := fun e => pq (uniq _ qq (F.symm e)).symm
      have sub : into F W j ≤ into F (L F W r) j := by
        apply count_mono
        intro x mx
        refine ⟨⟨mx.1,?_⟩,mx.2⟩
        by_cases wx : F.adj w x
        · apply Classical.byContradiction
          intro rx
          let C := fun v => v = p ∨ duo q r v
          have more : count (duo q r) < count C := count_lt (v := p)
            (fun _ a => .inr a) (.inl rfl) (fun a => a.elim pq (Ne.symm rp))
          have e := h.pair C (dropV T j) (fun v => v = x)
            (by rintro _ (rfl|rfl|rfl); exact qp; exact qq; exact dr.1)
            (fun _ a => a.1) (fun _ e => e.symm ▸ mx.1)
            (by rintro _ _ rfl rfl; exact F.loopless _)
            (by
              rintro _ _ (rfl|rfl|rfl) rfl
              · exact nn h.tf wp wx
              · exact nn h.tf (F.symm qj) mx.2
              · exact rx)
            (by rintro v _ tv rfl; exact h.apart dj.1 v _ tv mx)
            (by
              rintro _ v (rfl|rfl|rfl) tv
              · exact dp.2 v tv.1
              · exact h.isolated dj.1 qq qj v tv
              · exact dr.2 v tv.1)
          rw [count_singleton] at e
          have := duo_size (Ne.symm rq)
          have := h.rest dj.1
          omega
        · exact h.away dj.1 qq qj dr.1 dr.2 rw' qw mx wx
      rw [h.twiceM _ dj.1] at sub
      simp only [keep,if_pos dj,if_pos dj.1]
      exact Int.ofNat_le.mpr sub
    · simp only [keep,if_neg dj]
      split <;> omega
  have totalHits := h.mask_total r
  have := h.rest ti
  simp [keep,rw'] at totalHits
  omega

theorem other {a : V} (ti : T i) (ma : L F W i a) (wa : F.adj w a) :
    ∃ b, L F W i b ∧ b ≠ a ∧ ¬ F.adj w b := by
  have small := (h.at_most_one w (fun _ => h.mask_hits)).2 i ti
  apply Classical.byContradiction
  intro no
  have sub : into F W i ≤ count (fun t => t = a) := by
    apply count_mono
    intro b mb
    apply Classical.byContradiction
    intro ne
    apply no
    exact ⟨b,mb,ne,fun wb => ne (one (A := L F (L F W w) i) small
      ⟨⟨mb.1,wb⟩,mb.2⟩ ⟨⟨ma.1,wa⟩,ma.2⟩)⟩
  rw [h.twiceM i ti,count_singleton] at sub
  omega

theorem full {x : V} (nx : L F W w x) : ∃ i, T i ∧ F.adj i x := by
  apply Classical.byContradiction
  intro no
  have totalT : mass F T W = (count T : Int)*2 := by
    rw [← total_keep]
    refine total_congr fun t => ?_
    by_cases tt : T t
    · simp [h.twiceM t tt]
    · simp [keep,tt]
  have high : mass F W T + count (duo w x) ≤ (count W : Int) := by
    unfold mass
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro y
    by_cases d : duo w x y
    · have wy : W y := d.elim (fun e => e.symm ▸ h.base) (fun e => e.symm ▸ nx.1)
      have eq : into F T y = 0 := count_empty fun t a =>
        d.elim (fun e => h.gap _ a.1 (e ▸ a.2)) (fun e => no ⟨_,a.1,F.symm (e ▸ a.2)⟩)
      simp [keep,eq,d,wy]
    · by_cases wy : W y
      · have := h.single y wy
        simp only [keep,if_pos wy,if_neg d]
        omega
      · simp [keep,d,wy]
  rw [mass_symm,totalT,h.nt,h.nw] at high
  have wx : w ≠ x := fun e => F.loopless x (e ▸ nx.2)
  have := duo_size wx
  omega

theorem impossible : False := by
  obtain ⟨p,qp,wp,uniq⟩ := h.wq
  have spare : ∃ r, dark F Q T r := by
    apply Classical.byContradiction
    intro no
    have lo := h.low_dark T (fun _ e => e)
    rw [h.nt,h.nq,count_empty (fun t k => no ⟨t,k⟩)] at lo
    omega
  obtain ⟨r,qr,free⟩ := spare
  have hits (i) (ti : T i) : ∃ x, L F W i x ∧ F.adj r x := by
    obtain ⟨q,qq,qi⟩ := h.matched i ti
    exact h.meet_mask ti qq qi qr (fun e => free i ti (e ▸ qi)) (fun _ j => free _ j.1)
  obtain ⟨rw',oneR⟩ := h.at_most_one r hits
  have pr : p ≠ r := fun e => rw' (F.symm (e ▸ wp))
  have common : ∃ a, L F W w a ∧ F.adj r a := by
    apply Classical.byContradiction
    intro no
    have test := h.qtest (duo p r) (L F W w) (by rintro _ (rfl|rfl) <;> assumption)
      (fun _ u => u.1) (fun _ _ a b => nn h.tf a.2 b.2)
      (by
        rintro _ x (rfl|rfl) m
        · exact nn h.tf wp m.2
        · exact fun e => no ⟨_,m,e⟩)
    have k : count (L F W w) = 3 := h.dw
    have := duo_size pr
    omega
  obtain ⟨a,na,ra⟩ := common
  obtain ⟨i,ti,ia⟩ := h.full na
  obtain ⟨b,mb,ba,wb⟩ := h.other ti ⟨na.1,ia⟩ na.2
  have br : ¬ F.adj b r := fun e => ba (one (A := L F (L F W r) i) (oneR i ti)
    ⟨⟨mb.1,F.symm e⟩,mb.2⟩ ⟨⟨na.1,ra⟩,ia⟩)
  have pi : F.adj p i := by
    obtain ⟨q,qq,qi⟩ := h.matched i ti
    by_cases eq : q = p
    · exact eq ▸ qi
    exact (br (F.symm (h.away ti qq qi qr free rw' (fun e => eq (uniq _ qq (F.symm e))) mb wb))).elim
  apply quad_end h.tf h.alpha h.nq h.qtest h.base na.1 mb.1 qp qr pr wb
    (nn h.tf mb.2 ia) na.2 h.dw (nn h.tf mb.2 (F.symm pi)) br
  intro v nv va
  obtain ⟨j,tj,jv⟩ := h.full nv
  have ji : j ≠ i := by
    intro e
    apply va
    exact one (A := L F (L F W w) i) ((h.at_most_one w (fun _ => h.mask_hits)).2 i ti)
      ⟨nv,e ▸ jv⟩ ⟨na,ia⟩
  obtain ⟨q,qq,qj⟩ := h.matched j tj
  have nq : q ≠ p := fun e => h.isolated ti qp pi j ⟨tj,ji⟩ (e ▸ qj)
  obtain ⟨u,mu,uv,wu⟩ := h.other tj ⟨nv.1,jv⟩ nv.2
  have ru := h.away tj qq qj qr free rw' (fun e => nq (uniq _ qq (F.symm e))) mu wu
  exact ⟨nn h.tf nv.2 wp,fun e => uv (one (A := L F (L F W r) j) (oneR j tj)
      ⟨⟨mu.1,ru⟩,mu.2⟩ ⟨⟨nv.1,F.symm e⟩,jv⟩),
    q,qq,nq,fun e => free j tj (e ▸ qj),nn h.tf jv (F.symm qj)⟩

end Data
end Erdos151.Order67.LocalHall.Quad
