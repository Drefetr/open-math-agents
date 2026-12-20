import order67_lean.selection32.Masks
import order67_lean.selection32.Single
import order67_lean.selection32.Penalty

/-! Covering a new link through six positions. A nonbipartite link has a
cut with a unique exceptional edge and a single edge from each endpoint to
the opposite side. Thus at most three old chord masks need to be inspected.
This avoids enumerating link isomorphism classes or sorted triples. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Link
variable {G : Host} {L : Set67} {p : V → Bool} {i j : V}

def Arm (G : Host) (L : Set67) (p : V → Bool) (i : V) :=
  fun x => L x ∧ p x = false ∧ G.adj i x

/-- A single neighbour opposite i permits moving i across the cut. -/
theorem Defect.turn (d : Defect G L p i j) (nb : ¬ Bip G L)
    (few : count (Arm G L p i) ≤ 1) :
    ∃ x, Defect G L (move p i) i x := by
  obtain ⟨x,hx,px,ix⟩ := d.arm nb
  refine ⟨x,d.left,hx,ix,by simp [move],by simp [move,px],?_⟩
  intro a b ha hb ab eq
  rcases d.new_edge ha hb ab eq with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨rfl,one few ⟨hb,h,ab⟩ ⟨hx,px,ix⟩⟩
  · exact .inr ⟨one few ⟨ha,h,G.symm ab⟩ ⟨hx,px,ix⟩,rfl⟩

theorem Defect.tight (d : Defect G L p i j) (tf : TriangleFreeOn G L) (nb : ¬ Bip G L)
    (small : size L p ≤ 3) (few : count (Arm G L p i) ≤ 1) :
    ∃ x, Defect G L (move p i) i x ∧ count (Arm G L (move p i) i) ≤ 1 ∧
      count (Arm G L (move p i) x) ≤ 1 := by
  obtain ⟨x,dx⟩ := d.turn nb few
  refine ⟨x,dx,?_,?_⟩
  · have le : count (Arm G L (move p i) i) ≤ count (fun t => t = j) := by
      apply count_mono
      rintro t ⟨ht,e,it⟩
      have a : p t = true := by simp [move] at e; exact e.2
      rcases d.unique i t d.left ht it (d.pi'.trans a.symm) with h | h
      · exact h.2
      · exact (G.loopless _ (h.1 ▸ d.edge)).elim
    rwa [count_singleton] at le
  · let A := fun t => L t ∧ p t = true ∧ t ≠ i
    have lt : count A < size L p :=
      count_lt (fun _ h => ⟨h.1,h.2.1⟩) (v := i) ⟨d.left,d.pi'⟩ (fun h => h.2.2 rfl)
    have lt' : count (Arm G L (move p i) x) < count A := by
      refine count_lt ?_ (v := j)
        ⟨d.right,d.pj',fun e => G.loopless i (e ▸ d.edge)⟩
        (fun h => tf i x j d.left dx.right d.right ⟨dx.edge,h.2.2,G.symm d.edge⟩)
      rintro t ⟨ht,e,_⟩
      simp [move] at e
      exact ⟨ht,e.2,e.1⟩
    omega

/-- With three positions opposite, at least one endpoint has only one arm.
Moving that endpoint gives the desired split even for the other endpoint. -/
theorem compressed (tf : TriangleFreeOn G L) (six : count L ≤ 6) (nb : ¬ Bip G L) :
    ∃ p i j, Defect G L p i j ∧ size L (flip p) = 2 ∧ count (Arm G L p i) ≤ 1 ∧
      count (Arm G L p j) ≤ 1 := by
  obtain ⟨p,i,j,d,small,other⟩ := balanced tf (by omega) nb
  have left := d.three tf nb
  have both : count (Arm G L p i) + count (Arm G L p j) ≤ size L (flip p) :=
    count_disjoint_le (fun _ h => ⟨h.1,by simp [flip,h.2.1]⟩)
      (fun _ h => ⟨h.1,by simp [flip,h.2.1]⟩)
      (fun x h k => tf i j x d.left d.right h.1 ⟨d.edge,k.2.2,G.symm h.2.2⟩)
  suffices ∀ a b, Defect G L p a b → count (Arm G L p a) ≤ 1 →
      ∃ r u v, Defect G L r u v ∧ size L (flip r) = 2 ∧ count (Arm G L r u) ≤ 1 ∧
        count (Arm G L r v) ≤ 1 by
    by_cases h : count (Arm G L p i) ≤ 1
    · exact this i j d h
    · exact this j i d.symm (by omega)
  intro a b edge few
  obtain ⟨x,dx,h,k⟩ := edge.tight tf nb (by omega) few
  have new : size L (flip (move p a)) < size L p := by
    refine count_lt ?_ (v := a) ⟨edge.left,edge.pi'⟩ (by simp [flip,move])
    rintro t ⟨ht,e⟩
    simp [flip,move] at e
    exact ⟨ht,e.2⟩
  have lo := dx.two tf nb
  exact ⟨_,_,_,dx,by omega,h,k⟩

theorem copies_eq (L : Set67) (f : V → Mask) :
    (copies L (fun k x => readBit (f x) k) : Int) =
      total (fun x => keep (L x) (wt (f x) : Int)) := by
  unfold copies used
  rw [Int.natCast_add,Int.natCast_add,← indicator,← indicator,← indicator,← total_add,← total_add]
  apply total_congr
  intro x
  by_cases h : L x
  · simp only [keep,h,true_and,if_true,wt]
    split <;> split <;> split <;> simp_all
  · simp [keep,h]

def assign (p : V → Bool) (i j : V) (r s t b : Mask) (x : V) :=
  if x = i then r else if x = j then s else if p x then t else b

theorem assignment_cost (D : Defect G L p i j) (two : size L (flip p) = 2)
    (six : count L ≤ 6) (five : 5 ≤ count L)
    {r s t b : Mask}
    (h5 : wt r + wt s + wt t + 2 * wt b ≤ 7)
    (h6 : wt r + wt s + 2 * wt t + 2 * wt b ≤ 9) :
    copies L (fun k x => readBit (assign p i j r s t b x) k) ≤ count L + q (count L) := by
  have ji : j ≠ i := fun e => G.loopless i (e ▸ D.edge)
  have cost :
      (copies L (fun k x => readBit (assign p i j r s t b x) k) : Int) =
        (count L : Int) * wt t + (size L (flip p) : Int) * ((wt b : Int) - wt t) +
        (count (fun x => x = i) : Int) * ((wt r : Int) - wt t) +
        (count (fun x => x = j) : Int) * ((wt s : Int) - wt t) := by
    unfold size
    rw [copies_eq,← total_keep,← total_keep,← total_keep,← total_keep,
      ← total_add,← total_add,← total_add]
    apply total_congr
    intro x
    by_cases a : x = i
    · subst x
      simp [keep,assign,Ne.symm ji,D.left,D.pi',flip]; omega
    by_cases d : x = j
    · subst x
      simp [keep,assign,ji,D.right,D.pj',flip]; omega
    by_cases hx : L x <;> cases k : p x <;> simp [keep,assign,a,d,hx,flip,k]
    omega
  rw [two,count_singleton,count_singleton] at cost
  rcases show count L = 5 ∨ count L = 6 by omega with h|h <;>
    rw [h] at cost ⊢ <;> simp [q] <;> omega

theorem nonbipartite (tf : TriangleFreeOn G L) (six : count L ≤ 6)
    (c : Triple) (sym : ∀ k x y, c k x y = c k y x)
    (cov : ∀ x y, L x → L y → G.adj x y → Covered c x y) (nb : ¬ Bip G L) :
    ∃ u, Legal G L c u ∧ Spread L u ∧ copies L u ≤ count L + q (count L) := by
  obtain ⟨p,i,j,D,two,ui,uj⟩ := compressed tf six nb
  obtain ⟨x,hx,px,ix⟩ := D.arm nb
  obtain ⟨y,hy,py,jy⟩ := D.symm.arm nb
  obtain ⟨e,he⟩ := encode (fun k => c k i j) (cov i j D.left D.right D.edge)
  obtain ⟨a,ha⟩ := encode (fun k => c k i x) (cov i x D.left hx ix)
  obtain ⟨d,hd⟩ := encode (fun k => c k j y) (cov j y D.right hy jy)
  obtain ⟨z,fit⟩ := templates e a d
  obtain ⟨r,s,t,b,pat⟩ : ∃ r s t b, Fits r s t b e a d :=
    ⟨_,_,_,_,fit⟩
  obtain ⟨hrs,hrb,hsb,hopp,h5,h6⟩ := pat
  have ji : j ≠ i := fun h => G.loopless i (h ▸ D.edge)
  let f := assign p i j r s t b
  have left : f i = r := by simp [f,assign]
  have right : f j = s := by simp [f,assign,ji]
  have opp (w) (pw : p w = false) : f w = b := by
    have wi : w ≠ i := fun h => by subst w; simp [D.pi'] at pw
    have wj : w ≠ j := fun h => by subst w; simp [D.pj'] at pw
    simp [f,assign,wi,wj,pw]
  refine ⟨fun k w => readBit (f w) k,?_,fun w _ => nonempty (f w),
    assignment_cost D two six (by have := D.three tf nb; have := partition L p; omega) h5 h6⟩
  intro k
  have cross (v w) (hw : L w) (vw : G.adj v w) (pv : p v = true) (pw : p w = false) :
      ¬ (readBit (f v) k = c k v w ∧ c k v w = readBit (f w) k) := by
    rw [opp w pw]
    by_cases vi : v = i
    · subst v
      have wx := one ui (x := w) (y := x) ⟨hw,pw,vw⟩ ⟨hx,px,ix⟩
      rw [left,wx,ha]
      exact hrb k
    by_cases vj : v = j
    · subst v
      have wy := one uj (x := w) (y := y) ⟨hw,pw,vw⟩ ⟨hy,py,jy⟩
      rw [right,wy,hd]
      exact hsb k
    have fv : f v = t := by simp [f,assign,vi,vj,pv]
    rw [fv]
    exact fun h => hopp k (h.1.trans h.2)
  rintro v w hv hw vw ⟨a',b'⟩
  dsimp only at a' b'
  by_cases eq : p v = p w
  · rcases D.unique v w hv hw vw eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [left,he] at a'
      rw [right,he] at b'
      exact hrs k ⟨a',b'⟩
    · rw [right,sym k v w,he] at a'
      rw [left,sym k v w,he] at b'
      exact hrs k ⟨b'.symm,a'.symm⟩
  cases pv : p v <;> cases pw : p w
  · exact (eq (pv.trans pw.symm)).elim
  · exact cross w v hv (G.symm vw) pw pv
      ⟨b'.symm.trans (sym k v w),(sym k w v).trans a'.symm⟩
  · exact cross v w hw vw pv pw ⟨a',b'⟩
  · exact (eq (pv.trans pw.symm)).elim

theorem two_vertices (few : count L ≤ 2) : ∃ x y, ∀ z, L z → z = x ∨ z = y := by
  by_cases h : ∃ x, L x
  · obtain ⟨x,hx⟩ := h
    by_cases g : ∃ y, L y ∧ y ≠ x
    · obtain ⟨y,hy,ne⟩ := g
      have lt : count (fun t => L t ∧ t ≠ x) < count L :=
        count_lt (fun _ h => h.1) hx (fun h => h.2 rfl)
      refine ⟨x,y,?_⟩
      intro z hz
      by_cases e : z = x
      · exact .inl e
      · exact .inr (one (by omega : count (fun t => L t ∧ t ≠ x) ≤ 1)
          ⟨hz,e⟩ ⟨hy,ne⟩)
    · exact ⟨x,x,fun z hz => .inl (Classical.byContradiction fun h => g ⟨z,hz,h⟩)⟩
  · exact ⟨0,0,fun z hz => (h ⟨z,hz⟩).elim⟩

/-- Up to order three all chords form a star, possibly empty. Assign one
bit at each position by the two incident masks. -/
theorem star (small : count L ≤ 3) (c : Triple) (sym : ∀ k x y, c k x y = c k y x)
    (cov : ∀ x y, L x → L y → G.adj x y → Covered c x y) (bip : Bip G L) :
    ∃ u, Legal G L c u ∧ Spread L u ∧ copies L u ≤ count L + q (count L) := by
  obtain ⟨p,hp,psize⟩ := small_side bip
  have centre : ∃ i, ∀ v w, L v → L w → G.adj v w → v = i ∨ w = i := by
    by_cases h : ∃ i, L i ∧ p i = true
    · obtain ⟨i,hi⟩ := h
      have single : count (fun x => L x ∧ p x = true) ≤ 1 :=
        show size L p ≤ 1 by omega
      refine ⟨i,?_⟩
      intro v w hv hw vw
      cases pv : p v
      · have pw : p w = true := by
          cases e : p w
          · exact (hp _ _ hv hw vw (pv.trans e.symm)).elim
          · rfl
        exact .inr (one single ⟨hw,pw⟩ hi)
      · exact .inl (one single ⟨hv,pv⟩ hi)
    · refine ⟨0,?_⟩
      intro v w hv hw vw
      cases pv : p v <;> cases pw : p w
      · exact (hp _ _ hv hw vw (pv.trans pw.symm)).elim
      · exact (h ⟨w,hw,pw⟩).elim
      · exact (h ⟨v,hv,pv⟩).elim
      · exact (h ⟨w,hw,pw⟩).elim
  obtain ⟨i,hc⟩ := centre
  let N := fun v => L i ∧ L v ∧ G.adj i v
  have few : count N ≤ 2 := by
    by_cases h : L i
    · have lt : count N < count L :=
        count_lt (fun _ a => a.2.1) h (fun a => G.loopless i a.2.2)
      omega
    · rw [count_empty (fun _ a => h a.1)]
      decide
  obtain ⟨x,y,all⟩ := two_vertices few
  have label (v) : ∃ a, N v → ∀ k, c k i v = readBit a k := by
    by_cases h : N v
    · obtain ⟨a,ha⟩ := encode (fun k => c k i v) (cov _ _ h.1 h.2.1 h.2.2)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun n => (h n).elim⟩
  obtain ⟨a,ha⟩ := label x
  obtain ⟨b,hb⟩ := label y
  obtain ⟨r,s,t,hr,hs,ht,rs,rt⟩ := star_masks a b
  let f := fun z => if z = i then r else if z = x then s else t
  refine ⟨fun k z => readBit (f z) k,?_,fun z _ => nonempty (f z),?_⟩
  · intro k
    have good (w) (hw : N w) :
        ¬ (readBit (f i) k = c k i w ∧ c k i w = readBit (f w) k) := by
      have ne : w ≠ i := fun e => G.loopless i (e ▸ hw.2.2)
      by_cases eq : w = x
      · subst w
        simp only [f,if_true,ne,if_false,ha hw]
        exact rs k
      · have wy := (all _ hw).resolve_left eq
        subst w
        simp only [f,if_true,ne,eq,if_false,hb hw]
        exact rt k
    rintro v w hv hw vw ⟨a',b'⟩
    rcases hc v w hv hw vw with eq|eq
    · subst v
      exact good _ ⟨hv,hw,vw⟩ ⟨a',b'⟩
    · subst w
      exact good _ ⟨hw,hv,G.symm vw⟩
        ⟨b'.symm.trans (sym k v i),(sym k i v).trans a'.symm⟩
  · have unit (v) : wt (f v) = 1 := by unfold f; split <;> first | assumption | split <;> assumption
    have e := copies_eq L f
    simp only [unit,Int.natCast_one,indicator] at e
    omega

theorem bipartite (four : 4 ≤ count L) (six : count L ≤ 6)
    (c : Triple) (bip : Bip G L) :
    ∃ u, Legal G L c u ∧ Spread L u ∧ copies L u ≤ count L + q (count L) := by
  obtain ⟨p,hp,small⟩ := small_side bip
  let u : Spokes := fun k => if k = 1 then flip p else p
  refine ⟨u,?_,?_,?_⟩
  · intro k x y hx hy xy h
    have eq : u k x = u k y := h.1.trans h.2
    by_cases e : k = 1 <;> exact hp x y hx hy xy (by simpa [u,e,flip] using eq)
  · intro x _
    cases px : p x
    · exact ⟨1,by simp [u,flip,px]⟩
    · exact ⟨0,px⟩
  · change size L p + size L (flip p) + size L p ≤ count L + q (count L)
    rw [partition]
    unfold q
    split <;> first | omega | split <;> first | omega | split <;> omega

end Link

/-- The covering extension for every set of at most six spokes. The
premises refer only to this link and the previously fixed chord bits. -/
theorem covering_extension {G : Host} {L : Set67} (tf : TriangleFreeOn G L) (six : count L ≤ 6)
    (c : Triple) (sym : ∀ i x y, c i x y = c i y x)
    (cov : ∀ x y, L x → L y → G.adj x y → Covered c x y) :
    ∃ u, Legal G L c u ∧ Spread L u ∧ copies L u ≤ count L + q (count L) := by
  by_cases h : Link.Bip G L
  · by_cases small : count L ≤ 3
    · exact Link.star small c sym cov h
    · exact Link.bipartite (by omega) six c h
  · exact Link.nonbipartite tf six c sym cov h

end Erdos151.Order67.Selection32
