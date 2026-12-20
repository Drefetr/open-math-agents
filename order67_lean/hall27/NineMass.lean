import order67_lean.hall27.SharedMask
import order67_lean.hall27.NineBase

/-! The three masks use all positions outside R. Each R-vertex has
degree four. At five vertices their edge costs exceed the available
degrees. At four vertices all the bounds are tight. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
namespace NineData
variable {F : Host} {W T : Set67} (h : NineData F W T) {t y : V}
include h

theorem mask_alpha (tt : T t) :
    SmallAlpha F (fun i => missed F W T i ∨ L F W t i) 3 := by
  intro U sub ind
  let J := fun i => T i ∧ i ≠ t
  have cov := count_cover_le (S := J) (T := fun i => i = t) (U := T)
    (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
  rw [count_singleton,h.n] at cov
  have p := h.ht J U (fun _ a => a.1)
    (fun i a => (sub i a).elim (fun b => b.1) (fun b => b.1)) ind (by
      intro b j u v e
      rcases sub j v with m|l
      · exact m.2 b u.1 e
      · exact u.2 (one (A := L F T j)
          (show into F T j ≤ 1 from Nat.le_of_not_lt fun k => h.no ⟨j,l.1,k⟩)
          ⟨u.1,F.symm e⟩ ⟨tt,F.symm l.2⟩))
  omega

theorem crossing (tt : T t) :
    ((count (missed F W T) : Int) - 1) * count (L F W t) - count (missed F W T) ≤
      mass F (missed F W T) (L F W t) := by
  have a := h.mask_alpha tt
  have sep (i) (m : missed F W T i) (l : L F W t i) := m.2 t tt l.2
  have ind : Independent F (L F W t) := fun i j b c e => h.tf t i j ⟨b.2,e,F.symm c.2⟩
  by_cases full : count (L F W t) = 3
  · have e := mask_mass_full h.tf (by rw [full]; exact a) sep ind
    rw [full] at e ⊢
    omega
  by_cases pair : count (L F W t) = 2
  · have e := mask_mass_spare h.tf (by rw [pair]; exact a) sep ind
    rw [pair]
    omega
  have nn : 0 ≤ mass F (missed F W T) (L F W t) := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro i
    unfold keep
    split <;> omega
  have := h.mask_size tt
  rcases (show count (L F W t) = 0 ∨ count (L F W t) = 1 by omega) with r|r <;>
    rw [r] <;> omega

theorem room (bonus : V → Int)
    (cost : ∀ i, T i →
      ((count (missed F W T) : Int) - 1) * count (L F W i) - count (missed F W T) + bonus i ≤
        mass F (missed F W T) (L F W i)) :
    ((count (missed F W T) : Int) - 1) * (12 - count (missed F W T)) -
      3 * count (missed F W T) + total (fun t => keep (T t) (bonus t)) +
      twice (cut F (missed F W T)) ≤ (count (missed F W T) : Int) * 4 := by
  have e := mask_aggregate bonus h.no cost
  have used : mass F (missed F W T) W = (count (missed F W T) : Int) * 4 := by
    rw [← total_keep]
    apply total_congr
    intro i
    by_cases m : missed F W T i
    · rw [(h.regular m).2]
      rfl
    · simp [keep,m]
  rw [used,h.n,h.twelve,mass_self] at e
  exact e

theorem tight :
    ((count (missed F W T) : Int) - 1) * (12 - count (missed F W T)) -
      3 * count (missed F W T) +
      twice (cut F (missed F W T)) ≤ (count (missed F W T) : Int) * 4 := by
  have e := h.room (fun _ => 0) (fun i ti => by rw [Int.add_zero]; exact h.crossing ti)
  simpa [keep] using e

theorem not_five (q : count (missed F W T) = 5) : False := by
  have deg := degree_sum_lower (r := 1) h.tf (alpha_one h.tf) h.missed_small
  have e := h.tight
  rw [q] at deg e
  omega

theorem matching (q : count (missed F W T) = 4) (my : missed F W T y) :
    into F (missed F W T) y = 1 := by
  have e := h.tight
  rw [q] at e
  have deg (i) (m : missed F W T i) : 1 ≤ into F (missed F W T) i := by
    have := alpha_step (r := 1) h.tf (alpha_one h.tf) h.missed_small i m
    omega
  by_cases high : 2 ≤ into F (missed F W T) y
  · have low : (count (missed F W T) : Int) + count (fun i => i = y) ≤ twice (cut F (missed F W T)) := by
      rw [← mass_self,← indicator,← indicator,← total_add]
      apply total_le
      intro i
      by_cases eq : i = y
      · subst i
        simp only [keep,if_pos my,if_true]
        omega
      · by_cases m : missed F W T i
        · have := deg i m
          simp only [keep,if_pos m,if_neg eq]
          omega
        · simp [keep,m,eq]
    rw [q,count_singleton] at low
    omega
  have := deg y my
  omega

theorem two_edges (q : count (missed F W T) = 4) (tt : T t) (p : count (L F W t) = 2) :
    mass F (missed F W T) (L F W t) = 2 := by
  have lo := h.crossing tt
  rw [q,p] at lo
  by_cases hi : 3 ≤ mass F (missed F W T) (L F W t)
  · have e := h.room (fun i => keep (i = t) 1) (by
      intro i ti
      by_cases eq : i = t
      · subst i
        rw [q,p]
        simp [keep]
        omega
      · simp only [keep,if_neg eq,Int.add_zero]
        exact h.crossing ti)
    have single : total (fun i => keep (T i) (keep (i = t) 1)) = 1 := by
      have eq : total (fun i => keep (T i) (keep (i = t) 1)) = (count (fun i => i = t) : Int) := by
        rw [← indicator]
        apply total_congr
        intro i
        by_cases it : i = t
        · subst i
          simp [keep,tt]
        · simp [keep,it]
      rw [eq,count_singleton]
      rfl
    have deg := degree_sum_lower (r := 1) h.tf (alpha_one h.tf) h.missed_small
    rw [single,q] at e
    rw [q] at deg
    omega
  omega

omit h in
private theorem find_two {R : Set67} (n : 2 ≤ count R) : ∃ i j, R i ∧ R j ∧ i ≠ j := by
  have someR : ∃ i, R i := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := R) (fun i r => no ⟨i,r⟩)
    omega
  obtain ⟨i,ri⟩ := someR
  apply Classical.byContradiction
  intro no
  have small := count_mono (S := R) (T := fun j => j = i) (fun j r =>
    Classical.byContradiction fun ne => no ⟨j,i,r,ri,ne⟩)
  rw [count_singleton] at small
  omega

theorem pairing (q : count (missed F W T) = 4) (tt : T t) (p : count (L F W t) = 2) :
    ∃ a b c d, missed F W T a ∧ missed F W T b ∧ missed F W T c ∧ missed F W T d ∧
      F.adj a b ∧ F.adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      into F (L F W t) a = 1 ∧ into F (L F W t) b = 1 ∧
      into F (L F W t) c = 0 ∧ into F (L F W t) d = 0 := by
  let D := missed F W T
  let M := L F W t
  let K := fun i => D i ∧ into F M i = 0
  have mass2 : mass F D M = 2 := h.two_edges q tt p
  have nk : (count D : Int) ≤ count K + mass F D M := by
    unfold mass
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro i
    by_cases d : D i
    · simp only [K,keep,d,true_and,if_true]
      split <;> omega
    · simp [K,keep,d]
  change count D = 4 at q
  obtain ⟨c,d,kc,kd,ne⟩ := find_two (R := K) (by omega)
  have edge (i j) (ki : K i) (kj : K j) (ij : i ≠ j) : F.adj i j := by
    apply Classical.byContradiction
    intro no
    let R := fun v => v = i ∨ v = j
    have ind : Independent F R := by
      rintro _ _ (rfl|rfl) (rfl|rfl)
      · exact F.loopless _
      · exact no
      · exact fun e => no (F.symm e)
      · exact F.loopless _
    have subs (u) (r : R u) : K u := r.elim (fun e => e.symm ▸ ki) (fun e => e.symm ▸ kj)
    have noE (u v) (k : K u) (m : M v) (e : F.adj u v) : False := by
      have l : count (fun z => z = v) ≤ into F M u := count_mono fun _ eq => eq.symm ▸ And.intro m e
      rw [count_singleton,k.2] at l
      omega
    have s := h.mask_alpha tt (fun u => R u ∨ M u)
      (fun u a => a.imp_left (fun r => (subs u r).1)) (by
        rintro u v (a|a) (b|b) e
        · exact ind _ _ a b e
        · exact noE _ _ (subs u a) b e
        · exact noE _ _ (subs v b) a (F.symm e)
        · exact h.tf t u v ⟨a.2,e,F.symm b.2⟩)
    have add := count_disjoint_le (S := R) (T := M) (U := fun u => R u ∨ M u)
      (fun _ r => .inl r) (fun _ m => .inr m) (fun u r m => (subs u r).1.2 t tt m.2)
    change count M = 2 at p
    have := Nat.le_trans add s
    have small : count R ≤ 1 := by omega
    exact ij (one (A := R) small (.inl rfl) (.inr rfl))
  have cd := edge c d kc kd ne
  let R := fun i => D i ∧ i ≠ c ∧ i ≠ d
  have nr : 2 ≤ count R := by
    have cover := count_cover_le (U := D) (S := R) (T := fun i => i = c ∨ i = d) (by
      intro i di
      by_cases ic : i = c
      · exact .inr (.inl ic)
      by_cases id : i = d
      · exact .inr (.inr id)
      exact .inl ⟨di,ic,id⟩)
    have top := count_cover_le (U := fun i => i = c ∨ i = d)
      (S := fun i => i = c) (T := fun i => i = d) (fun _ a => a)
    rw [count_singleton,count_singleton] at top
    have := Nat.le_trans cover (Nat.add_le_add_left top (count R))
    omega
  obtain ⟨a,b,ra,rb,ab⟩ := find_two nr
  have noC (x) (r : R x) (e : F.adj c x) : False :=
    r.2.2 (one (A := L F D c) (Nat.le_of_eq (h.matching q kc.1)) ⟨r.1,e⟩ ⟨kd.1,cd⟩)
  have pos (x) (r : R x) : 1 ≤ into F M x :=
    Nat.le_of_not_lt (fun low => noC x r (edge c x kc ⟨r.1,by omega⟩ (Ne.symm r.2.1)))
  have adj : F.adj a b := by
    have ex : ∃ v, D v ∧ F.adj a v := by
      apply Classical.byContradiction
      intro no
      have zero : into F D a = 0 := count_empty fun i m => no ⟨i,m⟩
      have oneD : into F D a = 1 := h.matching q ra.1
      omega
    obtain ⟨v,dv,e⟩ := ex
    have vc : v ≠ c := fun eq => noC a ra (F.symm (eq ▸ e))
    have vd : v ≠ d := fun eq => ra.2.1
      (one (A := L F D d) (Nat.le_of_eq (h.matching q kd.1))
        ⟨ra.1,F.symm (eq ▸ e)⟩ ⟨kc.1,F.symm cd⟩)
    have hi : count R ≤ 2 := by
      have lo := count_disjoint_le (S := R) (T := fun i => i = c ∨ i = d) (U := D)
        (fun _ r => r.1) (fun _ a => a.elim (fun e => e.symm ▸ kc.1) (fun e => e.symm ▸ kd.1))
        (fun _ r a => a.elim r.2.1 r.2.2)
      have two := count_disjoint_le (S := fun i => i = c) (T := fun i => i = d)
        (U := fun i => i = c ∨ i = d) (fun _ p => .inl p) (fun _ p => .inr p)
        (fun _ e f => ne (e.symm.trans f))
      rw [count_singleton,count_singleton] at two
      omega
    have l := count_lt (S := fun i => R i ∧ i ≠ a) (T := R)
      (v := a) (fun _ r => r.1) ra (fun r => r.2 rfl)
    have vb := one (A := fun i => R i ∧ i ≠ a) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le l hi))
      ⟨⟨dv,vc,vd⟩,fun eq => F.loopless a (eq ▸ e)⟩ ⟨rb,Ne.symm ab⟩
    exact vb ▸ e
  have single (x) (r : R x) : into F M x = 1 := by
    by_cases big : 2 ≤ into F M x
    · have too : (count R : Int) + count (fun i => i = x) ≤ mass F D M := by
        unfold mass
        rw [← indicator,← indicator,← total_add]
        apply total_le
        intro i
        by_cases eq : i = x
        · subst i
          simp only [keep,if_pos r,if_pos r.1,if_true]
          omega
        by_cases ri : R i
        · simp only [keep,if_pos ri,if_neg eq,if_pos ri.1,Int.add_zero]
          exact Int.ofNat_le.mpr (pos i ri)
        · simp only [keep,if_neg ri,if_neg eq]
          split <;> omega
      rw [count_singleton] at too
      omega
    have := pos x r
    omega
  exact ⟨a,b,c,d,ra.1,rb.1,kc.1,kd.1,adj,cd,ra.2.1,ra.2.2,rb.2.1,rb.2.2,
    single a ra,single b rb,kc.2,kd.2⟩

end NineData
end Erdos151.Order67.LocalHall
