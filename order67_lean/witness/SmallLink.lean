import order67_lean.witness.Basic
import order67_lean.reduction.Finite

/-! A triangle-free graph on at most seven vertices has a cut missing at most
one edge. Work inside a predicate S, so no bijections or padding are needed. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction
open scoped Classical

variable {n : Nat} {G : Graph (Fin n)} {S A R : Fin n → Prop}

def TriangleFreeOn (G : Graph (Fin n)) (S : Fin n → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → ¬ Tri G x y z

private def Independent (G : Graph (Fin n)) (A : Fin n → Prop) : Prop :=
  ∀ ⦃x y⦄, A x → A y → ¬ G.adj x y

private theorem extend_independent (sub : ∀ x, A x → S x) (ind : Independent G A) :
    ∃ B, (∀ x, A x → B x) ∧ (∀ x, B x → S x) ∧ Independent G B ∧
      ∀ x, S x → ¬ B x → ∃ y, B y ∧ G.adj y x := by
  let P (B : Fin n → Prop) :=
    (∀ x, A x → B x) ∧ (∀ x, B x → S x) ∧ Independent G B
  obtain ⟨B,⟨ab,bs,ib⟩,least⟩ := minimise (fun B => count (fun x => ¬ B x)) P A
    ⟨fun _ h => h,sub,ind⟩
  refine ⟨B,ab,bs,ib,?_⟩
  intro x sx bx
  apply Classical.byContradiction
  intro none
  let C := fun y => y = x ∨ B y
  apply least C
  · refine ⟨fun y h => Or.inr (ab y h),?_,?_⟩
    · rintro y (rfl|h)
      · exact sx
      · exact bs y h
    · rintro i j (rfl|hi) (rfl|hj) e
      · exact G.loopless _ e
      · exact none ⟨j,hj,G.symm e⟩
      · exact none ⟨i,hi,e⟩
      · exact ib hi hj e
  · exact count_lt (fun _ h b => h (Or.inr b)) bx (fun h => h (Or.inl rfl))

private theorem adj_ne {x y : Fin n} (e : G.adj x y) : x ≠ y :=
  fun eq => G.loopless _ (eq ▸ e)

/-- Three distinct members exhaust a set of size at most three. -/
private theorem three {x y z : Fin n} (hx : R x) (hy : R y) (hz : R z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    3 ≤ count R ∧ (count R ≤ 3 → ∀ t, R t → t = x ∨ t = y ∨ t = z) := by
  let B := fun t => t = x ∨ t = y
  let C := fun t => B t ∨ t = z
  have ab : count (fun t => t = x) < count B :=
    count_lt (fun _ h => Or.inl h) (Or.inr rfl : B y) (Ne.symm xy)
  rw [count_singleton] at ab
  have bc : count B < count C :=
    count_lt (fun _ h => Or.inl h) (Or.inr rfl : C z)
      (fun h => h.elim (Ne.symm xz) (Ne.symm yz))
  have sub : ∀ t, C t → R t := by
    rintro t ((rfl|rfl)|rfl) <;> assumption
  have cr := count_mono sub
  refine ⟨by omega,?_⟩
  intro small t ht
  apply Classical.byContradiction
  intro miss
  have lt := count_lt sub ht (fun h => miss (or_assoc.mp h))
  omega

/-- Two different internal edges on at most three vertices share a centre. -/
private theorem path_of_no_split (bad : ¬ Split G S) (small : count R ≤ 3)
    (b : Fin n → Bool)
    (loc : ∀ ⦃x y⦄, S x → S y → G.adj x y → b x = b y → R x ∧ R y) :
    ∃ x y z, R x ∧ R y ∧ R z ∧ G.adj y x ∧ G.adj y z ∧ x ≠ z := by
  apply Classical.byContradiction
  intro no
  have uniq {x y z} (hx : R x) (hy : R y) (hz : R z)
      (yx : G.adj y x) (yz : G.adj y z) : x = z :=
    Classical.byContradiction (fun ne => no ⟨x,y,z,hx,hy,hz,yx,yz,ne⟩)
  apply bad
  refine ⟨b,?_⟩
  intro x y z w sx sy xy a sz sw zw d
  obtain ⟨hx,hy⟩ := loc sx sy xy a
  obtain ⟨hz,hw⟩ := loc sz sw zw d
  by_cases xz : x = z
  · subst z
    exact Or.inl ⟨rfl,uniq hy hx hw xy zw⟩
  by_cases yz : y = z
  · subst z
    exact Or.inr ⟨uniq hx hy hw (G.symm xy) zw,rfl⟩
  rcases (three hx hy hz (adj_ne xy) xz yz).2 small w hw with rfl|rfl|rfl
  · exact Or.inr ⟨rfl,uniq hy hx hz xy (G.symm zw)⟩
  · exact Or.inl ⟨uniq hx hy hz (G.symm xy) (G.symm zw),rfl⟩
  · exact (G.loopless _ zw).elim

/-- Move the middle y of the two-edge path to the independent side A.
Its two neighbours x,z outside A leave room for at most one inside A. -/
private theorem move_middle (tf : TriangleFreeOn G S)
    (sa : ∀ t, A t → S t) (ind : Independent G A)
    (sr : ∀ t, R t → S t ∧ ¬ A t) (small : count R ≤ 3)
    (loc : ∀ ⦃u v⦄, S u → S v → G.adj u v → ¬ A u → ¬ A v → R u ∧ R v)
    {x y z} (hx : R x) (hy : R y) (hz : R z)
    (yx : G.adj y x) (yz : G.adj y z) (xz : x ≠ z)
    (cap : count (fun t => S t ∧ G.adj y t) ≤ 3) : Split G S := by
  have allR := (three hx hy hz (Ne.symm (adj_ne yx)) xz (adj_ne yz)).2 small
  have nonedge : ¬ G.adj x z := fun e =>
    tf y x z (sr y hy).1 (sr x hx).1 (sr z hz).1 ⟨yx,e,G.symm yz⟩
  have unique {u v} (au : A u) (av : A v) (yu : G.adj y u) (yv : G.adj y v) : u = v := by
    let N := fun t => S t ∧ G.adj y t
    have xu : x ≠ u := fun e => (sr x hx).2 (e.symm ▸ au)
    have zu : z ≠ u := fun e => (sr z hz).2 (e.symm ▸ au)
    have h := (three (R := N) ⟨(sr x hx).1,yx⟩ ⟨(sr z hz).1,yz⟩ ⟨sa u au,yu⟩
      xz xu zu).2 cap v ⟨sa v av,yv⟩
    rcases h with rfl | rfl | e
    · exact ((sr _ hx).2 av).elim
    · exact ((sr _ hz).2 av).elim
    · exact e.symm
  let b := fun t => decide (t = y ∨ A t)
  have arm {u v} (su : S u) (sv : S v) (e : G.adj u v) (eq : b u = b v) :
      (u = y ∧ A v) ∨ (v = y ∧ A u) := by
    have same : (u = y ∨ A u) ↔ (v = y ∨ A v) := decide_eq_decide.mp eq
    by_cases uy : u = y
    · exact Or.inl ⟨uy,(same.mp (.inl uy)).resolve_left
        (fun vy => adj_ne e (uy.trans vy.symm))⟩
    by_cases vy : v = y
    · exact Or.inr ⟨vy,(same.mpr (.inl vy)).resolve_left uy⟩
    have na : ¬ A u := fun au => ind au ((same.mp (.inr au)).resolve_left vy) e
    have nb : ¬ A v := fun av => na ((same.mpr (.inr av)).resolve_left uy)
    obtain ⟨ru,rv⟩ := loc su sv e na nb
    have ends {t} (rt : R t) (ne : t ≠ y) : t = x ∨ t = z :=
      (allR t rt).imp_right (fun h => h.resolve_left ne)
    rcases ends ru uy with rfl|rfl <;> rcases ends rv vy with rfl|rfl
    · exact (G.loopless _ e).elim
    · exact (nonedge e).elim
    · exact (nonedge (G.symm e)).elim
    · exact (G.loopless _ e).elim
  refine ⟨b,?_⟩
  intro i j k l si sj ij a sk sl kl d
  rcases arm si sj ij a with ⟨rfl,aj⟩|⟨rfl,ai⟩ <;>
    rcases arm sk sl kl d with ⟨rfl,al⟩|⟨rfl,ak⟩
  · exact Or.inl ⟨rfl,unique aj al ij kl⟩
  · exact Or.inr ⟨rfl,unique aj ak ij (G.symm kl)⟩
  · exact Or.inr ⟨unique ai al (G.symm ij) kl,rfl⟩
  · exact Or.inl ⟨unique ai ak (G.symm ij) (G.symm kl),rfl⟩

/-- Take a maximum-degree pivot v and extend its independent neighbourhood
to a maximal independent A in S. If A has at most two vertices, the maximum
degree is at most two. Since A dominates its complement B in S, we then
have |B| ≤ 2|A| ≤ 4. Otherwise |B| ≤ 7 − 3 directly. The pivot is isolated
in B, so all internal edges lie on the remaining at most three vertices. -/
theorem split_of_le_seven (tf : TriangleFreeOn G S) (seven : count S ≤ 7) :
    Split G S := by
  by_cases edge : ∃ i j, S i ∧ S j ∧ G.adj i j
  case neg =>
    exact ⟨fun _ => false,fun i j _ _ si sj ij => (edge ⟨i,j,si,sj,ij⟩).elim⟩
  obtain ⟨i,j,si,sj,ij⟩ := edge
  let N := fun v x => S x ∧ G.adj v x
  obtain ⟨v,sv,maximal⟩ := minimise (fun t => n - count (N t)) S i si
  have maxdeg (t) (st : S t) : count (N t) ≤ count (N v) := by
    have bound := count_mono (S := N t) (T := fun _ => True) (fun _ _ => trivial)
    rw [count_all] at bound
    have h := maximal t st
    omega
  have independent : Independent G (N v) :=
    fun x y hx hy xy => tf v x y sv hx.1 hy.1 ⟨hx.2,xy,G.symm hy.2⟩
  obtain ⟨A,na,sa,ind,dom⟩ := extend_independent (S := S) (fun _ h => h.1) independent
  let B := fun t => S t ∧ ¬ A t
  have vb : B v := by
    refine ⟨sv,?_⟩
    intro av
    have zero := count_empty (S := N v) (fun x hx => ind av (na x hx) hx.2)
    have pos := count_mono (S := fun t => t = j) (T := N i)
      (fun t e => e.symm ▸ (show N i j from ⟨sj,ij⟩))
    rw [count_singleton] at pos
    have := maxdeg i si
    omega
  have sum := count_disjoint_le (S := A) (T := B) (U := S) sa
    (fun _ h => h.1) (fun _ a b => b.2 a)
  have bound (t) (st : S t) : count (N t) ≤ count A :=
    Nat.le_trans (maxdeg t st) (count_mono na)
  have four : count B ≤ 4 := by
    by_cases big : 3 ≤ count A
    · omega
    let L := (List.finRange n).filter fun x => decide (A x)
    have mem (x) : x ∈ L ↔ A x := by simp [L]
    have cover := count_covered (S := B) L N 2 (by
      intro x hx
      obtain ⟨y,ay,yx⟩ := dom x hx.1 hx.2
      exact ⟨y,(mem y).mpr ay,hx.1,yx⟩) (by
      intro y hy
      have := bound y (sa y ((mem y).mp hy))
      omega)
    change count B ≤ 2 * count A at cover
    omega
  let R := fun t => B t ∧ t ≠ v
  have rlt : count R < count B :=
    count_lt (fun _ h => h.1) vb (fun h => h.2 rfl)
  have small : count R ≤ 3 := by omega
  have loc : ∀ ⦃x y⦄, S x → S y → G.adj x y → ¬ A x → ¬ A y → R x ∧ R y := by
    intro x y sx sy xy ax ay
    refine ⟨⟨⟨sx,ax⟩,?_⟩,⟨⟨sy,ay⟩,?_⟩⟩
    · rintro rfl
      exact ay (na y ⟨sy,xy⟩)
    · rintro rfl
      exact ax (na x ⟨sx,G.symm xy⟩)
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,z,hx,hy,hz,yx,yz,xz⟩ :=
    path_of_no_split bad small (fun t => decide (A t)) (by
      intro x y sx sy xy eq
      have iff : A x ↔ A y := decide_eq_decide.mp eq
      exact loc sx sy xy (fun ax => ind ax (iff.mp ax) xy) (fun ay => ind (iff.mpr ay) ay xy))
  have size := (three hx hy hz (Ne.symm (adj_ne yx)) xz (adj_ne yz)).1
  have d := bound y hy.1.1
  exact bad (move_middle tf sa ind (fun _ h => h.1) small loc hx hy hz yx yz xz
    (show count (N y) ≤ 3 by omega))

end Erdos151.Order67.WitnessCore
