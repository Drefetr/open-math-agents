import order67_lean.master.HeavyLoss38
import order67_lean.master.IsolatedLink29

/-! Pick a critical failure at each heavy start. Each cover set
contains the absent neighbours of the centre for that failure.
Their union is closed under link adjacency, hence is the entire link. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41 PathRank
open Price20 (heavy)
open scoped Classical
variable {Q : Host} {x : V} {T : V → Set67}

structure Cover (Q : Host) (x : V) (T : V → Set67) : Prop where
  sub : ∀ v i, T v i → heavy Q x v ∧ Q.adj x i
  start : ∀ v, heavy Q x v → T v v
  move : ∀ v i j, T v i → Q.adj x j → Q.adj i j → degree Q j = 8 → T v j
  cap : ∀ v, heavy Q x v → count (T v) + 8 ≤ degree Q x

theorem make_cover (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (top : ∀ y, degree Q y ≤ 12) (d : 10 ≤ degree Q x)
    (few : count (heavy Q x) ≤ 4)
    (small : excess Q x ≤ (count (heavy Q x):Int) + 1) : ∃ T, Cover Q x T := by
  have pick (v : V) : ∃ H, heavy Q x v → Sub H (minus Q v) ∧
      Failure.Critical H (prescribed Q x v) ∧ support H x := by
    by_cases hv : heavy Q x v
    · by_contra no
      apply no_closed a k m M d hv.1 (top v) _ (no_three k m hv few small)
      exact fun H sub p sx => no ⟨H,fun _ => ⟨sub,p,sx⟩⟩
    exact ⟨Q,fun t => (hv t).elim⟩
  let H (v) := Classical.choose (pick v)
  have spec (v) (h : heavy Q x v) : Sub (H v) (minus Q v) ∧
      Failure.Critical (H v) (prescribed Q x v) ∧ support (H v) x :=
    Classical.choose_spec (pick v) h
  let T := fun v i => heavy Q x v ∧ gone Q (H v) x i
  refine ⟨T,fun _ _ h => ⟨h.1,h.2.1⟩,
    fun _ hv => ⟨hv,initial hv.1 (spec _ hv).1⟩,?_,?_⟩
  · intro v i j h xj ij dj
    obtain ⟨s,p,_⟩ := spec v h.1
    exact ⟨h.1,light_loss s p h.2 xj ij dj⟩
  intro v hv
  obtain ⟨s,p,sx⟩ := spec v hv
  have := p.eight (show Failure.free (H v) (prescribed Q x v) x from ⟨sx,fun t => t.2.1 rfl⟩)
  have := size_loss s x
  have : count (T v) ≤ count (gone Q (H v) x) := count_mono fun _ h => h.2
  omega

theorem Cover.all (p : Cover Q x T) (k : K4Free Q) (m : Minimal Q)
    (top : degree Q x ≤ 12) (pos : 0 < count (heavy Q x)) :
    ∀ i, Q.adj x i → ∃ v, T v i := by
  let A := fun i => ∃ v, T v i
  let B := fun i => Q.adj x i ∧ ¬ A i
  have sub (i) (h : A i) : Q.adj x i := by
    obtain ⟨v,e⟩ := h
    exact (p.sub v i e).2
  have closed (i j) (hi : A i) (xj : Q.adj x j) (ij : Q.adj i j) : A j := by
    by_cases hj : degree Q j = 8
    · obtain ⟨v,h⟩ := hi
      exact ⟨v,p.move _ _ _ h xj ij hj⟩
    exact ⟨j,p.start j ⟨xj,hj⟩⟩
  obtain ⟨v,hv⟩ := Weighted27.Ramsey.member pos
  have large : 8 ≤ count A := by
    by_contra small
    exact Thirteen.isolated_link k m sub closed (by omega) v ⟨v,p.start v hv⟩
  have budget : count B + count A ≤ degree Q x :=
    count_disjoint_le (fun _ h => h.1) sub (fun _ h => h.2)
  intro i xi
  by_contra no
  apply Thirteen.isolated_link (S := B) (x := x) k m (fun _ h => h.1) _ (by omega) i ⟨xi,no⟩
  exact fun u t h xt ut => ⟨xt,fun q => h.2 (closed _ _ q h.1 (Q.symm ut))⟩

theorem Cover.counts (p : Cover Q x T) (k : K4Free Q) (m : Minimal Q)
    (top : degree Q x ≤ 12) (pos : 0 < count (heavy Q x)) :
    (degree Q x:Int) ≤ (count (heavy Q x):Int) * ((degree Q x:Int)-8) ∧
    ((count (heavy Q x):Int)*((degree Q x:Int)-8) ≤ degree Q x →
      ∀ v w i, T v i → T w i → v = w) := by
  have upper : total (fun i => total fun v => keep (T v i) 1) ≤
      (count (heavy Q x):Int) * ((degree Q x:Int)-8) := by
    rw [transpose (fun i v => keep (T v i) 1),← total_keep]
    apply total_le
    intro v
    rw [indicator]
    by_cases h : heavy Q x v
    · rw [keep,if_pos h]
      have := p.cap v h
      omega
    rw [keep,if_neg h,count_empty (fun i q => h (p.sub v i q).1)]
    omega
  have one (i) : keep (Q.adj x i) 1 ≤ total (fun v => keep (T v i) 1) := by
    rw [indicator]
    by_cases h : Q.adj x i
    · obtain ⟨v,t⟩ := p.all k m top pos i h
      have lo : count (fun u => u = v) ≤ count (fun u => T u i) :=
        count_mono fun _ e => e.symm ▸ t
      rw [count_singleton] at lo
      rw [keep,if_pos h]
      exact Int.ofNat_le.mpr lo
    rw [keep,if_neg h]
    omega
  constructor
  · have lo := total_le one
    rw [indicator] at lo
    exact Int.le_trans lo upper
  intro lim v w i vi wi
  by_contra ne
  have lo : (degree Q x:Int) + count (fun j => j = i) ≤
      total (fun j => total fun u => keep (T u j) 1) := by
    unfold degree
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro j
    by_cases e : j = i
    · subst j
      have two : count (fun u => u = v) < count (fun u => T u i) :=
        count_lt (fun _ q => q.symm ▸ vi) wi (Ne.symm ne)
      rw [count_singleton] at two
      rw [indicator,keep,if_pos (p.sub v i vi).2,keep,if_pos rfl]
      exact Int.ofNat_le.mpr (show 2 ≤ count (fun u => T u i) from two)
    simpa [keep,e] using one j
  rw [count_singleton] at lo
  omega
end Erdos151.Order67.Master.LargeStar
