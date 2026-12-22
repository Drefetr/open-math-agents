import order67_lean.private41.Charge
import order67_lean.private41.Ramsey

/-! Group costs when the group has h = 13−d members. Discard positions
which see at least two of its members. A position missed by the group
then constrains all the remaining neighbour sets simultaneously. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {F : Host} {A W : Set67} {D : V → Set67}

/-- Each position discarded from W consumes at least one unit of charge. -/
theorem keep_single_cost (F : Host) (W B : Set67) :
    (count W : Int) ≤ (count (fun y => W y ∧ into F B y ≤ 1) : Int) + cost F W B := by
  unfold cost over
  rw [← indicator, ← indicator, ← total_add]
  apply total_le
  intro y
  by_cases hy : W y <;> simp [keep,hy]
  split <;> omega

/-- At level h, a group of h members leaves at most 2h+1 positions
that are hit at most once. This also covers h=4 and h=5. -/
theorem nearFullCost (f : Family F A W D) (x : V) (ax : A x)
    (t : count A + count (D x) = 13) :
    (count W : Int) ≤ 2 * (count (D x) : Int) + 1 + cost F W (D x) := by
  classical
  let B := D x
  let U := fun y => W y ∧ into F B y ≤ 1
  let L := (List.finRange 67).filter fun p => decide (B p)
  have mem (p) : p ∈ L ↔ B p := by simp [L]
  have len : L.length = count B := by simp [L,count]
  have pay : (count W : Int) ≤ (count U : Int) + cost F W B := keep_single_cost F W B
  change count A + count B = 13 at t
  change (count W : Int) ≤ 2 * (count B : Int) + 1 + cost F W B
  by_cases small : count U ≤ 2 * count B + 1
  · omega
  have combined (H S : Set67) (sub : ∀ p, H p → B p) (inc : ∀ y, S y → U y)
      (ind : Independent F S) (sep : ∀ p y, H p → S y → ¬ F.adj p y) :
      count H + count S ≤ count B + 1 := by
    let C := fun y => H y ∨ S y
    have safe : Independent F C := by
      rintro i j (hi|hi) (hj|hj)
      · exact f.ind x ax i j (sub i hi) (sub j hj)
      · exact sep i j hi hj
      · exact fun e => sep j i hj hi (F.symm e)
      · exact ind i j hi hj
    have low := count_disjoint_le (S := H) (T := S) (U := C)
      (fun _ h => .inl h) (fun _ h => .inr h)
      (fun y h s => f.dis x y ax (sub y h) (inc y s).1)
    have high := f.bound (fun p => p = x) (fun _ e => e.symm ▸ ax) C
      (fun y h => h.elim (fun u => .inr ⟨x,rfl,sub y u⟩) (fun s => .inl (inc y s).1)) safe
    rw [count_singleton] at high
    omega
  have two (p : V) (S : Set67) (inc : ∀ y, S y → U y) (ind : Independent F S)
      (single : ∀ q y, B q → S y → F.adj q y → q = p) : count S ≤ 2 := by
    let H := fun q => B q ∧ q ≠ p
    have cover := count_cover_le (U := B) (S := H) (T := fun q => q = p)
      (fun q h => (Classical.em (q = p)).symm.imp_left fun n => ⟨h,n⟩)
    rw [count_singleton] at cover
    have high := combined H S (fun _ h => h.1) inc ind
      (fun q y h s e => h.2 (single q y h.1 s e))
    omega
  have unique (p q y) (bp : B p) (bq : B q) (u : U y)
      (py : F.adj p y) (qy : F.adj q y) : q = p :=
    one (A := fun z => B z ∧ F.adj y z) u.2 ⟨bq,F.symm qy⟩ ⟨bp,F.symm py⟩
  have miss : ∃ r, U r ∧ ∀ p, B p → ¬ F.adj p r := by
    apply Classical.byContradiction
    intro no
    have cover : ∀ y, U y → ∃ p ∈ L, U y ∧ F.adj p y := by
      intro y u
      apply Classical.byContradiction
      intro none
      exact no ⟨y,u,fun p b e => none ⟨p,(mem p).mpr b,u,e⟩⟩
    have bound := count_covered L (fun p y => U y ∧ F.adj p y) 2 cover
      (fun p h => two p _ (fun _ s => s.1)
        (fun i j a b e => f.tf p i j ⟨a.2,e,F.symm b.2⟩)
        (fun q y b s => unique p q y ((mem p).mp h) b s.1 s.2))
    rw [len] at bound
    omega
  obtain ⟨r,ur,miss⟩ := miss
  let T := fun y => U y ∧ y ≠ r ∧ ¬ F.adj r y
  have cover : ∀ y, T y → ∃ p ∈ L, T y ∧ F.adj p y := by
    intro y hy
    apply Classical.byContradiction
    intro none
    let S := fun z => z = r ∨ z = y
    have high := combined B S (fun _ h => h)
      (fun _ h => h.elim (fun e => e.symm ▸ ur) (fun e => e.symm ▸ hy.1))
      (by
        rintro i j (rfl|rfl) (rfl|rfl)
        · exact F.loopless _
        · exact hy.2.2
        · exact fun e => hy.2.2 (F.symm e)
        · exact F.loopless _)
      (fun p _ b h e => h.elim (fun eq => miss p b (eq ▸ e))
        (fun eq => none ⟨p,(mem p).mpr b,hy,eq ▸ e⟩))
    have low := count_disjoint_le (U := S) (S := fun z => z = r) (T := fun z => z = y)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun _ a b => hy.2.1 (b.symm.trans a))
    rw [count_singleton,count_singleton] at low
    omega
  have narrow (p) (h : p ∈ L) : count (fun y => T y ∧ F.adj p y) ≤ 1 := by
    let M := fun y => T y ∧ F.adj p y
    let S := fun y => y = r ∨ M y
    have high := two p S
      (fun _ a => a.elim (fun e => e.symm ▸ ur) (fun m => m.1.1))
      (by
        rintro i j (rfl|a) (rfl|b)
        · exact F.loopless _
        · exact b.1.2.2
        · exact fun e => a.1.2.2 (F.symm e)
        · exact fun e => f.tf p i j ⟨a.2,e,F.symm b.2⟩)
      (fun q y b s e => s.elim (fun eq => (miss q b (eq ▸ e)).elim)
        (fun m => unique p q y ((mem p).mp h) b m.1.1 m.2 e))
    have low := count_disjoint_le (U := S) (S := fun y => y = r) (T := M)
      (fun _ a => .inl a) (fun _ a => .inr a) (fun _ a m => m.1.2.1 a)
    rw [count_singleton] at low
    change count M ≤ 1
    omega
  have rest := count_covered L (fun p y => T y ∧ F.adj p y) 1 cover narrow
  rw [len] at rest
  let N := fun y => W y ∧ F.adj r y
  have deg := f.base N (fun _ a => a.1)
    (fun i j a b e => f.tf r i j ⟨a.2,e,F.symm b.2⟩)
  let R := fun y => U y ∧ y ≠ r
  have cut1 := count_cover_le (U := U) (S := fun y => y = r) (T := R)
    (fun y u => (Classical.em (y = r)).imp_right fun n => ⟨u,n⟩)
  rw [count_singleton] at cut1
  have cut2 := count_cover_le (U := R) (S := N) (T := T)
    (fun y a => (Classical.em (F.adj r y)).imp (fun e => ⟨a.1.1,e⟩) (fun m => ⟨a.1,a.2,m⟩))
  omega

theorem tripleCost (f : Family F A W D) (a : count A = 10) (z : count W = 8)
    (x : V) (ax : A x) (t : count (D x) = 3) : 1 ≤ cost F W (D x) := by
  have := nearFullCost f x ax (by omega)
  omega

/-- A missed position may be spent as a new anchor in the one-group
problem, retaining every old anchor index. -/
theorem missRestrict (f : Family F A W D) (x : V) (a : A x)
    {r : V} (u : W r) (miss : ∀ p, D x p → ¬ F.adj p r) :
    ∃ A' : Set67, A' x ∧ count A' = count A + 1 ∧
      Family F A' (remote F W r) (fun p y => p = x ∧ D x y) := by
  have spare : ∃ p, ¬ A p := by
    apply Classical.byContradiction
    intro no
    have h := count_mono (S := fun _ => True) (T := A)
      (fun p _ => Classical.byContradiction fun n => no ⟨p,n⟩)
    rw [count_all] at h
    have := f.size x a
    omega
  obtain ⟨p,np⟩ := spare
  let A' := fun i => A i ∨ i = p
  have n : count A' = count A + 1 := by
    have lo := count_lt (S := A) (T := A') (fun _ h => .inl h) (v := p) (.inr rfl) np
    have hi := count_cover_le (U := A') (S := A) (T := fun i => i = p) (fun _ h => h)
    rw [count_singleton] at hi
    omega
  refine ⟨A',.inl a,n,f.tf,fun _ y _ h t => f.dis x y a h.2 t.1,
    fun _ _ _ _ _ h k => h.1.trans k.1.symm,
    fun _ _ i j h k => f.ind x a i j h.2 k.2,
    fun _ _ => Nat.le_trans (count_mono fun _ h => h.2) (f.small x a),?_⟩
  intro I _ S inc ind
  let J := fun i => I i ∧ i = x
  have le := count_mono (S := J) (T := I) (fun _ h => h.1)
  have sub (i) (s : S i) : zone W J D i ∧ i ≠ r ∧ ¬ F.adj i r := by
    rcases inc i s with h|⟨b,t,eq,d⟩
    · exact ⟨.inl h.1,h.2.1,fun e => h.2.2 (F.symm e)⟩
    · subst b
      exact ⟨.inr ⟨x,⟨t,rfl⟩,d⟩,fun eq => f.dis x i a d (eq.symm ▸ u),miss i d⟩
  let T := fun i => S i ∨ i = r
  have free : Independent F T := by
    rintro i j (h|rfl) (k|rfl)
    · exact ind i j h k
    · exact (sub i h).2.2
    · exact fun e => (sub j k).2.2 (F.symm e)
    · exact F.loopless _
  have high := f.bound J (fun _ h => h.2.symm ▸ a) T
    (fun i h => h.elim (fun s => (sub i s).1) (fun e => .inl (e.symm ▸ u))) free
  have low := count_lt (S := S) (T := T) (fun _ h => .inl h) (v := r) (.inr rfl)
    (fun s => (sub r s).2.1 rfl)
  omega

/-- A group of h−1 members leaves at most 3h positions hit at most once.
In particular at (8,17) a group of four costs at least two. -/
theorem belowCost (f : Family F A W D) (x : V) (ax : A x)
    (t : count A + count (D x) = 12) :
    (count W : Int) ≤ 3 * (count (D x) : Int) + 3 + cost F W (D x) := by
  classical
  let U := fun y => W y ∧ into F (D x) y ≤ 1
  let L := (List.finRange 67).filter fun p => decide (D x p)
  have mem (p) : p ∈ L ↔ D x p := by simp [L]
  have len : L.length = count (D x) := by simp [L,count]
  have pay : (count W : Int) ≤ (count U : Int) + cost F W (D x) := keep_single_cost F W (D x)
  by_cases small : count U ≤ 3 * count (D x)
  · omega
  let M := fun p y => U y ∧ F.adj p y
  have three (p) (hp : p ∈ L) : count (M p) ≤ 3 := by
    let H := fun q => D x q ∧ q ≠ p
    let C := fun y => H y ∨ M p y
    have sep (q y) (h : H q) (s : M p y) (e : F.adj q y) : False :=
      h.2 (one (A := fun i => D x i ∧ F.adj y i) s.1.2
        ⟨h.1,F.symm e⟩ ⟨(mem p).mp hp,F.symm s.2⟩)
    have free : Independent F C := by
      rintro i j (hi|hi) (hj|hj)
      · exact f.ind x ax i j hi.1 hj.1
      · exact sep i j hi hj
      · exact fun e => sep j i hj hi (F.symm e)
      · exact fun e => f.tf p i j ⟨hi.2,e,F.symm hj.2⟩
    have low := count_disjoint_le (S := H) (T := M p) (U := C)
      (fun _ h => .inl h) (fun _ h => .inr h)
      (fun y h s => f.dis x y ax h.1 s.1.1)
    have high := f.bound (fun p => p = x) (fun _ e => e.symm ▸ ax) C
      (fun _ h => h.elim (fun u => .inr ⟨x,rfl,u.1⟩) (fun s => .inl s.1.1)) free
    have cover := count_cover_le (U := D x) (S := H) (T := fun q => q = p)
      (fun q h => (Classical.em (q = p)).symm.imp_left fun n => ⟨h,n⟩)
    rw [count_singleton] at cover high
    omega
  have miss : ∃ r, W r ∧ ∀ p, D x p → ¬ F.adj p r := by
    apply Classical.byContradiction
    intro no
    have cover : ∀ y, U y → ∃ p ∈ L, M p y := by
      intro y u
      apply Classical.byContradiction
      intro none
      exact no ⟨y,u.1,fun p b e => none ⟨p,(mem p).mpr b,u,e⟩⟩
    have bound := count_covered L M 3 cover three
    rw [len] at bound
    omega
  obtain ⟨r,u,m⟩ := miss
  obtain ⟨A',a',n',f'⟩ := missRestrict f x ax u m
  have eq : (fun y => x = x ∧ D x y) = D x := funext fun _ => propext ⟨And.right,fun h => ⟨rfl,h⟩⟩
  have bound := nearFullCost f' x a' (by rw [eq]; omega)
  rw [eq] at bound
  have deg : count A + into F W r ≤ 13 := f.base (fun y => W y ∧ F.adj r y)
    (fun _ h => h.1) (fun i j a b e => f.tf r i j ⟨a.2,e,F.symm b.2⟩)
  have lower : cost F (remote F W r) (D x) ≤ cost F W (D x) := by
    unfold cost over
    apply total_le
    intro y
    by_cases h : W y <;> simp [keep,remote,h]
    split <;> omega
  have := remote_count F u
  omega

end Erdos151.Order67.Private41
