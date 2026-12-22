/-
Mathematical argument informed by Order67RamseyThreeSix.lean, adapted from
Mayank Kejriwal, Small Ramsey numbers in Lean (2026).
https://github.com/mayankkejriwal/small-ramsey-lean/blob/8b95565298eb8dc503310ae7ba4ee92bc1373f85/SmallRamsey/RamseyR36.lean
The original source carries the following notice.

MIT License

Copyright (c) 2026 Mayank Kejriwal

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import order67_lean.hall27.Floors

/-! The base at eight anchors has independence number at most five.
The neighbour and non-neighbour argument follows the strategy of
Order67RamseyThreeSix.lean. Here the graph stays on the ambient labels.
Across any edge, the two sets of other neighbours induce a matching.
A missing match gives an independent transversal for the last step. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
namespace Eight

variable {F : Host} {W A B : Set67} {v u b a : V}

def far (F : Host) (W : Set67) (v : V) : Set67 :=
  fun y => W y ∧ y ≠ v ∧ ¬ F.adj v y

def side (F : Host) (W : Set67) (u v : V) : Set67 :=
  fun y => L F W u y ∧ y ≠ v

theorem far_alpha {r : Nat} (h : SmallAlpha F W (r+1)) (wv : W v) :
    SmallAlpha F (far F W v) r := by
  intro U sub ind
  have cap := h (fun y => y = v ∨ U y)
    (fun y e => e.elim (fun eq => eq.symm ▸ wv) (fun a => (sub y a).1))
    (by
      rintro i j (rfl|i') (rfl|j')
      · exact F.loopless _
      · exact (sub j j').2.2
      · exact fun e => (sub i i').2.2 (F.symm e)
      · exact ind i j i' j')
  have step := count_lt (S := U) (T := fun y => y = v ∨ U y) (v := v)
    (fun _ e => .inr e) (.inl rfl) (fun e => (sub v e).2.1 rfl)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le step cap)

theorem far_cover (F : Host) (W : Set67) (v : V) :
    count W ≤ 1 + into F W v + count (far F W v) := by
  have first := count_cover_le (U := W) (S := fun i => i = v)
    (T := fun i => L F W v i ∨ far F W v i) (fun i hi =>
      (Classical.em (i = v)).imp_right fun ne =>
        (Classical.em (F.adj v i)).imp (fun e => ⟨hi,e⟩) (fun e => ⟨hi,ne,e⟩))
  rw [count_singleton] at first
  have sec : count (fun i => L F W v i ∨ far F W v i) ≤
      into F W v + count (far F W v) := count_cover_le (fun _ e => e)
  omega

theorem far_neighbors (F : Host) (W : Set67) (v b : V) :
    into F (far F W v) b + into F (L F W v) b ≤ into F W b :=
  count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩) (fun _ t => ⟨t.1.1,t.2⟩)
    (fun _ t s => t.1.2.2 s.1.2)

theorem side_size (wv : W v) (e : F.adj u v) :
    count (side F W u v) + 1 = into F W u := by
  have l : count (side F W u v) < into F W u :=
    count_lt (v := v) (fun _ t => t.1) ⟨wv,e⟩ (fun t => t.2 rfl)
  have r : into F W u ≤ count (side F W u v) + count (fun y => y = v) := by
    apply count_cover_le
    exact fun y t => (Classical.em (y = v)).symm.imp_left (fun n => ⟨t,n⟩)
  rw [count_singleton] at r
  omega

theorem side_far (tf : ∀ i j k, ¬ Tri F i j k)
    (e : F.adj v u) (t : side F W u v b) : far F W v b :=
  ⟨t.1.1,t.2,fun h => tf v u b ⟨e,t.1.2,F.symm h⟩⟩

theorem side_ind (tf : ∀ i j k, ¬ Tri F i j k) :
    Independent F (side F W u v) :=
  fun i j p q e => tf u i j ⟨p.1.2,e,F.symm q.1.2⟩

theorem side_disjoint (tf : ∀ i j k, ¬ Tri F i j k)
    (e : F.adj v u) (t : side F W u v b) : ¬ side F W v u b :=
  fun q => (side_far tf e t).2.2 q.1.2

theorem union_cap {r : Nat} (h : SmallAlpha F W r)
    (subA : ∀ x, A x → W x) (subB : ∀ x, B x → W x)
    (dis : ∀ x, A x → ¬ B x)
    (ia : Independent F A) (ib : Independent F B)
    (no : ∀ i j, A i → B j → ¬ F.adj i j) :
    count A + count B ≤ r := by
  apply Nat.le_trans (count_disjoint_le (U := fun i => A i ∨ B i)
    (fun _ e => .inl e) (fun _ e => .inr e) dis)
  apply h _ (fun i e => e.elim (subA i) (subB i))
  rintro i j (p|p) (q|q)
  · exact ia i j p q
  · exact no i j p q
  · exact fun e => no j i q p (F.symm e)
  · exact ib i j p q

structure Test (F : Host) (W : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 5
  size : count W = 18

variable (h : Test F W)
include h

theorem ranges (wv : W v) : 4 ≤ into F W v ∧ into F W v ≤ 5 := by
  have := alpha_step (r := 4) (n := 13) h.tf (alpha_four h.tf) h.alpha v wv
  rw [h.size] at this
  omega

/-- The common-neighbour bound sharpens when v has degree four. -/
theorem common_upper (wv : W v) (bv : far F W v b) :
    into F (L F W v) b + 3 ≤ into F W v := by
  have first := far_cover F W v
  rw [h.size] at first
  have d := (ranges h bv.1).2
  have second := alpha_step (r := 3) (n := 8) h.tf (alpha_three h.tf)
    (far_alpha h.alpha wv) b bv
  have := far_neighbors F W v b
  omega

theorem across (wv : W v) (wu : W u) (e : F.adj v u) (t : side F W u v b) :
    into F (side F W v u) b + 4 ≤ into F W v := by
  have strict : into F (side F W v u) b < into F (L F W v) b :=
    count_lt (v := u) (fun _ p => ⟨p.1.1,p.2⟩) ⟨⟨wu,e⟩,F.symm t.1.2⟩
      (fun p => p.1.2 rfl)
  have := common_upper h wv (side_far h.tf e t)
  omega

theorem regular (wv : W v) : into F W v = 5 := by
  have d := ranges h wv
  by_cases four : into F W v = 4
  · have yes : ∃ u, L F W v u := by
      apply Classical.byContradiction
      intro n
      have z : into F W v = 0 := count_empty (fun i t => n ⟨i,t⟩)
      omega
    obtain ⟨u,wu,e⟩ := yes
    have free (i j) (p : side F W u v i) (q : side F W v u j) : ¬ F.adj i j := by
      intro edge
      have pos : 1 ≤ into F (side F W v u) i := by
        have l : count (fun t => t = j) ≤ into F (side F W v u) i :=
          count_mono (fun _ eq => eq.symm ▸ (show side F W v u j ∧ F.adj i j from ⟨q,edge⟩))
        rw [count_singleton] at l
        exact l
      have := across h wv wu e p
      omega
    have both := union_cap h.alpha (A := side F W u v) (B := side F W v u)
      (fun _ p => p.1.1) (fun _ q => q.1.1) (fun _ p => side_disjoint h.tf e p)
      (side_ind h.tf) (side_ind h.tf) free
    have := side_size wv (F.symm e)
    have := side_size wu e
    have := ranges h wu
    omega
  · omega

omit h in
theorem mass_lo {c : Int} (lo : ∀ x, A x → c ≤ (into F B x : Int)) :
    (count A : Int) * c ≤ mass F A B := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases a : A x
  · simpa [keep,a] using lo x a
  · simp [keep,a]

omit h in
theorem mass_hi {c : Int} (hi : ∀ x, A x → (into F B x : Int) ≤ c) :
    mass F A B ≤ (count A : Int) * c := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases a : A x
  · simpa [keep,a] using hi x a
  · simp [keep,a]

omit h in
theorem positive {x y : V} (ay : A y) (e : F.adj x y) : 1 ≤ into F A x := by
  have l : count (fun t => t = y) ≤ into F A x :=
    count_mono (fun _ eq => eq.symm ▸ (show A y ∧ F.adj x y from ⟨ay,e⟩))
  rw [count_singleton] at l
  exact l

theorem side_four (wv : W v) (wu : W u) (e : F.adj v u) :
    count (side F W v u) = 4 := by
  have := regular h wv
  have := side_size wu e
  omega

/-- Twenty edges reach twelve non-neighbours. They all receive a hit
because the five neighbours form a maximum independent set. -/
theorem private_exists (wv : W v) :
    ∃ u b, W u ∧ F.adj v u ∧ side F W u v b ∧ ∀ i, side F W v u i → ¬ F.adj b i := by
  have farSize := far_cover F W v
  rw [h.size,regular h wv] at farSize
  have upper : mass F (L F W v) (far F W v) ≤ (count (L F W v) : Int) * 4 := by
    apply mass_hi
    intro u p
    have le : into F (far F W v) u ≤ count (side F W u v) :=
      count_mono fun _ t => ⟨⟨t.1.1,t.2⟩,t.1.2.1⟩
    rw [side_four h p.1 wv (F.symm p.2)] at le
    omega
  rw [mass_symm,show count (L F W v) = 5 from regular h wv] at upper
  have single : ∃ b, far F W v b ∧ into F (L F W v) b ≤ 1 := by
    apply Classical.byContradiction
    intro no
    have lower : (count (far F W v) : Int) * 2 ≤ mass F (far F W v) (L F W v) := by
      apply mass_lo
      intro b p
      have : ¬ into F (L F W v) b ≤ 1 := fun le => no ⟨b,p,le⟩
      omega
    omega
  obtain ⟨b,p,le⟩ := single
  have meet : ∃ u, L F W v u ∧ F.adj b u := by
    apply Classical.byContradiction
    intro no
    have maxed := h.alpha (fun i => i = b ∨ L F W v i)
      (fun i t => t.elim (fun e => e.symm ▸ p.1) (fun l => l.1))
      (by
        rintro i j (rfl|a) (rfl|c)
        · exact F.loopless _
        · exact fun e => no ⟨j,c,e⟩
        · exact fun e => no ⟨i,a,F.symm e⟩
        · exact fun e => h.tf v i j ⟨a.2,e,F.symm c.2⟩)
    have step : count (L F W v) < 5 :=
      Nat.lt_of_lt_of_le (count_lt (v := b) (fun _ l => .inr l) (.inl rfl)
        (fun q => p.2.2 q.2)) maxed
    rw [show count (L F W v) = 5 from regular h wv] at step
    omega
  obtain ⟨u,q,e⟩ := meet
  exact ⟨u,b,q.1,q.2,⟨⟨p.1,F.symm e⟩,p.2.1⟩,fun _ t f =>
    t.2 (one (A := fun i => L F W v i ∧ F.adj b i) le ⟨t.1,f⟩ ⟨q,e⟩)⟩

omit h in
theorem erase_count (ay : A a) : count (fun i => A i ∧ i ≠ a) + 1 = count A := by
  have lo := count_lt (S := fun i => A i ∧ i ≠ a)
    (fun _ p => p.1) ay (fun p => p.2 rfl)
  have hi := count_cover_le (U := A) (S := fun i => A i ∧ i ≠ a)
    (T := fun i => i = a) (fun i t => (Classical.em (i = a)).symm.imp_left (fun n => ⟨t,n⟩))
  rw [count_singleton] at hi
  exact Nat.le_antisymm lo hi

theorem unmatched (wv : W v) (wu : W u) (e : F.adj v u)
    (sb : side F W u v b) (free : ∀ i, side F W v u i → ¬ F.adj b i) :
    ∃ a, side F W v u a ∧ ∀ j, side F W u v j → ¬ F.adj a j := by
  let R := fun i => side F W u v i ∧ i ≠ b
  have hi : mass F R (side F W v u) ≤ (count R : Int) * 1 := by
    apply mass_hi
    intro j p
    have := across h wv wu e p.1
    rw [regular h wv] at this
    omega
  have nr : count R + 1 = 4 := (erase_count sb).trans (side_four h wu wv (F.symm e))
  apply Classical.byContradiction
  intro no
  have lo : (count (side F W v u) : Int) * 1 ≤ mass F (side F W v u) R := by
    apply mass_lo
    intro a sa
    by_cases pos : 1 ≤ into F R a
    · omega
    · exact (no ⟨a,sa,fun j sj f => pos (positive (A := R)
        ⟨sj,fun eq => free a sa (F.symm (eq ▸ f))⟩ f)⟩).elim
  rw [mass_symm,side_four h wv wu e] at lo
  omega

/-- An unmatched pair is unique on each side, since the entire opposite
side is an independent four. -/
theorem partner (wv : W v) (wu : W u) (e : F.adj v u)
    (sa : side F W v u a) (free : ∀ j, side F W u v j → ¬ F.adj a j)
    (i : V) (si : side F W v u i) (ne : i ≠ a) :
    ∃ j, side F W u v j ∧ F.adj i j := by
  apply Classical.byContradiction
  intro no
  let P := fun x => x = a ∨ x = i
  have sub (x) (p : P x) : side F W v u x := p.elim (fun eq => eq.symm ▸ sa) (fun eq => eq.symm ▸ si)
  have c := union_cap h.alpha (A := P) (B := side F W u v)
    (fun x p => (sub x p).1.1) (fun _ p => p.1.1)
    (fun x p => side_disjoint h.tf (F.symm e) (sub x p))
    (fun x y p q => side_ind h.tf x y (sub x p) (sub y q)) (side_ind h.tf)
    (by
      rintro _ j (rfl|rfl) sj
      · exact free j sj
      · exact fun f => no ⟨j,sj,f⟩)
  rw [side_four h wu wv (F.symm e)] at c
  exact ne (one (A := P) (by omega) (.inr rfl) (.inl rfl))

/-- An outside vertex missing a must meet b. Otherwise take the side
at v, replacing every neighbour of d by its match. Together with b
this would be an independent five among the non-neighbours of d. -/
theorem dominate (wv : W v) (wu : W u) (e : F.adj v u)
    (sa : side F W v u a) (fa : ∀ j, side F W u v j → ¬ F.adj a j)
    (sb : side F W u v b) (fb : ∀ i, side F W v u i → ¬ F.adj b i)
    {d : V} (vd : far F W v d) (ud : ¬ F.adj u d) (ad : ¬ F.adj a d) : F.adj b d := by
  apply Classical.byContradiction
  intro bd
  let R := fun i => side F W v u i ∧ F.adj i d
  let K := fun i => side F W v u i ∧ ¬ F.adj i d
  let T := fun j => side F W u v j ∧ ∃ i, R i ∧ F.adj i j
  let J := fun j => j = b ∨ T j
  have jm (j) (q : J j) : side F W u v j := q.elim (fun e => e.symm ▸ sb) (fun t => t.1)
  have valid (j) (q : J j) : far F W d j := by
    refine ⟨(jm j q).1.1,fun eq => ud (eq ▸ (jm j q).1.2),?_⟩
    rcases q with rfl|⟨_,i,ri,ij⟩
    · exact fun t => bd (F.symm t)
    · exact fun t => h.tf i d j ⟨ri.2,t,F.symm ij⟩
  have atMost (j) (q : T j) : into F (side F W v u) j ≤ 1 := by
    have := across h wv wu e q.1
    rw [regular h wv] at this
    omega
  have independent (i j) (p : K i) (q : J j) : ¬ F.adj i j := by
    intro f
    rcases q with rfl|q
    · exact fb i p.1 (F.symm f)
    · obtain ⟨x,rx,xj⟩ := q.2
      have eq := one (A := fun y => side F W v u y ∧ F.adj j y)
        (atMost j q) ⟨p.1,F.symm f⟩ ⟨rx.1,F.symm xj⟩
      exact p.2 (eq.symm ▸ rx.2)
  have cap := union_cap (far_alpha h.alpha vd.1) (A := K) (B := J)
    (fun _ p => ⟨p.1.1.1,fun eq => vd.2.2 (eq ▸ p.1.1.2),fun f => p.2 (F.symm f)⟩)
    valid (fun _ p q => side_disjoint h.tf e (jm _ q) p.1)
    (fun _ _ p q => side_ind h.tf _ _ p.1 q.1)
    (fun _ _ p q => side_ind h.tf _ _ (jm _ p) (jm _ q)) independent
  have more : count T < count J :=
    count_lt (v := b) (fun _ q => .inr q) (.inl rfl)
      (by rintro ⟨_,i,ri,f⟩; exact fb i ri.1 (F.symm f))
  have lo : (count R : Int) * 1 ≤ mass F R T := by
    apply mass_lo
    intro i ri
    obtain ⟨j,sj,ij⟩ := partner h wv wu e sa fa i ri.1 (fun eq => ad (eq ▸ ri.2))
    exact Int.ofNat_le.mpr (positive (A := T) ⟨sj,i,ri,ij⟩ ij)
  have hi : mass F T R ≤ (count T : Int) * 1 := by
    apply mass_hi
    intro j q
    exact Int.ofNat_le.mpr (Nat.le_trans (count_mono fun _ t => ⟨t.1.1,t.2⟩) (atMost j q))
  rw [mass_symm] at lo
  have sides := count_cover_le (S := R) (T := K) (U := side F W v u)
    (fun i p => (Classical.em (F.adj i d)).imp (fun f => ⟨p,f⟩) (fun f => ⟨p,f⟩))
  rw [side_four h wv wu e] at sides
  omega

/-- The unmatched pair across vu also makes u unmatched across va.
The two forced partners would have at least four common neighbours. -/
theorem impossible : False := by
  have yes : ∃ v, W v := by
    apply Classical.byContradiction
    intro no
    have z := count_empty (S := W) (fun i p => no ⟨i,p⟩)
    rw [h.size] at z
    omega
  obtain ⟨v,wv⟩ := yes
  obtain ⟨u,b,wu,e,sb,fb⟩ := private_exists h wv
  obtain ⟨a,sa,fa⟩ := unmatched h wv wu e sb fb
  have wa := sa.1.1
  have va := sa.1.2
  have su : side F W v a u := ⟨⟨wu,e⟩,Ne.symm sa.2⟩
  have fu (j) (sj : side F W a v j) : ¬ F.adj u j :=
    fun f => fa j ⟨⟨sj.1.1,f⟩,sj.2⟩ sj.1.2
  obtain ⟨c,sc,fc⟩ := unmatched h wa wv (F.symm va) su fu
  let D := fun d => far F W v d ∧ ¬ F.adj u d ∧ ¬ F.adj a d
  have cardD : 4 ≤ count D := by
    have cover := count_cover_le (U := far F W v) (S := D)
      (T := fun d => side F W u v d ∨ side F W a v d) (by
        intro d t
        by_cases hit : F.adj u d
        · exact .inr (.inl ⟨⟨t.1,hit⟩,t.2.1⟩)
        by_cases hit' : F.adj a d
        · exact .inr (.inr ⟨⟨t.1,hit'⟩,t.2.1⟩)
        exact .inl ⟨t,hit,hit'⟩)
    have sum := count_cover_le (U := fun d => side F W u v d ∨ side F W a v d)
      (S := side F W u v) (T := side F W a v) (fun _ t => t)
    rw [side_four h wu wv (F.symm e),side_four h wa wv (F.symm va)] at sum
    have fd := far_cover F W v
    rw [h.size,regular h wv] at fd
    omega
  have bd (d) (p : D d) := dominate h wv wu e sa fa sb fb p.1 p.2.1 p.2.2
  have cd (d) (p : D d) := dominate h wv wa va su fu sc fc p.1 p.2.2 p.2.1
  have farbc : far F W b c := by
    refine ⟨sc.1.1,fun eq => fb a sa (F.symm (eq ▸ sc.1.2)),?_⟩
    intro f
    have z := count_empty (S := D) (fun d p => h.tf b c d ⟨f,cd d p,F.symm (bd d p)⟩)
    omega
  have le : count D ≤ into F (L F W b) c :=
    count_mono (fun d p => ⟨⟨p.1.1,bd d p⟩,cd d p⟩)
  have up := common_upper h sb.1.1 farbc
  rw [regular h sb.1.1] at up
  omega

end Eight

theorem alpha_five {F : Host} (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67)
    (a : SmallAlpha F W 5) : count W ≤ 17 := by
  by_cases many : 18 ≤ count W
  · obtain ⟨U,sub,size⟩ := select many
    exact (Eight.impossible (F := F) (W := U)
      ⟨tf,fun T s => a T (fun i t => sub i (s i t)),size⟩).elim
  · omega

end Erdos151.Order67.LocalHall
