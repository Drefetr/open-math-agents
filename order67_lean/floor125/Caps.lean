import order67_lean.exterior41.Exterior41

/-! Order 27 has **40** exterior vertices. Neither the degree-thirteen
exclusion nor the degree-twelve excess bound requires a comparison, the private-group table or an order floor. -/

namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

variable {G Q : Host} {v x : V}

private theorem force_bare (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 13) (y : V) (out : outside Q y) (hit : hits G Q v y ≤ 1) :
    ∃ x, Q.adj v x ∧ Bare G y x := by
  apply Classical.byContradiction
  intro no
  have safe : Safe G (fun i => i = y ∨ Q.adj v i) := by
    apply insert_safe (anchor_safe h4 w v)
    · exact fun i a e => ⟨e,Classical.byContradiction (fun miss => no ⟨i,a,e,miss⟩)⟩
    · exact fun i j a b e f => one (A := fun k => Q.adj v k ∧ G.adj y k)
        hit (x := i) (y := j) ⟨a,e⟩ ⟨b,f⟩
  have lt := count_lt (S := Q.adj v) (T := fun i => i = y ∨ Q.adj v i)
    (fun _ h => .inr h) (.inl rfl) (fun e => out ⟨v,Q.symm e⟩)
  exact Nat.not_lt_of_ge (d.symm ▸ cap _ safe : count (fun i => i = y ∨ Q.adj v i) ≤ degree Q v) lt

private theorem safe_more {A B : Set67} (sa : Safe G A) (sb : Independent G B)
    (mark : ∀ i j, B i → A j → G.adj i j → (marked G).adj i j)
    (oneA : ∀ i j k, B i → A j → A k → G.adj i j → G.adj i k → j = k) :
    Safe G (fun i => A i ∨ B i) := by
  have bad (i j k) (a : B i) (b : A j) (c : A k) (t : Tri G i j k) : False :=
    G.loopless k ((oneA i j k a b c t.1 (G.symm t.2.2)) ▸ t.2.1)
  constructor
  · rintro i (a|a) j (b|b) k (c|c) t
    · exact sa.1 i a j b k c t
    · exact bad k i j c a b t.rotate.rotate
    · exact bad j k i b c a t.rotate
    · exact sb j k b c t.2.1
    · exact bad i j k a b c t
    · exact sb k i c a t.2.2
    · exact sb i j a b t.1
    · exact sb i j a b t.1
  · rintro i (a|a) j (b|b) e
    · exact sa.2 i a j b e
    · exact e.2 ((marked G).symm (mark j i b a (G.symm e.1))).2
    · exact e.2 (mark i j a b e.1).2
    · exact sb i j a b e.1

/-- A bare private group is independent and misses all other anchors. -/
def bareGroup (G Q : Host) (v x : V) : Set67 :=
  fun y => outside Q y ∧ hits G Q v y = 1 ∧ Bare G y x

private theorem bare_unique {y i : V} (vx : Q.adj v x) (b : bareGroup G Q v x y)
    (vi : Q.adj v i) (e : G.adj y i) : i = x :=
  one (A := fun k => Q.adj v k ∧ G.adj y k) (x := i) (y := x)
    (Nat.le_of_eq b.2.1) ⟨vi,e⟩ ⟨vx,b.2.2.1⟩

theorem bare_group_bound (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (vx : Q.adj v x) : degree Q v + count (bareGroup G Q v x) ≤ 14 := by
  let A := fun i => Q.adj v i ∧ i ≠ x
  let B := bareGroup G Q v x
  have ind : Independent G B := by
    intro i j hi hj e
    exact hi.2.2.2 ⟨j,G.symm e,hj.2.2.1⟩
  have miss (i j) (hi : A i) (hj : B j) (e : G.adj i j) : False :=
    hi.2 (bare_unique vx hj hi.1 (G.symm e))
  have s := anchor_safe h4 w v
  have safe : Safe G (fun i => A i ∨ B i) := by
    apply safe_more ⟨fun i a j b k c => s.1 i a.1 j b.1 k c.1,
      fun i a j b => s.2 i a.1 j b.1⟩ ind
    · exact fun i j a b e => (miss j i b a (G.symm e)).elim
    · exact fun i j _ a b _ e _ => (miss j i b a (G.symm e)).elim
  have add := count_disjoint_le (S := A) (T := B) (U := fun i => A i ∨ B i)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ a b => b.1 ⟨v,Q.symm a.1⟩)
  have rest := count_cover_le (U := Q.adj v) (S := fun i => i = x) (T := A)
    (fun i e => (Classical.em (i = x)).imp_right (fun ne => ⟨e,ne⟩))
  rw [count_singleton] at rest
  have := Nat.le_trans add (cap _ safe)
  change count (Q.adj v) + count B ≤ 14
  omega

/-- At degree thirteen every exterior vertex is reached. Each singleton
is bare and each anchor can have only one. Thus clipping still leaves
at least 67 contacts, whereas the degree budget allows only 65. -/
theorem degree12 (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (n : order Q = 27) (v : V) : degree Q v ≤ 12 := by
  have hi := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) v) (degree_le h4 cap v)
  suffices degree Q v ≠ 13 by
    change degree Q v ≤ 13 at hi
    omega
  intro d
  have all : count (outside Q) ≤ reached G Q (outside Q) v := by
    apply count_mono
    intro y out
    refine ⟨out,?_⟩
    by_cases h : 0 < hits G Q v y
    · exact h
    obtain ⟨i,a,b⟩ := force_bare h4 cap w d y out (by omega)
    have le := count_mono (S := fun j => j = i) (T := fun j => Q.adj v j ∧ G.adj y j)
      (fun _ e => e.symm ▸ (show Q.adj v i ∧ G.adj y i from ⟨a,b.1⟩))
    rw [count_singleton] at le
    exact le
  have single : singles G Q (outside Q) v ≤ 13 := by
    let L := (List.finRange 67).filter fun i => decide (Q.adj v i)
    have mem (i : V) : i ∈ L ↔ Q.adj v i := by simp [L]
    have len : L.length = 13 := d
    rw [← len,← Nat.one_mul L.length]
    apply count_covered L (bareGroup G Q v) 1
    · intro y hy
      obtain ⟨i,a,b⟩ := force_bare h4 cap w d y hy.1 (Nat.le_of_eq hy.2)
      exact ⟨i,(mem i).mpr a,hy.1,hy.2,b⟩
    · intro i hi
      have := bare_group_bound h4 cap w ((mem i).mp hi)
      omega
  have upper := capacity h4 cap w (Y := outside Q) (fun _ a => a) v
  rw [clip_count] at upper
  have := weight_lower (minimum h4 w) v
  have := mult_nonneg Q v 11
  have := mult_nonneg Q v 12
  have := outside_count Q
  omega

/- At degree twelve consider *all* exterior vertices with at most one hit
and no bare hit. This set is a clique in G, since a nonedge would permit
two simultaneous safe additions. No comparison colouring is needed. -/

private def loose (G Q : Host) (v : V) : Set67 :=
  fun y => outside Q y ∧ hits G Q v y ≤ 1 ∧ ∀ i, Q.adj v i → ¬ Bare G y i

private def doubles (G Q : Host) (v : V) : Set67 :=
  fun i => Q.adj v i ∧ count (bareGroup G Q v i) = 2

private theorem safe_loose {A B : Set67} (h4 : K4Free G) (w : Witness G Q)
    (a : ∀ i, A i → Q.adj v i) (b : ∀ i, B i → loose G Q v i)
    (ind : Independent G B) : Safe G (fun i => A i ∨ B i) := by
  have sa := anchor_safe h4 w v
  apply safe_more ⟨fun i hi j hj k hk => sa.1 i (a i hi) j (a j hj) k (a k hk),
    fun i hi j hj => sa.2 i (a i hi) j (a j hj)⟩ ind
  · exact fun i j hi hj e =>
      ⟨e,Classical.byContradiction fun miss => (b i hi).2.2 j (a j hj) ⟨e,miss⟩⟩
  · exact fun i j k hi hj hk e f => one (A := fun t => Q.adj v t ∧ G.adj i t)
      (x := j) (y := k) (b i hi).2.1 ⟨a j hj,e⟩ ⟨a k hk,f⟩

private theorem loose_clique (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) {y z : V} (hy : loose G Q v y) (hz : loose G Q v z)
    (ne : y ≠ z) : G.adj y z := by
  apply Classical.byContradiction
  intro miss
  let B := fun i => i = y ∨ i = z
  have b (i) (h : B i) : loose G Q v i := h.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hz)
  have ind : Independent G B := by
    rintro i j (rfl|rfl) (rfl|rfl)
    · exact G.loopless _
    · exact miss
    · exact fun e => miss (G.symm e)
    · exact G.loopless _
  have safe := safe_loose h4 w (A := Q.adj v) (fun _ h => h) b ind
  have lo := count_disjoint_le (S := fun i => i = y) (T := fun i => i = z) (U := B)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at lo
  have hi := Nat.le_trans (count_disjoint_le (S := Q.adj v) (T := B)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun i a h => (b i h).1 ⟨v,Q.symm a⟩)) (cap _ safe)
  change degree Q v + count B ≤ 13 at hi
  omega

private theorem pick {S : Set67} (nz : 0 < count S) : ∃ i, S i := by
  apply Classical.byContradiction
  intro h
  have := count_empty (S := S) (fun i hi => h ⟨i,hi⟩)
  omega

private theorem drop_one {S : Set67} (x : V) : count S ≤ 1 + count (fun y => S y ∧ y ≠ x) := by
  rw [← count_singleton x]
  exact count_cover_le (fun y hy => (Classical.em (y = x)).imp_right fun h => ⟨hy,h⟩)

private theorem peel {S : Set67} {n : Nat} (h : n < count S) :
    ∃ i, S i ∧ n ≤ count (fun j => S j ∧ j ≠ i) := by
  obtain ⟨i,hi⟩ := pick (S := S) (by omega)
  refine ⟨i,hi,?_⟩
  exact Nat.le_of_succ_le_succ (Nat.le_trans h (by rw [Nat.succ_eq_add_one,Nat.add_comm]; exact drop_one i))

private theorem loose_three (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) : count (loose G Q v) ≤ 3 := by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨a,ha,h₁⟩ := peel gt
  obtain ⟨b,⟨hb,ba⟩,h₂⟩ := peel (n := 2) h₁
  obtain ⟨c,⟨⟨hc,ca⟩,cb⟩,h₃⟩ := peel (n := 1) h₂
  obtain ⟨r,⟨⟨hr,ra⟩,rb⟩,rc⟩ := pick h₃
  have edge := @loose_clique G Q v h4 cap w d
  exact h4 r c b a (edge hr hc rc) (edge hr hb rb) (edge hr ha ra)
    ⟨edge hc hb cb,edge hb ha ba,edge ha hc ca.symm⟩

/-- A double group must have a bare edge to each loose vertex. Otherwise
the loose vertex and this pair extend the eleven remaining anchors. -/
private theorem meets_double (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) (hx : doubles G Q v x) {y : V} (hy : loose G Q v y) :
    ∃ i, bareGroup G Q v x i ∧ Bare G i y := by
  apply Classical.byContradiction
  intro no
  let A := fun i => Q.adj v i ∧ i ≠ x
  let U := fun i => A i ∨ i = y
  let B := bareGroup G Q v x
  have su : Safe G U := by
    apply safe_loose (A := A) (B := fun i => i = y) (v := v) h4 w (fun i hi => hi.1) (fun _ e => e.symm ▸ hy)
    rintro i j rfl rfl
    exact G.loopless _
  have only (i j) (hi : B i) (hj : U j) (e : G.adj i j) : j = y :=
    hj.resolve_left (fun a => a.2 (bare_unique hx.1 hi a.1 e))
  have safe : Safe G (fun i => U i ∨ B i) := by
    apply safe_more su (fun i j hi hj e => hi.2.2.2 ⟨j,G.symm e,hj.2.2.1⟩)
    · intro i j hi hj e
      obtain rfl := only i j hi hj e
      exact ⟨e,Classical.byContradiction (fun miss => no ⟨i,hi,e,miss⟩)⟩
    · exact fun i j k a b c e f => (only i j a b e).trans (only i k a c f).symm
  have hi := Nat.le_trans (count_disjoint_le (S := U) (T := B)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun i a b => a.elim (fun t => b.1 ⟨v,Q.symm t.1⟩)
      (fun e => hy.2.2 x hx.1 (e ▸ b.2.2)))) (cap _ safe)
  have lo := count_lt (S := A) (T := U) (fun _ h => .inl h) (.inr rfl)
    (fun a => hy.1 ⟨v,Q.symm a.1⟩)
  have rest : degree Q v ≤ 1 + count A := drop_one x
  have two : count B = 2 := hx.2
  omega

private theorem count_by_unique {S T : Set67} {P : V → V → Prop}
    (cover : ∀ i, S i → ∃ j, T j ∧ P i j)
    (unique : ∀ i k j, S i → S k → T j → P i j → P k j → i = k) :
    count S ≤ count T := by
  let L := (List.finRange 67).filter fun i => decide (T i)
  have mem (i : V) : i ∈ L ↔ T i := by simp [L]
  change count S ≤ L.length
  rw [← Nat.one_mul L.length]
  apply count_covered L (fun j i => S i ∧ P i j) 1
  · intro i hi
    obtain ⟨j,hj,e⟩ := cover i hi
    exact ⟨j,(mem j).mpr hj,hi,e⟩
  · intro j hj
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨a,⟨sa,pa⟩,h⟩ := peel gt
    obtain ⟨b,⟨sb,pb⟩,ne⟩ := pick h
    exact ne (unique b a j sb sa ((mem j).mp hj) pb pa)

private theorem loose_two (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) (hx : doubles G Q v x) : count (loose G Q v) ≤ 2 := by
  rw [← hx.2]
  apply count_by_unique (P := fun y i => Bare G i y)
    (fun _ hy => meets_double h4 cap w d hx hy)
  intro y z i hy hz _ byy bzz
  exact Classical.byContradiction fun ne =>
    byy.2 ⟨z,G.symm bzz.1,loose_clique h4 cap w d hz hy (Ne.symm ne)⟩

private def rest (G Q : Host) (v : V) : Set67 :=
  fun i => Q.adj v i ∧ ¬ doubles G Q v i

private def spoke (G Q : Host) (v y : V) : Set67 :=
  fun i => (∃ x, doubles G Q v x ∧ bareGroup G Q v x i) ∧ Bare G i y

private def arm (G Q : Host) (v y z : V) : Set67 :=
  fun i => i = z ∨ spoke G Q v y i

private theorem arm_bound (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) {y z : V} (hy : loose G Q v y) (hz : loose G Q v z)
    (yz : G.adj y z) :
    Safe G (fun i => rest G Q v i ∨ arm G Q v y z i) ∧
      13 ≤ count (rest G Q v) + count (arm G Q v y z) := by
  let A := rest G Q v
  let B := spoke G Q v y
  have nZ (i) (bi : B i) (e : G.adj i z) : False :=
    bi.2.2 ⟨z,G.symm e,G.symm yz⟩
  have only (i j) (bi : B i) (aj : A j) (e : G.adj i j) : False := by
    obtain ⟨x,dx,p⟩ := bi.1
    exact aj.2 ((bare_unique dx.1 p aj.1 e).symm ▸ dx)
  constructor
  · have sa : Safe G (fun i => A i ∨ i = z) := by
      apply safe_loose (A := A) (B := fun i => i = z) (v := v) h4 w
        (fun _ a => a.1) (fun _ e => e.symm ▸ hz)
      rintro i j rfl rfl
      exact G.loopless _
    have miss (i j) (bi : B i) (aj : A j ∨ j = z) (e : G.adj i j) : False :=
      aj.elim (fun a => only i j bi a e) (fun eq => nZ i bi (eq ▸ e))
    have sb : Independent G B :=
      fun i j bi bj e => bi.2.2 ⟨j,G.symm e,bj.2.1⟩
    have s := safe_more sa sb
      (fun i j bi aj e => (miss i j bi aj e).elim)
      (fun i j _ bi aj _ e _ => (miss i j bi aj e).elim)
    simpa only [or_assoc, A, B, arm] using s
  · have lo : count (doubles G Q v) ≤ count B := by
      apply count_by_unique (P := fun x i => bareGroup G Q v x i)
      · intro x dx
        obtain ⟨i,p,b⟩ := meets_double h4 cap w d dx hy
        exact ⟨i,⟨⟨x,dx,p⟩,b⟩,p⟩
      · exact fun j k i dj dk _ pj pk => bare_unique dk.1 pk dj.1 pj.2.2.1
    have lt := count_lt (S := B) (T := arm G Q v y z)
      (fun _ b => .inr b) (.inl rfl) (fun b => by obtain ⟨i,di,bi⟩ := b.1; exact hz.2.2 i di.1 bi.2.2)
    have cover : degree Q v ≤ count (rest G Q v) + count (doubles G Q v) :=
      count_cover_le (fun i hi => (Classical.em (doubles G Q v i)).symm.imp_left
        (fun nd => ⟨hi,nd⟩))
    omega

private theorem few_doubles (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) (two : 1 < count (loose G Q v)) : count (doubles G Q v) ≤ 10 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨z,hz,lo⟩ := peel two
  obtain ⟨y,hy,ne⟩ := pick lo
  have yz := loose_clique h4 cap w d hy hz ne
  have side {i j x : V} (hj : loose G Q v j) (a : arm G Q v i j x) : outside Q x := by
    rcases a with e | ⟨⟨k,_,b⟩,_⟩
    · exact e.symm ▸ hj.1
    · exact b.1
  apply no_double_test h4 cap w (Y := outside Q) (fun _ h => h) d
  refine ⟨rest G Q v,arm G Q v y z,arm G Q v z y,fun _ a => a.1,?_,
    fun _ a => side hz a,fun _ a => side hy a,?_,
    arm_bound h4 cap w d hy hz yz,arm_bound h4 cap w d hz hy (G.symm yz)⟩
  · have hi : count (rest G Q v) + count (doubles G Q v) ≤ degree Q v :=
      count_disjoint_le (fun _ a => a.1) (fun _ b => b.1) (fun _ a => a.2)
    omega
  · rintro i (e|a) (f|b)
    · exact ne (f.symm.trans e)
    · exact G.loopless z (e ▸ b.2.1)
    · exact G.loopless y (f ▸ a.2.1)
    · exact a.2.2 ⟨z,G.symm b.2.1,G.symm yz⟩

private def bareSingles (G Q : Host) (v : V) : Set67 :=
  fun y => ∃ i, Q.adj v i ∧ bareGroup G Q v i y

private theorem bare_count (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) :
    count (bareSingles G Q v) ≤ 12 + count (doubles G Q v) := by
  let D := doubles G Q v
  let A := rest G Q v
  let U (S : Set67) := fun y => ∃ i, S i ∧ bareGroup G Q v i y
  have ub (S : Set67) (r : Nat) (lim : ∀ i, S i → count (bareGroup G Q v i) ≤ r) :
      count (U S) ≤ r * count S := by
    let L := (List.finRange 67).filter fun i => decide (S i)
    have mem (i : V) : i ∈ L ↔ S i := by simp [L]
    apply count_covered L (bareGroup G Q v) r
    · rintro y ⟨i,si,b⟩
      exact ⟨i,(mem i).mpr si,b⟩
    · exact fun i h => lim i ((mem i).mp h)
  have ua := ub A 1 (by
    intro i a
    have bound := bare_group_bound h4 cap w a.1
    have ne : count (bareGroup G Q v i) ≠ 2 := fun e => a.2 ⟨a.1,e⟩
    omega)
  have ud := ub D 2 (fun _ a => Nat.le_of_eq a.2)
  have take : count (bareSingles G Q v) ≤ count (U A) + count (U D) := by
    apply count_cover_le
    rintro y ⟨i,a,b⟩
    exact (Classical.em (D i)).symm.imp (fun no => ⟨i,⟨a,no⟩,b⟩) (fun t => ⟨i,t,b⟩)
  have both : count A + count D ≤ degree Q v :=
    count_disjoint_le (fun _ a => a.1) (fun _ b => b.1) (fun _ a => a.2)
  change count (bareSingles G Q v) ≤ 12 + count D
  omega

/-- The bare contacts and twice all other deficient contacts together
cost at most 26. This bound does not require choosing marked singles. -/
private theorem losses12 (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (d : degree Q v = 12) :
    count (bareSingles G Q v) + 2 * count (loose G Q v) ≤ 26 := by
  have := bare_count h4 cap w d
  have := loose_three h4 cap w d
  have hi : count (doubles G Q v) ≤ degree Q v := count_mono (fun _ a => a.1)
  by_cases many : 1 < count (loose G Q v)
  · have := few_doubles h4 cap w d many
    by_cases nz : 0 < count (doubles G Q v)
    · obtain ⟨x,hx⟩ := pick nz
      have := loose_two h4 cap w d hx
      omega
    · omega
  · omega

theorem twelve_excess (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (n : order Q = 27) (d : degree Q v = 12) : excess Q v ≤ 6 := by
  have lo : total (fun i => keep (outside Q i) 2) ≤
      clipped G Q (outside Q) v + total (fun i => keep (bareSingles G Q v i) 1) +
        total (fun i => keep (loose G Q v i) 2) := by
    unfold clipped
    rw [← total_add,← total_add]
    apply total_le
    intro i
    by_cases out : outside Q i
    · by_cases small : hits G Q v i ≤ 1
      · by_cases paid : ∃ j, Q.adj v j ∧ Bare G i j
        · obtain ⟨j,a,b⟩ := paid
          have pos : 1 ≤ hits G Q v i := by
            rw [← count_singleton j]
            exact count_mono (T := fun t => Q.adj v t ∧ G.adj i t)
              (fun _ e => e.symm ▸ (show Q.adj v j ∧ G.adj i j from ⟨a,b.1⟩))
          have mem : bareSingles G Q v i := ⟨j,a,out,by omega,b⟩
          simp only [keep,if_pos out,if_pos mem]
          split <;> omega
        · have mem : loose G Q v i := ⟨out,small,fun j a b => paid ⟨j,a,b⟩⟩
          simp only [keep,if_pos out,if_pos mem]
          split <;> omega
      · simp only [keep,if_pos out]
        split <;> split <;> omega
    · simp only [keep,if_neg out]
      split <;> split <;> omega
  rw [total_keep,indicator,total_keep] at lo
  have := losses12 h4 cap w d
  have := capacity h4 cap w (Y := outside Q) (fun _ t => t) v
  have := outside_count Q
  omega

/-- R14, with b and c the neighbour multiplicities at eleven and twelve. -/
structure Caps40 (d : Nat) (s b c : Int) : Prop where
  range : 8 ≤ d ∧ d ≤ 12
  eight : d = 8 → s ≤ 16
  nine : d = 9 → s ≤ 16 ∧ (s = 16 → b + 2*c ≤ 1)
  ten : d = 10 → s ≤ 15 ∧ (s = 15 → b + 2*c = 0)
  eleven : d = 11 → s + b + 2*c ≤ 14
  twelve : d = 12 → s ≤ 6

def AllCaps40 (Q : Host) : Prop :=
  ∀ v, support Q v → Caps40 (degree Q v) (excess Q v) (mult Q v 11) (mult Q v 12)

/-- A fresh private-group obligation on the actual forty exterior vertices.
The numerical Table describes W and is independent of the exterior size.
Only roots through eleven use this input. No row from a comparison
on 41 positions is used here. -/
def Private40 (G Q : Host) : Prop :=
  let Y := outside Q
  ∀ c : Paint, count Y = 40 →
    ∀ good : Good (inherited G Y) c, ComparisonOK G Y (comparison G Y c good) →
      ∀ v, support Q v → degree Q v ≤ 11 → Safe G (Q.adj v) →
        ∃ j P l r z : Nat, singles G Q Y v = P+l ∧ l ≤ 2*j+r ∧
          (40 : Int)-z = (reached G Q Y v : Int)-j ∧
          (degree Q v = 11 → (P : Int)+r ≤ slots Q v) ∧
          Table (degree Q v) z ((P : Int)+r) (limited Q v)

theorem caps40_of_table {d z : Nat} {B S s b c : Int}
    (lo : 8 ≤ d) (hi : d ≤ 11) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (weights : 2*(b+2*c) ≤ s)
    (tab : Table d z B S)
    (three : S ≤ 3*(d : Int)-b-2*c)
    (eleven : d = 11 → B ≤ S)
    (coverage : max (40-(z : Int)) (2*(40-(z : Int))-B) ≤ 5*(d : Int)-s) :
    Caps40 d s b c := by
  refine ⟨⟨lo,by omega⟩,?_,?_,?_,?_,by omega⟩
  · intro h
    have := tab.eight h
    omega
  · intro h
    have := tab.nine h
    omega
  · intro h
    have := tab.ten h
    omega
  · intro h
    have := tab.eleven h
    have := eleven h
    omega

theorem exterior40 (h4 : K4Free G) (cap : Cap G)
    (h : 33 ≤ highCount G) (w : Witness G Q) (n : order Q = 27) :
    count (outside Q) = 40 ∧ Colourable (inherited G (outside Q)) := by
  have := outside_count Q
  refine ⟨by omega,small_colourable h4 cap ?_⟩
  intro R wr
  have := seven_outside h4 cap h w n
  have := nine wr (minimum h4 wr)
  omega

theorem caps40 (h4 : K4Free G) (cap : Cap G) (h : 33 ≤ highCount G)
    (w : Witness G Q) (n : order Q = 27) (rows : Private40 G Q) : AllCaps40 Q := by
  obtain ⟨size,c,good⟩ := exterior40 h4 cap h w n
  intro v hv
  have eight := minimum h4 w
  have hi := degree12 h4 cap w n v
  by_cases d12 : degree Q v = 12
  · exact ⟨⟨eight v hv,hi⟩,by omega,by omega,by omega,by omega,fun _ =>
      twelve_excess h4 cap w n d12⟩
  have small : degree Q v ≤ 11 := by omega
  obtain ⟨j,P,l,r,z,spl,sel,q,sl,tab⟩ :=
    rows c size good (comparison_ok good) v hv small (anchor_safe h4 w v)
  apply caps40_of_table (eight v hv) small
    (mult_nonneg ..) (mult_nonneg ..) (weight_lower eight v)
    tab (three_slots ..) (fun d => Int.le_trans (sl d) (eleven_slots d))
  rw [q]
  exact Int.le_trans (clip_lower spl sel (Int.le_refl _)) (capacity h4 cap w (fun _ t => t) v)

/-- Two distinct common neighbours and the centre disappear from the
opposite neighbourhood before the R11 prescription is made. -/
theorem prescribe_size_of_bound (m : Minimal Q) (hi : degree Q v ≤ 12) (e : Q.adj x v) :
    count (prescribed Q x v) ≤ 9 := by
  obtain ⟨a,b,ne,xa,va,xb,vb⟩ := m.two_triangles e
  let S := fun y => Q.adj v y ∧ Q.adj x y
  let U := fun y => y = x ∨ S y
  have two := count_disjoint_le (U := S) (S := fun i => i = a) (T := fun i => i = b)
    (fun _ h => h.symm ▸ (show S a from ⟨va,xa⟩)) (fun _ h => h.symm ▸ (show S b from ⟨vb,xb⟩))
    (fun _ h k => ne (h.symm.trans k))
  have three := count_disjoint_le (U := U) (S := fun i => i = x) (T := S)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ h k => Q.loopless x (h ▸ k.2))
  have rest := count_disjoint_le (U := Q.adj v) (S := prescribed Q x v) (T := U)
    (fun _ h => h.1) (fun _ h => h.elim (fun k => k.symm ▸ Q.symm e) (fun k => k.1))
    (fun _ h k => h.2.2 (k.resolve_left h.2.1).2)
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  unfold degree at hi
  omega

theorem prescribe_size40 (m : Minimal Q) (caps : AllCaps40 Q) (e : Q.adj x v) :
    count (prescribed Q x v) ≤ 9 :=
  prescribe_size_of_bound m (caps v ⟨x,Q.symm e⟩).range.2 e

end Erdos151.Order67.Floor125
