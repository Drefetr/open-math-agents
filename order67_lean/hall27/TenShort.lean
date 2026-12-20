import order67_lean.hall27.Seven

/-! The one short mask at seven base positions.

The triple T and the group Q of size four are disjoint private groups.
Assume every vertex of W and Q hits T at most once. The three masks
on W are then disjoint and each has at most two positions. If any mask
is short, their sizes must be 2, 2 and 1. In `impossible` label these
masks {a,b}, {c,d}, {w} and their group members i,j,k. The missed pair
y,z is adjacent, with y seeing a,c and z seeing b,d. Each has just one
neighbour in Q, respectively p and q. These must be distinct.

For each remaining member r,s of Q, `slot` lists consequences of
triangle-freeness and the one- and two-group independence bounds.
The last eight Boolean arguments of `slot` express adjacency to
a,b,c,d,w,i,j,k respectively. `clash` is a propositional lemma. All
of its premises are derived from the actual labelled positions. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41 Seven
namespace Short

def slot (u v m n i j k ap bp cp aq bq cq a b c d w A B C : Prop) : Prop :=
  (A → ¬ C) ∧ (B → ¬ C) ∧ (A → ¬ a) ∧ (A → ¬ b) ∧ (B → ¬ c) ∧ (B → ¬ d) ∧ (C → ¬ w) ∧
  (a → d → ¬ u) ∧ (b → c → ¬ v) ∧ (a → w → ¬ m) ∧ (c → w → ¬ n) ∧ (b → w → ¬ i) ∧
  (a ∨ c) ∧ (b → d → w → False) ∧ (cp → B → n ∨ w) ∧ (cq → A → i ∨ w) ∧
  (bp → ¬ B) ∧
  (bp ∨ cp ∨ a ∨ B ∨ C) ∧ (ap ∨ cp ∨ c ∨ A ∨ C) ∧ (ap ∨ bp ∨ j ∨ w ∨ A ∨ B) ∧
  (bq ∨ cq ∨ b ∨ B ∨ C) ∧ (aq ∨ cq ∨ d ∨ A ∨ C) ∧ (aq ∨ bq ∨ k ∨ w ∨ A ∨ B)

set_option maxHeartbeats 4000000 in
theorem clash {u v m n i j k ap bp cp aq bq cq a b c d w A B C a' b' c' d' w' A' B' C' : Prop}
    (f : slot u v m n i j k ap bp cp aq bq cq a b c d w A B C)
    (g : slot u v m n i j k ap bp cp aq bq cq a' b' c' d' w' A' B' C')
    (others : (u ∨ v) ∧ (m ∨ n) ∧ (a ∨ a') ∧ (b ∨ b') ∧ (c ∨ c') ∧ (d ∨ d') ∧
      (k ∨ w ∨ w') ∧ (w ∨ A ∨ B ∨ w' ∨ A' ∨ B') ∧ (ap → ¬ aq) ∧ (bp → ¬ bq) ∧
      (cp → ¬ j) ∧ (cq → ¬ k) ∧ (ap → ¬ cp) ∧ (bp → ¬ cp) ∧
      (aq → ¬ cq) ∧ (bq → ¬ cq) ∧ (aq → ¬ bq)) : False := by
  unfold slot at *
  grind

def pair (x y : V) : Set67 := fun i => i = x ∨ i = y
def tri (x y z : V) : Set67 := fun i => i = x ∨ pair y z i
def quad (x y z w : V) : Set67 := fun i => i = x ∨ tri y z w i

variable {F : Host} {W U : Set67} {u v y z x w a b c d p q r s i j k t : V}

theorem grow (m : ¬ U u) : count U < count (fun i => i = u ∨ U i) :=
  count_lt (v := u) (fun _ h => .inr h) (.inl rfl) m

theorem size2 (e : u ≠ v) : 2 ≤ count (pair u v) := by
  have h := grow (U := fun i => i = v) e
  rw [count_singleton] at h
  exact h

theorem size3 (e : u ≠ v) (f : u ≠ w) (g : v ≠ w) : 3 ≤ count (tri u v w) :=
  Nat.lt_of_le_of_lt (size2 g) (grow (U := pair v w) (fun a => a.elim e f))

theorem size4 (e : u ≠ v) (f : u ≠ w) (g : u ≠ z) (h : v ≠ w) (i : v ≠ z)
    (j : w ≠ z) : 4 ≤ count (quad u v w z) :=
  Nat.lt_of_le_of_lt (size3 h i j) (grow (U := tri v w z) (fun a => a.elim e (fun b => b.elim f g)))

theorem arity2 (a : U u) (b : U v) : ∀ i, pair u v i → U i :=
  fun _ e => e.elim (fun f => f.symm ▸ a) (fun f => f.symm ▸ b)

theorem arity3 (a : U u) (b : U v) (c : U w) : ∀ i, tri u v w i → U i :=
  fun i e => e.elim (fun f => f.symm ▸ a) (arity2 b c i)

theorem arity4 (a : U u) (b : U v) (c : U w) (d : U z) : ∀ i, quad u v w z i → U i :=
  fun i e => e.elim (fun f => f.symm ▸ a) (arity3 b c d i)

theorem indJoin (h : Independent F U) (avoid : ∀ i, U i → ¬ F.adj u i) :
    Independent F (fun i => i = u ∨ U i) := by
  rintro i j (rfl|a) (rfl|b)
  · exact F.loopless _
  · exact avoid _ b
  · exact fun e => avoid _ a (F.symm e)
  · exact h _ _ a b

theorem ind2 (a : ¬ F.adj u v) : Independent F (pair u v) :=
  indJoin (U := fun i => i = v) (by rintro _ _ rfl rfl; exact F.loopless _)
    (fun _ e => e.symm ▸ a)

theorem ind3 (a : ¬ F.adj u v) (b : ¬ F.adj u w) (c : ¬ F.adj v w) :
    Independent F (tri u v w) :=
  indJoin (ind2 c) (arity2 (U := fun i => ¬ F.adj u i) a b)

theorem ind4 (a : ¬ F.adj u v) (b : ¬ F.adj u w) (c : ¬ F.adj u z)
    (d : ¬ F.adj v w) (e : ¬ F.adj v z) (f : ¬ F.adj w z) :
    Independent F (quad u v w z) :=
  indJoin (ind3 d e f) (arity3 (U := fun i => ¬ F.adj u i) a b c)

theorem off (a : ¬ F.adj u v) : ¬ F.adj v u := fun e => a (F.symm e)
theorem fresh (n : 1 ≤ count U) : ∃ y, U y := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := U) fun i e => no ⟨i,e⟩
  omega

theorem second (n : 2 ≤ count U) (v : V) : ∃ y, U y ∧ y ≠ v := by
  apply Classical.byContradiction
  intro no
  have k := count_mono (S := U) (T := fun i => i = v)
    (fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩))
  rw [count_singleton] at k
  omega

theorem pair_up (u v : V) : count (pair u v) ≤ 2 := by
  have k := count_cover_le (S := fun i => i = u) (T := fun i => i = v)
    (U := pair u v) (fun _ i => i)
  rw [count_singleton,count_singleton] at k
  exact k

theorem third (n : 3 ≤ count U) (u v : V) : ∃ y, U y ∧ y ≠ u ∧ y ≠ v := by
  apply Classical.byContradiction
  intro no
  have h := count_mono (S := U) (T := pair u v)
    (fun i l => (Classical.em (i = u)).imp_right fun ne =>
      Classical.byContradiction fun e => no ⟨i,l,ne,e⟩)
  have := pair_up u v
  omega

theorem fourth (n : 4 ≤ count U) (u v w : V) : ∃ y, U y ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w := by
  apply Classical.byContradiction
  intro no
  have h := count_cover_le (U := U) (S := fun i => i = u) (T := pair v w)
    (fun i l => (Classical.em (i = u)).imp_right fun ne =>
      (Classical.em (i = v)).imp_right fun f =>
        Classical.byContradiction fun e => no ⟨i,l,ne,f,e⟩)
  rw [count_singleton] at h
  have := pair_up v w
  omega

structure Case (F : Host) (W Q T : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  α : SmallAlpha F W 3
  n : count W = 7
  nq : count Q = 4
  nt : count T = 3
  oneW : ∀ i, W i → into F T i ≤ 1
  oneQ : ∀ i, Q i → into F T i ≤ 1
  onlyQ : ∀ i, W i → into F W i + into F Q i ≤ 4
  singleQ : ∀ C X : Set67, (∀ t, C t → Q t) → (∀ t, X t → W t) →
    Independent F X → avoids F C X → count C + count X ≤ 4
  singleT : ∀ C X : Set67, (∀ t, C t → T t) → (∀ t, X t → W t) →
    Independent F X → avoids F C X → count C + count X ≤ 4
  both : ∀ C D X : Set67, (∀ t, C t → Q t) → (∀ t, D t → T t) → (∀ t, X t → W t) →
    Independent F X → avoids F C X → avoids F D X → 6 ≤ count C + count D + count X →
      ∃ i j, C i ∧ D j ∧ F.adj i j

variable {Q T : Set67} (h : Case F W Q T)
include h

theorem free (e : F.adj u v) (f : F.adj u w) : ¬ F.adj v w :=
  fun a => h.tf u v w ⟨e,a,F.symm f⟩

theorem unq (a : W u) (b : T i) (c : T j) (ne : i ≠ j) (e : F.adj i u) :
    ¬ F.adj j u := fun e' => ne (one (A := L F T u) (h.oneW u a) ⟨b,F.symm e⟩ ⟨c,F.symm e'⟩)

theorem unqQ (a : Q u) (b : T i) (c : T j) (ne : i ≠ j) (e : F.adj i u) :
    ¬ F.adj j u := fun e' => ne (one (A := L F T u) (h.oneQ u a) ⟨b,F.symm e⟩ ⟨c,F.symm e'⟩)

theorem maskCap (_ti : T i) (M : Set67) (sub : ∀ u, M u → W u)
    (ind : Independent F M) (no : ∀ b u, T b → M u → b ≠ i → ¬ F.adj b u) :
    count M ≤ 2 := by
  let D := fun b => T b ∧ b ≠ i
  have q := h.singleT D M (fun _ a => a.1) sub ind (fun b u a m => no b u a.1 m a.2)
  have k := count_cover_le (S := D) (T := fun b => b = i) (U := T)
    (fun b e => (Classical.em (b = i)).symm.imp_left fun f => ⟨e,f⟩)
  rw [count_singleton,h.nt] at k
  omega

theorem two (ti : T i) : count (L F W i) ≤ 2 :=
  maskCap h ti _ (fun _ e => e.1) (fun _ _ a b => free h a.2 b.2)
    (fun _ _ t b ne => unq h b.1 ti t (Ne.symm ne) b.2)

theorem misses (tk : T k) (small : into F W k ≤ 1) :
    count (missed F W T) = 2 ∧ (∀ i, T i → i ≠ k → count (L F W i) = 2) ∧
    count (L F W k) = 1 := by
  have m : SmallAlpha F (missed F W T) 1 := by
    intro U u ind
    have q := h.singleT T U (fun _ a => a) (fun i a => (u i a).1) ind
      (fun j i a b => (u i b).2 j a)
    rw [h.nt] at q
    omega
  have top := alpha_one h.tf _ m
  have low : (count W : Int) ≤ (count (missed F W T) : Int) + mass F T W := by
    rw [mass_symm,mass,← indicator,← indicator,← total_add]
    apply total_le
    intro j
    by_cases wj : W j
    · by_cases hit : ∃ i, T i ∧ F.adj j i
      · obtain ⟨i,a⟩ := hit
        have p : count (fun t => t = i) ≤ into F T j := count_mono fun _ e => e.symm ▸ a
        rw [count_singleton] at p
        simp only [keep,if_pos wj]
        split <;> omega
      · have no : missed F W T j := ⟨wj,fun i b e => hit ⟨i,b,F.symm e⟩⟩
        simp [keep,wj,no]
        omega
    · simp [keep,wj]; split <;> omega
  rw [h.n] at low
  have all (i) (ti : T i) : (if i = k then 1 else 2) ≤ into F W i := by
    apply Nat.le_of_not_lt
    intro lt
    have extra : mass F T W + (count (fun t => t = k) : Int) +
        (count (fun t => t = i) : Int) ≤ (count T : Int)*2 := by
      rw [mass,← total_keep,← indicator,← indicator,← total_add,← total_add]
      apply total_le
      intro t
      by_cases eq : t = i
      · subst t
        simp only [keep,if_pos ti,if_true]
        by_cases ik : i = k <;> simp [ik] at lt ⊢ <;> omega
      by_cases ek : t = k
      · subst t
        simp [keep,tk,eq]
        omega
      by_cases tt : T t
      · have b : into F W t ≤ 2 := two h tt
        simp [keep,tt,eq,ek]
        omega
      · simp [keep,tt,eq,ek]
    rw [count_singleton,count_singleton,h.nt] at extra
    omega
  have cap : mass F T W + (count (fun t => t = k) : Int) ≤ (count T : Int)*2 := by
    rw [mass,← total_keep,← indicator,← total_add]
    apply total_le
    intro t
    by_cases eq : t = k
    · subst t
      simp [keep,tk]
      omega
    by_cases tt : T t
    · have b : into F W t ≤ 2 := two h tt
      simp [keep,tt,eq]
      omega
    · simp [keep,tt,eq]
  rw [count_singleton,h.nt] at cap
  refine ⟨by omega,fun i ti ne => Nat.le_antisymm (two h ti) ?_,Nat.le_antisymm small ?_⟩
  · change 2 ≤ into F W i; simpa [ne] using all i ti
  · change 1 ≤ into F W k; simpa using all k tk

theorem toPair (a : W u) (b : W v) (ne : u ≠ v) (no : ¬ F.adj u v)
    (p1 : Q p) (q1 : Q q) (r1 : Q r) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (up : ¬ F.adj u p) (vp : ¬ F.adj v p) (uq : ¬ F.adj u q) (vq : ¬ F.adj v q)
    (ur : ¬ F.adj u r) (vr : ¬ F.adj v r) : False := by
  have k := h.singleQ _ _ (arity3 p1 q1 r1) (arity2 a b) (ind2 no)
    (by rintro _ _ (rfl|rfl|rfl) (rfl|rfl) e <;> exact (by first
      | exact up (F.symm e) | exact vp (F.symm e) | exact uq (F.symm e)
      | exact vq (F.symm e) | exact ur (F.symm e) | exact vr (F.symm e)))
  have m := size3 pq pr qr
  have n := size2 ne
  omega

/-- Two base positions and two members of each group would give six
independent vertices unless a cross edge joins the groups. -/
theorem demand (a : W u) (b : W v) (ne : u ≠ v) (no : ¬ F.adj u v)
    (p1 : Q p) (q1 : Q q) (pq : p ≠ q) (ti : T i) (tj : T j) (ij : i ≠ j)
    (iu : ¬ F.adj i u) (iv : ¬ F.adj i v) (ju : ¬ F.adj j u) (jv : ¬ F.adj j v)
    (up : ¬ F.adj u p) (vp : ¬ F.adj v p) (uq : ¬ F.adj u q) (vq : ¬ F.adj v q) :
    F.adj i p ∨ F.adj j p ∨ F.adj i q ∨ F.adj j q := by
  have first : avoids F (pair p q) (pair u v) := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact off up
    · exact off vp
    · exact off uq
    · exact off vq
  have second : avoids F (pair i j) (pair u v) := by
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> assumption
  obtain ⟨e,f,ee,ff,hit⟩ := h.both _ _ _ (arity2 p1 q1) (arity2 ti tj) (arity2 a b)
    (ind2 no) first second (by have := size2 pq; have := size2 ij; have := size2 ne; omega)
  rcases ee with rfl|rfl <;> rcases ff with rfl|rfl <;> have := F.symm hit <;> grind

theorem adjacent (a : missed F W T u) (b : missed F W T v) (ne : u ≠ v) :
    F.adj u v := by
  apply Classical.byContradiction
  intro n
  have k := h.singleT T _ (fun _ e => e) (arity2 a.1 b.1) (ind2 n)
    (fun i r ti e => (arity2 a b r e).2 i ti)
  have := size2 ne
  rw [h.nt] at k
  omega

theorem meets (a : missed F W T y) (ti : T i) (m : count (L F W i) = 2) :
    ∃ u, L F W i u ∧ F.adj y u := by
  apply Classical.byContradiction
  intro no
  let M := fun u => u = y ∨ L F W i u
  have k := maskCap h ti M (fun _ e => e.elim (fun f => f.symm ▸ a.1) (fun b => b.1))
    (indJoin (fun _ _ c d => free h c.2 d.2) (fun v e t => no ⟨v,e,t⟩))
    (fun b _ tb e ne => e.elim (fun f => f.symm ▸ a.2 b tb)
      (fun s => unq h s.1 ti tb (Ne.symm ne) s.2))
  have l : count (L F W i) < count M := grow (fun u => a.2 i ti u.2)
  omega

theorem distinct (ti : T i) (tj : T j) (ne : i ≠ j) (ma : L F W i a)
    (mb : L F W j b) : a ≠ b := fun e => unq h ma.1 ti tj ne ma.2 (e.symm ▸ mb.2)

omit h in
theorem apart (g : missed F W T y) (ti : T i) (ma : L F W i a) : y ≠ a :=
  fun e => g.2 i ti (e.symm ▸ ma.2)

theorem owner (gy : missed F W T y) (gz : missed F W T z) (yz : F.adj y z)
    (ti : T i) (tj : T j) (ij : i ≠ j) (a1 : L F W i a) (c1 : L F W j c)
    (ya : F.adj y a) (yc : F.adj y c) :
    ∃ p, Q p ∧ F.adj y p ∧ ∀ q, Q q → p ≠ q → ¬ F.adj y q := by
  have lo : 3 ≤ into F W y := Nat.le_trans
    (size3 (apart gz ti a1) (apart gz tj c1) (distinct h ti tj ij a1 c1))
    (count_mono (arity3 (U := L F W y) ⟨gz.1,yz⟩ ⟨a1.1,ya⟩ ⟨c1.1,yc⟩))
  have hi := h.onlyQ y gy.1
  have someQ : ∃ p, Q p ∧ F.adj y p := by
    apply Classical.byContradiction
    intro no
    have k := h.singleQ Q (fun i => i = y) (fun _ a => a) (fun _ e => e.symm ▸ gy.1)
      (by rintro _ _ rfl rfl; exact F.loopless _)
      (by rintro i _ a rfl f; exact no ⟨i,a,F.symm f⟩)
    rw [count_singleton,h.nq] at k
    omega
  obtain ⟨p,qp,yp⟩ := someQ
  exact ⟨p,qp,yp,fun q qq ne e => ne (one (A := L F Q y)
    (by change into F Q y ≤ 1; omega) ⟨qp,yp⟩ ⟨qq,e⟩)⟩

/-- The two positions of a full mask can join all members of T except
its owner. At most one member of Q can therefore see that owner. -/
theorem mask_unique (ti : T i) (tj : T j) (tk : T k) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (a1 : L F W i a) (b1 : L F W i b) (ab : a ≠ b)
    (p1 : Q p) (q1 : Q q) (pq : p ≠ q) (ip : F.adj i p) : ¬ F.adj i q := by
  intro iq
  have k := demand h a1.1 b1.1 ab (free h a1.2 b1.2) p1 q1 pq tj tk jk
    (unq h a1.1 ti tj ij a1.2) (unq h b1.1 ti tj ij b1.2)
    (unq h a1.1 ti tk ik a1.2) (unq h b1.1 ti tk ik b1.2)
    (free h a1.2 ip) (free h b1.2 ip) (free h a1.2 iq) (free h b1.2 iq)
  exact k.elim (unqQ h p1 ti tj ij ip) fun f => f.elim (unqQ h p1 ti tk ik ip)
    (fun g => g.elim (unqQ h q1 ti tj ij iq) (unqQ h q1 ti tk ik iq))

theorem must (gz : missed F W T z) (ti : T i) (tj : T j) (tk : T k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a1 : L F W i a) (za : ¬ F.adj z a)
    (p1 : Q p) (r1 : Q r) (pr : p ≠ r) (zp : ¬ F.adj z p) (zr : ¬ F.adj z r) :
    F.adj j p ∨ F.adj k p ∨ F.adj a p ∨ F.adj a r ∨ F.adj j r ∨ F.adj k r := by
  by_cases hp : F.adj a p
  · exact .inr (.inr (.inl hp))
  by_cases hr : F.adj a r
  · exact .inr (.inr (.inr (.inl hr)))
  have := demand h gz.1 a1.1 (apart gz ti a1) za p1 r1 pr tj tk jk
    (gz.2 j tj) (unq h a1.1 ti tj ij a1.2) (gz.2 k tk) (unq h a1.1 ti tk ik a1.2)
    zp hp zr hr
  grind

theorem force (gz : missed F W T z) (yz : F.adj y z)
    (ti : T i) (a1 : L F W i a) (ya : F.adj y a)
    (p1 : Q p) (r1 : Q r) (s1 : Q s) (pr : p ≠ r) (ps : p ≠ s) (rs : r ≠ s)
    (yp : F.adj y p) (zr : ¬ F.adj z r) (zs : ¬ F.adj z s) :
    F.adj a r ∨ F.adj a s := by
  by_cases f : F.adj a r
  · exact .inl f
  exact .inr (Classical.byContradiction (fun g => toPair h gz.1 a1.1 (apart gz ti a1)
    (free h yz ya) p1 r1 s1 pr ps rs (free h yz yp) (free h ya yp) zr f zs g))

theorem forceSide (gz : missed F W T z) (yz : F.adj y z)
    (ti : T i) (tj : T j) (ij : i ≠ j) (a1 : L F W i a) (c1 : L F W j c)
    (ya : F.adj y a) (yc : F.adj y c)
    (p1 : Q p) (r1 : Q r) (pr : p ≠ r) (yp : F.adj y p) (zr : ¬ F.adj z r) :
    F.adj a r ∨ F.adj c r := by
  apply Classical.byContradiction
  intro no
  have k := h.singleQ _ _ (arity2 p1 r1) (arity3 gz.1 a1.1 c1.1)
    (ind3 (free h yz ya) (free h yz yc) (free h ya yc))
    (by
      rintro _ _ (rfl|rfl) (rfl|rfl|rfl)
      · exact free h yp yz
      · exact free h yp ya
      · exact free h yp yc
      · exact off zr
      · exact fun e => no (.inl (F.symm e))
      · exact fun e => no (.inr (F.symm e)))
  have := size2 pr
  have := size3 (apart gz ti a1) (apart gz tj c1) (distinct h ti tj ij a1 c1)
  omega

omit h in
theorem four (bound : into F W r ≤ 3) (wa : W a) (wb : W b) (wc : W c) (wd : W d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ar : F.adj a r) (br : F.adj b r) (cr : F.adj c r) (dr : F.adj d r) : False := by
  have low : 4 ≤ into F W r := Nat.le_trans (size4 ab ac ad bc bd cd)
    (count_mono (arity4 (U := L F W r) ⟨wa,F.symm ar⟩ ⟨wb,F.symm br⟩
      ⟨wc,F.symm cr⟩ ⟨wd,F.symm dr⟩))
  omega

/-- Apply the two-group demand with three base positions, two vertices
from Q and the remaining third member of T. -/
theorem last (gz : missed F W T z) (ti : T i) (tj : T j) (tk : T k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a1 : L F W i a) (w1 : L F W k w)
    (za : ¬ F.adj z a) (zw : ¬ F.adj z w)
    (p1 : Q p) (r1 : Q r) (pr : p ≠ r) (zp : ¬ F.adj z p) (zr : ¬ F.adj z r)
    (ap : ¬ F.adj a p) (kp : F.adj k p) (ir : F.adj i r) :
    F.adj a w ∨ F.adj w r := by
  apply Classical.byContradiction
  intro no
  have wp := free h w1.2 kp
  have ar := free h a1.2 ir
  have wr : ¬ F.adj w r := fun e => no (.inr e)
  have aw : ¬ F.adj a w := fun e => no (.inl e)
  have hit := h.both _ (fun t => t = j) _ (arity2 p1 r1) (fun _ e => e.symm ▸ tj)
    (arity3 gz.1 a1.1 w1.1) (ind3 za zw aw)
    (by rintro _ _ (rfl|rfl) (rfl|rfl|rfl)
        · exact off zp
        · exact off ap
        · exact off wp
        · exact off zr
        · exact off ar
        · exact off wr)
    (by rintro _ _ rfl (rfl|rfl|rfl)
        · exact gz.2 _ tj
        · exact unq h a1.1 ti tj ij a1.2
        · exact unq h w1.1 tk tj jk.symm w1.2)
    (by rw [count_singleton]; have := size2 pr
        have := size3 (apart gz ti a1) (apart gz tk w1) (distinct h ti tk ik a1 w1)
        omega)
  obtain ⟨_,_,(rfl|rfl),rfl,e⟩ := hit
  · exact unqQ h p1 tk tj jk.symm kp (F.symm e)
  · exact unqQ h r1 ti tj ij ir (F.symm e)

set_option maxHeartbeats 1400000 in
theorem impossible (tk : T k) (small : into F W k ≤ 1) : False := by
  obtain ⟨size,double,single⟩ := misses h tk small
  obtain ⟨i,ti,ik⟩ := second (by rw [h.nt]; decide : 2 ≤ count T) k
  obtain ⟨j,tj,ji,jk⟩ := third (Nat.le_of_eq h.nt.symm) i k
  have ij := Ne.symm ji
  obtain ⟨y,gy⟩ := fresh (by omega : 1 ≤ count (missed F W T))
  obtain ⟨z,gz,zy⟩ := second (Nat.le_of_eq size.symm) y
  have yz := adjacent h gy gz (Ne.symm zy)
  obtain ⟨w,w1⟩ := fresh (Nat.le_of_eq single.symm)
  obtain ⟨a,a1,ya⟩ := meets h gy ti (double _ ti ik)
  obtain ⟨b,b1,zb⟩ := meets h gz ti (double _ ti ik)
  obtain ⟨c,c1,yc⟩ := meets h gy tj (double _ tj jk)
  obtain ⟨d,d1,zd⟩ := meets h gz tj (double _ tj jk)
  have ab : a ≠ b := fun e => free h yz ya (e.symm ▸ zb)
  have cd : c ≠ d := fun e => free h yz yc (e.symm ▸ zd)
  have ac := distinct h ti tj ij a1 c1
  have ad := distinct h ti tj ij a1 d1
  have bc := distinct h ti tj ij b1 c1
  have bd := distinct h ti tj ij b1 d1
  have aw := distinct h ti tk ik a1 w1
  have bw := distinct h ti tk ik b1 w1
  have cw := distinct h tj tk jk c1 w1
  have dw := distinct h tj tk jk d1 w1
  have deg (u) : into F W u ≤ 3 := h.α (L F W u) (fun _ m => m.1) (fun _ _ m l => free h m.2 l.2)
  have yw : ¬ F.adj y w := fun e => four (deg y) gz.1 a1.1 c1.1 w1.1
    (apart gz ti a1) (apart gz tj c1) (apart gz tk w1) ac aw cw
    (F.symm yz) (F.symm ya) (F.symm yc) (F.symm e)
  have zw : ¬ F.adj z w := fun e => four (deg z) gy.1 b1.1 d1.1 w1.1
    (apart gy ti b1) (apart gy tj d1) (apart gy tk w1) bd bw dw
    yz (F.symm zb) (F.symm zd) (F.symm e)
  have za := free h yz ya
  have zc := free h yz yc
  have yb := free h (F.symm yz) zb
  have yd := free h (F.symm yz) zd
  obtain ⟨p,p1,yp,onlyP⟩ := owner h gy gz yz ti tj ij a1 c1 ya yc
  obtain ⟨q,q1,zq,onlyQ⟩ := owner h gz gy (F.symm yz) ti tj ij b1 d1 zb zd
  have pq : p ≠ q := fun e => free h yz yp (e.symm ▸ zq)
  have zp := free h yz yp
  have yq := free h (F.symm yz) zq
  obtain ⟨r,r1,rp,rq⟩ := third (by rw [h.nq]; decide : 3 ≤ count Q) p q
  obtain ⟨s,s1,sp,sq,sr⟩ := fourth (Nat.le_of_eq h.nq.symm) p q r
  have rs := Ne.symm sr
  have side (v : V) (v1 : Q v) (pv : p ≠ v) (qv : q ≠ v) :
      slot (F.adj a d) (F.adj b c) (F.adj a w) (F.adj c w) (F.adj b w)
        (F.adj w p) (F.adj w q) (F.adj i p) (F.adj j p) (F.adj k p)
        (F.adj i q) (F.adj j q) (F.adj k q)
        (F.adj a v) (F.adj b v) (F.adj c v) (F.adj d v) (F.adj w v)
        (F.adj i v) (F.adj j v) (F.adj k v) := by
    have zv := onlyQ v v1 qv
    have yv := onlyP v v1 pv
    have sides := forceSide h gz yz ti tj ij a1 c1 ya yc p1 v1 pv yp zv
    refine ⟨unqQ h v1 ti tk ik,unqQ h v1 tj tk jk,
      fun e => free h a1.2 e,fun e => free h b1.2 e,fun e => free h c1.2 e,
      fun e => free h d1.2 e,fun e => free h w1.2 e,
      fun e f => free h (F.symm e) (F.symm f),fun e f => free h (F.symm e) (F.symm f),
      fun e f => free h (F.symm e) (F.symm f),fun e f => free h (F.symm e) (F.symm f),
      fun e f => free h (F.symm e) (F.symm f),sides,?_,
      last h gz tj ti tk ji jk ik c1 w1 zc zw p1 v1 pv zp zv (free h yc yp),
      last h gy ti tj tk ij ik jk b1 w1 yb yw q1 v1 qv yq yv (free h zb zq),
      mask_unique h tj ti tk ji jk ik c1 d1 cd p1 v1 pv,?_,?_,?_,?_,?_,?_⟩
    · intro bv dv wv
      rcases sides with av|cv
      · exact four (deg v) a1.1 b1.1 d1.1 w1.1 ab ad aw bd bw dw av bv dv wv
      · exact four (deg v) b1.1 c1.1 d1.1 w1.1 bc bd bw cd cw dw bv cv dv wv
    · exact (must h gz ti tj tk ij ik jk a1 za p1 v1 pv zp zv).imp_right
        (fun e => e.imp_right (fun f => f.resolve_left (free h ya yp)))
    · exact (must h gz tj ti tk ji jk ik c1 zc p1 v1 pv zp zv).imp_right
        (fun e => e.imp_right (fun f => f.resolve_left (free h yc yp)))
    · exact must h gz tk ti tj ik.symm jk.symm ij w1 zw p1 v1 pv zp zv
    · exact (must h gy ti tj tk ij ik jk b1 yb q1 v1 qv yq yv).imp_right
        (fun e => e.imp_right (fun f => f.resolve_left (free h zb zq)))
    · exact (must h gy tj ti tk ji jk ik d1 yd q1 v1 qv yq yv).imp_right
        (fun e => e.imp_right (fun f => f.resolve_left (free h zd zq)))
    · exact must h gy tk ti tj ik.symm jk.symm ij w1 yw q1 v1 qv yq yv
  have yr := onlyP r r1 rp.symm
  have ys := onlyP s s1 sp.symm
  have zr := onlyQ r r1 rq.symm
  have zs := onlyQ s s1 sq.symm
  refine clash (side r r1 rp.symm rq.symm) (side s s1 sp.symm sq.symm)
    ⟨?_,?_,
      force h gz yz ti a1 ya p1 r1 s1 rp.symm sp.symm rs yp zr zs,
      force h gy (F.symm yz) ti b1 zb q1 r1 s1 rq.symm sq.symm rs zq yr ys,
      force h gz yz tj c1 yc p1 r1 s1 rp.symm sp.symm rs yp zr zs,
      force h gy (F.symm yz) tj d1 zd q1 r1 s1 rq.symm sq.symm rs zq yr ys,
      ?_,?_,mask_unique h ti tj tk ij ik jk a1 b1 ab p1 q1 pq,
      mask_unique h tj ti tk ji jk ik c1 d1 cd p1 q1 pq,
      fun e => free h w1.2 e,fun e => free h w1.2 e,
      unqQ h p1 ti tk ik,unqQ h p1 tj tk jk,unqQ h q1 ti tk ik,
      unqQ h q1 tj tk jk,unqQ h q1 ti tj ij⟩
  · by_cases e : F.adj a d
    · exact .inl e
    right
    apply Classical.byContradiction
    intro f
    have k := h.α _ (arity4 a1.1 b1.1 c1.1 d1.1) (ind4 (free h a1.2 b1.2)
      (free h ya yc) e f (free h zb zd) (free h c1.2 d1.2))
    exact Nat.not_lt_of_ge k (size4 ab ac ad bc bd cd)
  · by_cases e : F.adj a w
    · exact .inl e
    right
    apply Classical.byContradiction
    intro f
    have k := h.α _ (arity4 gz.1 a1.1 c1.1 w1.1) (ind4 za zc zw (free h ya yc) e f)
    exact Nat.not_lt_of_ge k
      (size4 (apart gz ti a1) (apart gz tj c1) (apart gz tk w1) ac aw cw)
  · by_cases e : F.adj w q
    · exact .inl e
    by_cases f : F.adj w r
    · exact .inr (.inl f)
    exact .inr (.inr (Classical.byContradiction (fun g => toPair h gy.1 w1.1
      (apart gy tk w1) yw q1 r1 s1 rq.symm sq.symm rs yq e yr f ys g)))
  · by_cases e : F.adj w r
    · exact .inl e
    by_cases f : F.adj w s
    · exact .inr (.inr (.inr (.inl f)))
    have hit := demand h gy.1 w1.1 (apart gy tk w1) yw r1 s1 rs ti tj ij
      (gy.2 _ ti) (unq h w1.1 tk ti ik.symm w1.2)
      (gy.2 _ tj) (unq h w1.1 tk tj jk.symm w1.2) yr e ys f
    exact .inr (hit.imp_right (fun a => a.imp_right (fun b => .inr b)))

end Short

theorem Short.case_of_groups {F : Host} {A W : Set67} {B : V → Set67} {x t : V}
    (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (q : Seven.sizes A B 4 x) (tr : Seven.freeTriples F A W B t)
    (no : ¬ ∃ y, B x y ∧ 2 ≤ into F (B t) y) : Short.Case F W (B x) (B t) := by
  have test := trial_of_group h d (I := A) (fun _ a => a)
  have ne : x ≠ t := by
    rintro rfl
    have := tr.1.2
    have := q.2
    omega
  have ind (v) : Independent F (L F W v) :=
    fun i j a b e => h.triangleFree v i j ⟨a.2,e,F.symm b.2⟩
  refine ⟨h.triangleFree,test.alpha,z,q.2,tr.1.2,fun _ e => Seven.unique_hit tr e,
    fun i e => Nat.le_of_not_lt (fun b => no ⟨i,e,b⟩),?_,
    test.single x q.1,test.single t tr.1.1,test.demand x t q.1 tr.1.1 ne⟩
  intro v _
  have bound := test.single x q.1 (L F (B x) v) (L F W v)
    (fun _ a => a.1) (fun _ a => a.1) (ind v)
    (fun i j a b e => h.triangleFree v i j ⟨a.2,e,F.symm b.2⟩)
  rw [Nat.add_comm]
  exact bound

/-- A free triple with a short mask necessarily incurs charge on a quad. -/
theorem short_mask_repeat {F : Host} {A W : Set67} {B : V → Set67} {x t : V}
    (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (q : Seven.sizes A B 4 x) (tr : Seven.freeTriples F A W B t)
    (small : ∃ j, B t j ∧ into F W j ≤ 1) : ∃ y, B x y ∧ 2 ≤ into F (B t) y := by
  obtain ⟨k,tk,few⟩ := small
  apply Classical.byContradiction
  intro no
  exact Short.impossible (Short.case_of_groups h d z q tr no) tk few

end Erdos151.Order67.LocalHall
