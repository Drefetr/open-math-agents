import order67_lean.private41.Five

/-! A four at (9,11) cannot cost two unless W has at least 17 edges.

For one fixed group B, partition W into R (no hits), S (one hit) and
T (at least two). In the cost-two case U = R ∪ S has order nine, T
consists of two doubles, and every vertex of R has four neighbours in U.
For each p ∈ B put Mₚ = N(p) ∩ S. The four Mₚ are disjoint and have
at most two vertices each.

For distinct p,q in B let k count doubles whose two hits are p and q.
Every independent set in R ∪ Mₚ ∪ M_q extends by all k doubles and
both other members of B, so its order is at most 3−k. The union has
at least five vertices. If k is positive, k = 1 and the union is a
five-cycle. In either case the number of edges between the two masks
is at least |Mₚ| + |M_q| − 3 + 2k. Summing gives e(S) ≥ 13−3|R|.
Reinserting R gives e(U) ≥ 14, and the two doubles add at least three
edges. The argument uses only the independence and triangle conditions
of the abstract family. -/

namespace Erdos151.Order67.Private41.Cheap
open Reduction Exterior41 Eighteen
open scoped Classical
variable {F : Host} {W S T R B P Q : Set67}

private theorem part {X Y Z : Set67} (dis : ∀ i, X i → ¬ Y i)
    (cover : ∀ i, Z i ↔ X i ∨ Y i) (f : V → Int) :
    over Z f = over X f + over Y f := by
  unfold over
  rw [← total_add]
  apply total_congr
  intro i
  by_cases h : X i <;> simp [keep,cover,h]
  · simp [dis i h]

private theorem number {X Y Z : Set67} (dis : ∀ i, X i → ¬ Y i)
    (cover : ∀ i, Z i ↔ X i ∨ Y i) : count Z = count X + count Y :=
  Nat.le_antisymm (count_cover_le fun i => (cover i).mp)
    (count_disjoint_le (fun i x => (cover i).mpr (.inl x)) (fun i y => (cover i).mpr (.inr y)) dis)

private theorem same {X Y : Set67} (sub : ∀ i, X i → Y i)
    (n : count Y ≤ count X) (j) (h : Y j) : X j :=
  Classical.byContradiction fun a => Nat.not_lt_of_ge n (count_lt sub h a)

private theorem splitSum {X Y Z : Set67} (dis : ∀ i, X i → ¬ Y i)
    (cover : ∀ i, Z i ↔ X i ∨ Y i) :
    edges (cut F Z) + edges (cut F Y) =
      edges (cut F X) + over Y (fun i => (into F Z i : Int)) := by
  have h := part dis cover (fun i => (into F Z i : Int))
  rw [countIntoSum,swap F X Z,part dis cover,countIntoSum,swap F Y X] at h
  have g := part dis cover (fun i => (into F Y i : Int))
  rw [countIntoSum,swap F Z Y] at g
  omega

private theorem twoBound
    (small : count S ≤ 2) (i) (s : S i) : into F S i ≤ 1 := by
  have := count_lt (S := fun y => S y ∧ F.adj i y) (T := S) (fun _ h => h.1) s
    (fun h => F.loopless i h.2)
  unfold into
  omega

private theorem summed (F : Host) {k : Nat} (m : ∀ i, S i → into F B i = k)
    (g : V → Int) :
    over B (fun p => over (N F S p) g) = over S (fun i => (k : Int) * g i) := by
  unfold over
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro i
  by_cases s : S i
  · rw [show (k:Int)*g i = total (fun j => keep (B j ∧ F.adj i j) (g i)) by
      rw [total_keep,← m i s]; rfl,ifKeep s]
    apply total_congr
    intro j
    have e : F.adj j i ↔ F.adj i j := ⟨fun h => F.symm h,fun h => F.symm h⟩
    by_cases b : B j <;> simp [keep,N,s,b,e]
  · simp [keep,N,s]
where
  ifKeep {P : Prop} (h : P) {z : Int} : keep P z = z := if_pos h

private theorem nonneg (F : Host) (P Q : Set67) :
    0 ≤ over P (fun i => (into F Q i : Int)) := by
  rw [← total_zero]
  apply total_le
  intro i
  simp only [keep]
  split <;> omega

/-- A pair of masks and all positions meeting neither mask. Removing
a double from the independent allowance forces a five-cycle. -/
private theorem cross (tf : ∀ i j k, ¬ Tri F i j k)
    (ip : Independent F P) (iq : Independent F Q) (dis : ∀ i, P i → ¬ Q i)
    (sr : ∀ i, P i ∨ Q i → ¬ R i) (cl : ∀ i j, R i → R j → i ≠ j → F.adj i j)
    (p : count P ≤ 2) (q : count Q ≤ 2) (rn : count R ≤ 2)
    (big : 5 ≤ count P + count Q + count R)
    {k : Nat} (cap : ∀ L : Set67, (∀ i, L i → (P i ∨ Q i) ∨ R i) →
      Independent F L → count L + k ≤ 3) :
    (count P : Int) + count Q - 3 + 2*k ≤ over P (fun i => (into F Q i : Int)) := by
  let C := fun i => P i ∨ Q i
  let Z := fun i => C i ∨ R i
  have cn : count C = count P + count Q := number dis (fun _ => Iff.rfl)
  have zn : count Z = count C + count R := number sr (fun _ => Iff.rfl)
  have s := nonneg F P Q
  by_cases zero : k = 0
  · apply Int.le_of_not_gt
    intro bad
    have no (i) (pi : P i) (j) (qj : Q j) (e : F.adj i j) : False := by
      have low := count_mono (S := fun u => u = j) (T := fun u => Q u ∧ F.adj i u)
        (fun _ a => a.symm ▸ (show Q j ∧ F.adj i j from ⟨qj,e⟩))
      rw [count_singleton] at low
      change 1 ≤ into F Q i at low
      have eq := tight (S := P) (f := fun _ => 0) (g := fun i => (into F Q i : Int))
        (fun _ _ => by omega) (by rw [constSum (k := 0) (fun _ _ => rfl)];omega) i pi
      omega
    have := cap C (fun _ h => .inl h) (by
      rintro i j (u|u) (v|v)
      · exact ip _ _ u v
      · exact no i u j v
      · exact fun e => no j v i u (F.symm e)
      · exact iq _ _ u v)
    omega
  have bound (L) (sub : ∀ i, L i → Z i) (ind : Independent F L) : count L ≤ 2 := by
    have := cap L sub ind
    omega
  have n := w2 tf bound
  have one : k = 1 := by
    by_cases h : k ≤ 1
    · omega
    have := w1 tf (W := Z) (fun L s i => by have := cap L s i; omega)
    omega
  have all (i) (hi : Z i) : (into F Z i : Int) = 2 := by
    have := degree2 tf bound hi
    omega
  have e := constSum all
  rw [countIntoSum] at e
  have g := splitSum (F := F) (X := C) (Y := R) (Z := Z) sr (fun _ => Iff.rfl)
  rw [constSum (k := 2) (fun i r => all i (.inr r))] at g
  have rem := sumCap (S := R) (f := fun i => (into F R i : Int)) (k := 1)
    (fun i h => Int.ofNat_le.mpr (twoBound rn i h))
  rw [countIntoSum] at rem
  have zr : 2 ≤ count R → 1 ≤ edges (cut F R) := by
    intro r
    have := edgeAtLeast (F := F) (W := R) (k := 1) (fun i ri => by
      have c := count_cover_le (U := R) (S := fun j => j = i) (T := fun j => R j ∧ F.adj i j)
        (fun j rj => (Classical.em (j=i)).imp_right fun ne => ⟨rj,cl i j ri rj (Ne.symm ne)⟩)
      rw [count_singleton] at c
      unfold into
      omega)
    omega
  have left := part dis (Z := C) (fun _ => Iff.rfl) (fun i => (into F C i : Int))
  have side {X Y : Set67} (sub : ∀ i, C i ↔ X i ∨ Y i) (ix : Independent F X) :
      over X (fun i => (into F C i : Int)) = over X (fun i => (into F Y i : Int)) := by
    unfold over
    apply total_congr
    intro i
    by_cases x : X i
    case neg => simp [keep,x]
    have eq : into F C i = into F Y i := Nat.le_antisymm
      (count_mono fun j h => ⟨((sub j).mp h.1).resolve_left (fun y => ix _ _ x y h.2),h.2⟩)
      (count_mono fun j h => ⟨(sub j).mpr (.inr h.1),h.2⟩)
    simp [eq]
  rw [countIntoSum,side (Y := Q) (fun _ => Iff.rfl) ip,side (Y := P) (fun _ => or_comm) iq,
    swap F Q P] at left
  have er := nonneg F R R
  rw [countIntoSum] at er
  omega

/-- Sum over ordered pairs of distinct group members. The diagonal term
removes the contribution of q = p. Each double then contributes twice. -/
private theorem rowSum (bn : count B = 4)
    (s : ∀ i, S i → into F B i = 1) (t : ∀ i, T i → into F B i = 2)
    (pair : ∀ p q, B p → B q → p ≠ q →
      (into F S p : Int) + into F S q - 3 + 2*into F (N F T p) q ≤
        over (N F S p) (fun i => (into F (N F S q) i : Int))) :
    3 * (count S : Int) - 18 + 2 * count T ≤ edges (cut F S) := by
  have eq (p) (bp : B p) : 2 * (into F S p : Int) + count S - 9 + 2*into F T p ≤
      over (N F S p) (fun i => (into F S i : Int)) := by
    let P := N F S p
    let L := N F T p
    let m := (into F S p : Int)
    let n := (into F T p : Int)
    have le : over B (fun q => m - 3 + (into F S q : Int) +
        2 * (into F L q : Int) - keep (q = p) (2*m-3+2*n)) ≤
        over B (fun q => over (N F S q) (fun i => (into F P i : Int))) := by
      unfold over
      apply total_le
      intro q
      by_cases bq : B q
      · simp only [keep,if_pos bq]
        by_cases h : q = p
        · subst q
          have nn := nonneg F P P
          have d : into F L p ≤ into F T p := count_mono (fun _ h => ⟨h.1.1,h.2⟩)
          simp only [if_true]
          change m - 3 + (into F S p : Int) + 2 * (into F L p : Int) -
            (2*m-3+2*n) ≤ over P (fun i => (into F P i : Int))
          unfold m n
          omega
        · have g := pair p q bp bq (Ne.symm h)
          rw [swap] at g
          simp only [if_neg h]
          change m - 3 + (into F S q : Int) + 2 * (into F L q : Int) - 0 ≤
            over (N F S q) (fun i => (into F P i : Int))
          unfold m L P
          omega
      · simp [keep,bq]
    rw [summed F s,show over S (fun i => ((1:Nat):Int)*(into F P i : Int)) =
      over S (fun i => (into F P i : Int)) by simp,swap F S P] at le
    have split : over B (fun q => m - 3 + (into F S q : Int) +
        2 * (into F L q : Int) - keep (q = p) (2*m-3+2*n)) =
      (count B : Int)*(m-3) + over B (fun q => (into F S q : Int)) +
        2 * over B (fun q => (into F L q : Int)) - (2*m-3+2*n) := by
      have h : (2*m-3+2*n) = total (fun q => keep (q=p) (2*m-3+2*n)) := by
        rw [total_keep,count_singleton]; simp
      unfold over
      conv => rhs; arg 2; rw [h]
      rw [← total_keep,← total_add,← total_mul,← total_add,← total_sub]
      apply total_congr
      intro q
      by_cases e : q = p
      · subst q; simp [keep,bp]
      · by_cases bq : B q <;> simp [keep,bq,e]
    rw [split,bn,swap F B S,swap F B L,
      constSum (k := 1) (fun i h => Int.ofNat_inj.mpr (s i h)),
      constSum (k := 2) (fun i h => Int.ofNat_inj.mpr (t i h.1))] at le
    have el : (count L : Int) = n := rfl
    rw [el] at le
    unfold m n P at le
    omega
  have sum : over B (fun p => 2*(into F S p : Int) + count S - 9 + 2*into F T p) ≤
      over B (fun p => over (N F S p) (fun i => (into F S i : Int))) := by
    unfold over
    apply total_le
    intro p
    by_cases bp : B p
    · simp only [keep,if_pos bp]
      exact eq p bp
    · simp [keep,bp]
  have e : over B (fun p => 2*(into F S p : Int) + count S - 9 + 2*into F T p) =
      2 * over B (fun p => (into F S p : Int)) + (count B : Int) * ((count S : Int)-9) +
      2 * over B (fun p => (into F T p : Int)) := by
    unfold over
    rw [← total_keep,← total_mul,← total_mul,← total_add,← total_add]
    apply total_congr
    intro p
    by_cases bp : B p <;> simp [keep,bp]
    omega
  rw [e,bn,swap F B S,swap F B T,
    constSum (k := 1) (fun i h => Int.ofNat_inj.mpr (s i h)),
    constSum (k := 2) (fun i h => Int.ofNat_inj.mpr (t i h)),summed F s] at sum
  simp only [Int.natCast_one,Int.one_mul,countIntoSum] at sum
  omega

variable {A : Set67} {D : V → Set67} {x : V}

private theorem exchange (f : Family F A W D) (a : count A = 9) (ax : A x)
    (b : count (D x) = 4) (U L : Set67) (inc : ∀ i, U i → W i) (ind : Independent F U)
    (hit : ∀ i p, U i → D x p → F.adj p i → L p) : count U ≤ count L + 1 := by
  let H := fun p => D x p ∧ ¬ L p
  let C := fun i => U i ∨ H i
  have free : Independent F C := by
    rintro i j (u|h) (v|k) e
    · exact ind _ _ u v e
    · exact k.2 (hit i j u k.1 (F.symm e))
    · exact h.2 (hit j i v h.1 e)
    · exact f.ind x ax i j h.1 k.1 e
  have high := f.bound (fun i => i = x) (fun _ e => e.symm ▸ ax) C
    (fun i u => u.elim (fun t => .inl (inc i t)) (fun h => .inr ⟨x,rfl,h.1⟩)) free
  rw [count_singleton] at high
  have lo := count_disjoint_le (S := U) (T := H) (U := C) (fun _ h => .inl h) (fun _ h => .inr h)
    (fun i u h => f.dis x i ax h.1 (inc i u))
  have cover := count_cover_le (U := D x) (S := L) (T := H)
    (fun i h => (Classical.em (L i)).imp_right fun n => ⟨h,n⟩)
  omega

private theorem inside (f : Family F A W D) (a : count A = 9) (ax : A x)
    (b : count (D x) = 4)
    (rr : ∀ i, R i → W i ∧ ∀ p, D x p → ¬ F.adj p i)
    (ss : ∀ i, S i → W i ∧ into F (D x) i = 1)
    (tt : ∀ i, T i → W i ∧ into F (D x) i = 2)
    (noContact : ∀ {i j}, R i → T j → ¬ F.adj i j)
    (sn : count S + count R = 9) (tn : count T = 2)
    (rn : count R ≤ 2) (cl : ∀ i j, R i → R j → i ≠ j → F.adj i j) :
    13 - 3 * (count R : Int) ≤ edges (cut F S) := by
  let B := D x
  have s (i) (h : S i) : into F B i = 1 := (ss i h).2
  have t (i) (h : T i) : into F B i = 2 := (tt i h).2
  have size (i) (bi : B i) : into F S i ≤ 2 := by
    have h := exchange f a ax b (N F S i) (fun j => j=i) (fun _ k => (ss _ k.1).1)
      (fun u v h k e => f.tf i u v ⟨h.2,e,F.symm k.2⟩)
      (fun u _ h d e => one (A := fun y => B y ∧ F.adj u y)
        (Nat.le_of_eq (s u h.1)) ⟨d,F.symm e⟩ ⟨bi,F.symm h.2⟩)
    rwa [count_singleton] at h
  have sum := rowSum (F := F) (B := B) (S := S) (T := T) b s t
  suffices 3 * (count S : Int) - 18 + 2 * count T ≤ edges (cut F S) by omega
  apply sum
  intro p q bp bq ne
  let P := N F S p
  let Q := N F S q
  have dis (i) (ip : P i) (iq : Q i) : False :=
    ne (one (A := fun y => B y ∧ F.adj i y) (Nat.le_of_eq (s i ip.1))
      ⟨bp,F.symm ip.2⟩ ⟨bq,F.symm iq.2⟩)
  have big : 5 ≤ count P + count Q + count R := by
    have n : (count S : Int) + 4 ≤ (count B : Int)*2 + into F S p + into F S q := by
      have h : over B (fun i => (into F S i : Int)) +
          total (fun i => keep (i=p) 2) + total (fun i => keep (i=q) 2) ≤
          total (fun i => keep (B i) 2) + total (fun i => keep (i=p) (into F S p : Int)) +
            total (fun i => keep (i=q) (into F S q : Int)) := by
        unfold over
        rw [← total_add,← total_add,← total_add,← total_add]
        apply total_le
        intro i
        by_cases ip : i = p
        · subst i; simp [keep,ne,bp,Int.add_comm]
        by_cases iq : i = q
        · subst i; simp [keep,Ne.symm ne,bq,Int.add_comm]
        by_cases bi : B i
        · have := size i bi
          simp [keep,ip,iq,bi]; omega
        · simp [keep,ip,iq,bi]
      rw [swap F B S,constSum (k := 1) (fun i h => Int.ofNat_inj.mpr (s i h)),
        total_keep,total_keep,total_keep,total_keep,total_keep,count_singleton,count_singleton] at h
      omega
    change count B = 4 at b
    change 5 ≤ into F S p + into F S q + count R
    omega
  let Z := fun i => (P i ∨ Q i) ∨ R i
  let K := fun i => N F T p i ∧ F.adj q i
  have noR (i) (u : P i ∨ Q i) (r : R i) : False :=
    u.elim (fun h => (rr i r).2 p bp h.2) (fun h => (rr i r).2 q bq h.2)
  apply cross (P := P) (Q := Q) f.tf
    (fun i j h k e => f.tf p i j ⟨h.2,e,F.symm k.2⟩)
    (fun i j h k e => f.tf q i j ⟨h.2,e,F.symm k.2⟩)
    dis noR cl (size _ bp) (size _ bq) rn big
  intro L sub ind
  let U := fun i => L i ∨ K i
  have miss (i j) (h : L i) (k : K j) (e : F.adj i j) : False := by
    rcases sub i h with (u|v)|r
    · exact f.tf p i j ⟨u.2,e,F.symm k.1.2⟩
    · exact f.tf q i j ⟨v.2,e,F.symm k.2⟩
    · exact noContact r k.1.1 e
  have free : Independent F U := by
    rintro i j (h|h) (g|g)
    · exact ind i j h g
    · exact miss i j h g
    · exact fun e => miss j i g h (F.symm e)
    · exact fun e => f.tf p i j ⟨h.1.2,e,F.symm g.1.2⟩
  let two := fun i => i = p ∨ i = q
  have n2 := count_cover_le (U := two) (S := fun i => i=p) (T := fun i => i=q) (fun _ h => h)
  rw [count_singleton,count_singleton] at n2
  have high := exchange f a ax b U two (by
    rintro i (h|h)
    · rcases sub i h with (u|v)|r
      · exact (ss i u.1).1
      · exact (ss i v.1).1
      · exact (rr i r).1
    · exact (tt i h.1.1).1) free (by
      rintro i j (h|k) bj e
      · rcases sub i h with (u|v)|r
        · exact .inl (one (A := fun y => B y ∧ F.adj i y) (Nat.le_of_eq (s i u.1))
            ⟨bj,F.symm e⟩ ⟨bp,F.symm u.2⟩)
        · exact .inr (one (A := fun y => B y ∧ F.adj i y) (Nat.le_of_eq (s i v.1))
            ⟨bj,F.symm e⟩ ⟨bq,F.symm v.2⟩)
        · exact ((rr i r).2 j bj e).elim
      · have n := count_disjoint_le (S := fun j => j=p) (T := fun j => j=q) (U := two)
          (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h u => ne (h.symm.trans u))
        rw [count_singleton,count_singleton] at n
        exact same (X := two) (Y := fun j => B j ∧ F.adj i j)
          (fun _ h => h.elim (fun e => e.symm ▸ (show B p ∧ F.adj i p from ⟨bp,F.symm k.1.2⟩))
            (fun e => e.symm ▸ (show B q ∧ F.adj i q from ⟨bq,F.symm k.2⟩)))
          (Nat.le_trans (Nat.le_of_eq (t i k.1.1)) n) j ⟨bj,F.symm e⟩)
  have lo := count_disjoint_le (U := U) (S := L) (T := K)
    (fun _ h => .inl h) (fun _ h => .inr h) (by
      intro i h k
      have := t i k.1.1
      rcases sub i h with (u|v)|r
      · have := s i u.1; omega
      · have := s i v.1; omega
      · exact (rr i r).2 p bp k.1.2)
  change count L + count K ≤ 3
  omega

/-- The sparse-base cost improvement for one four. -/
theorem costThree (f : Family F A W D) (a : count A = 9) (z : count W = 11)
    (ax : A x) (b : count (D x) = 4) (few : edges (cut F W) ≤ 16) :
    3 ≤ cost F W (D x) := by
  apply Int.le_of_not_gt
  intro bad
  let B := D x
  change count B = 4 at b
  change cost F W B < 3 at bad
  let U := fun i => W i ∧ into F B i ≤ 1
  let T := fun i => W i ∧ 1 < into F B i
  let R := fun i => W i ∧ into F B i = 0
  let S := fun i => W i ∧ into F B i = 1
  have part1 (i) : W i ↔ U i ∨ T i := ⟨fun w =>
    ((Classical.em (into F B i ≤ 1)).imp_right Nat.lt_of_not_ge).imp
      (fun t => ⟨w,t⟩) (fun t => ⟨w,t⟩),fun h => h.elim And.left And.left⟩
  have part2 (i) : U i ↔ S i ∨ R i := by
    unfold U S R
    exact ⟨fun h => by have := h.2; by_cases k : into F B i = 1
                       · exact .inl ⟨h.1,k⟩
                       · exact .inr ⟨h.1,by omega⟩,
      fun h => h.elim (fun u => ⟨u.1,Nat.le_of_eq u.2⟩) (fun u => ⟨u.1,by omega⟩)⟩
  have du (i) (u : U i) (t : T i) : False := Nat.not_lt_of_ge u.2 t.2
  have ds (i) (s : S i) (r : R i) : False := Nat.zero_ne_one (r.2.symm.trans s.2)
  have w := number du part1
  have sr := number ds part2
  have enough : (count W : Int) ≤ (count U : Int) + cost F W B := keep_single_cost F W B
  have rr (i) (r : R i) : W i ∧ ∀ p, B p → ¬ F.adj p i := by
    refine ⟨r.1,?_⟩
    intro p bp e
    have h : 0 < into F B i := by
      have c := count_mono (S := fun j => j=p) (T := fun j => B j ∧ F.adj i j)
        (fun _ eq => eq.symm ▸ (show B p ∧ F.adj i p from ⟨bp,F.symm e⟩))
      rw [count_singleton] at c
      exact c
    exact Nat.ne_of_gt h r.2
  have clique (i j) (ri : R i) (rj : R j) (ne : i ≠ j) : F.adj i j := by
    apply Classical.byContradiction
    intro off
    let C := fun z => z=i ∨ z=j
    have sub (k) (h : C k) : R k := h.elim (fun e => e.symm ▸ ri) (fun e => e.symm ▸ rj)
    have high := exchange f a ax b C (fun _ => False) (fun k h => (sub k h).1)
      (by
        rintro _ _ (rfl|rfl) (rfl|rfl)
        · exact F.loopless _
        · exact off
        · exact fun e => off (F.symm e)
        · exact F.loopless _)
      (fun k p h d e => (rr k (sub k h)).2 p d e)
    rw [count_empty (fun _ h => h)] at high
    exact ne (one high (.inl rfl) (.inr rfl))
  have rn : count R ≤ 2 := w1 f.tf (fun L s i => by
    have h := exchange f a ax b L (fun _ => False) (fun j t => (s j t).1) i
      (fun k p h d e => (rr k (s k h)).2 p d e)
    rw [count_empty (fun _ h => h)] at h
    exact h)
  have bound (L) (s : ∀ i, L i → W i) (ind : Independent F L) : count L ≤ 4 := by
    have := f.base L s ind
    omega
  have miss : 0 < count R := by
    have total := sumCap (S := B) (f := fun i => (into F S i : Int)) (k := 2)
      (fun i bi => by
        have h := exchange f a ax b (N F S i) (fun j => j=i) (fun _ h => h.1.1)
          (fun u v h k e => f.tf i u v ⟨h.2,e,F.symm k.2⟩)
          (fun u _ h d e => one (A := fun y => B y ∧ F.adj u y)
            (Nat.le_of_eq h.1.2) ⟨d,F.symm e⟩ ⟨bi,F.symm h.2⟩)
        rw [count_singleton] at h
        exact Int.ofNat_le.mpr h)
    rw [swap F B S,constSum (k := 1) (fun i h => Int.ofNat_inj.mpr h.2)] at total
    omega
  have deg (i) (r : R i) : count U ≤ 9 ∧ into F U i = 4 ∧ ∀ j, T j → ¬ F.adj i j := by
    obtain ⟨A',ax',n',f'⟩ := missRestrict f x ax r.1 (rr i r).2
    have eq : (fun y => x = x ∧ D x y) = B := funext fun _ => propext ⟨And.right,fun h => ⟨rfl,h⟩⟩
    have high := saturatedSingles f' ax' (by rw [eq]; omega)
    rw [eq] at high
    have le := count_mono (S := remote F U i)
      (T := fun j => remote F W i j ∧ into F B j ≤ 1)
      (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    have c := remote_count F (W := U) (x := i) ((part2 i).mpr (.inr r))
    have l : into F U i ≤ into F W i := count_mono fun _ h => ⟨h.1.1,h.2⟩
    have d := degree_top f.tf bound i
    refine ⟨by omega,by omega,?_⟩
    intro j tj e
    have more : into F U i < into F W i := count_lt (fun _ h => ⟨h.1.1,h.2⟩)
      (v := j) ⟨tj.1,e⟩ (fun h => du j h.1 tj)
    omega
  obtain ⟨i,r⟩ := pick miss
  have := (deg i r).1
  have tn : count T = 2 := by omega
  have tt (j) (t : T j) : W j ∧ into F B j = 2 := by
    have low (u) (_ : W u) : keep (T u) 1 ≤ max 0 ((into F B u : Int) - 1) := by
      unfold keep
      split
      · have := (show T u from by assumption).2
        omega
      · omega
    have eq : over W (fun u => keep (T u) 1) = (count T : Int) := by
      rw [← indicator]
      unfold over
      apply total_congr
      intro k
      by_cases k' : T k <;> simp [keep,k']
      exact k'.1
    have hi : cost F W B ≤ over W (fun u => keep (T u) 1) := by rw [eq]; omega
    have h := tight low hi j t.1
    simp only [keep,if_pos t] at h
    exact ⟨t.1,by omega⟩
  have e := inside (S := S) (T := T) f a ax b rr (fun _ s => s) tt
    (fun ri => (deg _ ri).2.2 _) (by omega) tn rn clique
  have e1 := splitSum (F := F) du part1
  have e2 := splitSum (F := F) ds part2
  rw [constSum (k := 4) (fun j s => Int.ofNat_inj.mpr (deg j s).2.1)] at e2
  have top (X : Set67) (small : count X ≤ 2) : 2 * edges (cut F X) ≤ (count X : Int) := by
    have c := sumCap (S := X) (k := 1) (f := fun j => (into F X j : Int))
      (fun j h => Int.ofNat_le.mpr (twoBound small j h))
    rw [countIntoSum] at c
    omega
  have h := top R rn
  have g := top T (by omega)
  have m := sumIntoMin (F := F) (W := W) (k := 2)
    (fun j h => by have := degree4 f.tf bound h; omega) T (fun _ h => h.1)
  omega


/-- A five together with two fours would force an eleven-position
comparison with at most fourteen edges. -/
theorem noFiveTwoFours (dense : ∀ {G U}, Seventeen.Base G U → 40 ≤ edges (cut G U)) :
    Excludes 9 11 4 [(1,3)] := by
  intro F A W D f a z b n mem shape
  have band := Five.edgeBand f a z shape
  obtain ⟨I,J,ij,ja,bi,nj,five,four,_⟩ := shape
  simp at mem
  have few : edges (cut F W) ≤ 16 := by omega
  have low : (count I : Int) * (21 - edges (cut F W)) + (count J : Int) * 3 ≤
      over A (fun i => cost F W (D i)) := by
    rw [← total_keep,← total_keep,← total_add]
    apply total_le
    intro i
    by_cases h : I i
    · have ax := ja i (ij i h)
      have := Five.rootedCost dense f a z ax (five i h)
      simp only [keep,if_pos h,if_pos (ij i h),if_pos ax]
      omega
    by_cases j : J i
    · have ax := ja i j
      have := costThree f a z ax (four i j h) few
      simp only [keep,if_neg h,if_pos j,if_pos ax]
      omega
    · simp only [keep,if_neg h,if_neg j]
      have := cost_nonneg F W (D i)
      split <;> omega
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  rw [bi,mem.1] at low
  omega

/-- Only four simultaneous groups of four remain at (9,11). -/
def PairTest11 : Prop :=
  ∀ {M : Host} {A W : Set67} {D : V → Set67}, PairTested M A W D →
    (∀ u v, M.adj u v → W u ∨ W v) → count A = 9 → count W = 11 →
    15 ≤ edges (cut M W) → edges (cut M W) ≤ 18 →
    (∀ x, A x → count (D x) = 4 → 2 ≤ cost M W (D x)) →
    (edges (cut M W) ≤ 16 → ∀ x, A x → count (D x) = 4 → 3 ≤ cost M W (D x)) →
    ¬ ExactShape A D 4 0 4

theorem excludes (dense : ∀ {G U}, Seventeen.Base G U → 40 ≤ edges (cut G U))
    (test : PairTest11) : Excludes 9 11 4 [(2,2),(1,3),(0,4)] := by
  intro F A W D f a z b n m shape
  rcases List.mem_cons.mp m with e|m
  · exact Five.noTwoFives dense f a z b n (List.mem_cons.mpr (.inl e)) shape
  rcases List.mem_cons.mp m with e|m
  · exact noFiveTwoFours dense f a z b n (List.mem_cons.mpr (.inl e)) shape
  simp at m
  obtain ⟨rfl,rfl⟩ := m
  have le : cut (masks F W) W = cut F W := Graph.ext
    (fun _ _ h => ⟨h.1.2,h.2⟩) (fun _ _ h => ⟨⟨.inl h.2.1,h.1⟩,h.2⟩)
  have eq (i : V) : cost (masks F W) W (D i) = cost F W (D i) := by
    unfold cost over
    apply total_congr
    intro j
    by_cases wj : W j
    · have sameMask : into (masks F W) (D i) j = into F (D i) j := Nat.le_antisymm
        (count_mono (fun _ h => ⟨h.1,h.2.2⟩))
        (count_mono (fun _ h => ⟨h.1,.inl wj,h.2⟩))
      simp only [sameMask]
    · simp [keep,wj]
  have band := Five.edgeBand f a z shape
  apply test (projectPair f) (fun _ _ h => h.1) a z _ _ _ _ shape
  · rw [le]; exact band.1
  · rw [le]; omega
  · intro i h fo
    rw [eq]
    have := nearFullCost f i h (by omega)
    omega
  · rw [le]
    intro few i h fo
    rw [eq]
    exact costThree f a z h fo few

end Erdos151.Order67.Private41.Cheap
