import order67_lean.exterior41.Exterior41

/-! Small triangle-free Ramsey bounds on arbitrary subsets of the host. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

def ramsey : Nat → Nat
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 9
  | 5 => 14
  | 6 => 18
  | _ => 0

namespace Ramsey
variable {F : Host} {P : Set67} {k : Nat}

def Bound (F : Host) (P : Set67) (k : Nat) : Prop :=
  ∀ S, (∀ x, S x → P x) → Independent F S → count S ≤ k

def Upper (F : Host) (k n : Nat) : Prop :=
  ∀ S, Bound F S k → count S ≤ n

def far (F : Host) (P : Set67) (x y : V) : Prop := P y ∧ y ≠ x ∧ ¬ F.adj x y
def link (F : Host) (P : Set67) (x y : V) : Prop := P y ∧ F.adj x y

theorem split_size {x : V} (hx : P x) (F : Host) :
    count (far F P x) + into F P x + 1 = count P := by
  let T := fun y => P y ∧ y ≠ x
  have h : count (far F P x) + into F P x = count T := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩)
        (fun _ h => ⟨h.1,fun e => F.loopless x (e ▸ h.2)⟩) (fun _ h a => h.2.2 a.2)
    · apply count_cover_le
      intro y hy
      by_cases e : F.adj x y
      · exact .inr ⟨hy.1,e⟩
      · exact .inl ⟨hy.1,hy.2,e⟩
  rw [h, ← count_singleton x]
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.symm ▸ hx) (fun _ h => h.2)
  · exact count_cover_le fun _ h => (Classical.em _).symm.imp_left (fun n => ⟨h,n⟩)

theorem shrink (b : Bound F P (k+1)) {x : V} (hx : P x) : Bound F (far F P x) k := by
  intro A sub ind
  let B := fun y => A y ∨ y = x
  have c : Independent F B := by
    rintro i j (hi|rfl) (hj|rfl)
    · exact ind i j hi hj
    · exact fun e => (sub _ hi).2.2 (F.symm e)
    · exact (sub _ hj).2.2
    · exact F.loopless _
  have le := b B (fun y h => h.elim (fun a => (sub y a).1) (fun e => e.symm ▸ hx)) c
  have z := count_disjoint_le (S := A) (T := fun y => y = x) (U := B)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h => (sub _ h).2.1)
  rw [count_singleton] at z
  omega

theorem deg_upper (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P k) (x : V) :
    into F P x ≤ k :=
  b (link F P x) (fun _ e => e.1)
    (fun i j hi hj e => tf x i j ⟨hi.2,e,F.symm hj.2⟩)

theorem deg_lower {n : Nat} (prev : Upper F k n) (b : Bound F P (k+1))
    {x : V} (hx : P x) : count P ≤ into F P x + n + 1 := by
  have := split_size hx F
  have := prev _ (shrink b hx)
  omega

theorem member (pos : 0 < count P) : ∃ x, P x := by
  apply Classical.byContradiction
  intro h
  exact Nat.ne_of_gt pos (count_empty fun x a => h ⟨x,a⟩)

theorem step {n : Nat} (tf : ∀ i j k, ¬ Tri F i j k) (prev : Upper F k n) :
    Upper F (k+1) (n+k+2) := by
  intro S b
  by_cases z : 0 < count S
  · obtain ⟨x,hx⟩ := member z
    have := deg_lower prev b hx
    have := deg_upper tf b x
    omega
  · omega

theorem two (F : Host) : Upper F 0 0 := by
  intro S b
  by_cases pos : 0 < count S
  · obtain ⟨x,hx⟩ := member pos
    have m := b (fun y => y = x) (fun _ h => h.symm ▸ hx)
      (by rintro i j rfl rfl; exact F.loopless _)
    rw [count_singleton] at m
    omega
  · omega

theorem three (tf : ∀ i j k, ¬ Tri F i j k) : Upper F 2 5 :=
  step tf (step tf (two F))

theorem mass_edges (F : Host) (P : Set67) : mass F P P = 2 * edges (cut F P) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro x
  by_cases h : P x
  · simp [keep,h,inside_degree h]
  · have z : degree (cut F P) x = 0 := count_empty fun _ e => h e.2.1
    simp [keep,h,z]

theorem four (tf : ∀ i j k, ¬ Tri F i j k) : Upper F 3 8 := by
  intro S b
  have n := step tf (three tf) S b
  by_cases z : count S = 9
  · have eq : mass F S S = (count S : Int) * 3 := by
      rw [← total_keep]
      apply total_congr
      intro x
      by_cases h : S x
      · have := deg_lower (three tf) b h
        have := deg_upper tf b x
        rw [show into F S x = 3 by omega]; rfl
      · simp [keep,h]
    rw [mass_edges,z] at eq
    omega
  · omega

theorem five (tf : ∀ i j k, ¬ Tri F i j k) : Upper F 4 13 := step tf (four tf)


/-! For a triangle-free induced graph on P let D denote twice its edge count.
Deleting a closed neighbourhood leaves D minus twice the sum of the
neighbours' degrees. Summing this identity yields the deficiency inequality.
Equalities pass back to every vertex. -/

theorem degree_cut_off {x : V} (h : ¬ P x) (F : Host) :
    degree (cut F P) x = 0 := count_empty (fun _ e => h e.2.1)

theorem far_identity (tf : ∀ i j k, ¬ Tri F i j k) {x : V} (hx : P x) :
    mass F P P = mass F (far F P x) (far F P x) + 2 * mass F (link F P x) P := by
  let A := far F P x
  let B := link F P x
  have l : mass F P P = mass F A A + mass F B P + mass F A B + (into F P x : Int) := by
    have sp (y : V) (hy : A y) : into F A y + into F B y = into F P y := by
      apply Nat.le_antisymm
      · exact count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩) (fun _ t => ⟨t.1.1,t.2⟩)
          (fun _ t u => t.1.2.2 u.1.2)
      · apply count_cover_le
        intro z h
        by_cases a : F.adj x z
        · exact .inr ⟨⟨h.1,a⟩,h.2⟩
        · exact .inl ⟨⟨h.1,fun e => hy.2.2 (F.symm (e ▸ h.2)),a⟩,h.2⟩
    have eq := total_keep (fun i => i = x) (into F P x : Int)
    rw [count_singleton] at eq
    change _ = 1 * _ at eq
    rw [Int.one_mul] at eq
    unfold mass
    rw [← eq,← total_add,← total_add,← total_add]
    apply total_congr
    intro y
    by_cases yy : y = x
    · subst y
      simp [A,B,far,link,keep,hx,F.loopless]
    by_cases p : P y
    · by_cases e : F.adj x y
      · simp [A,B,far,link,keep,p,yy,e]
      · have t : A y := ⟨p,yy,e⟩
        have s : ¬ B y := fun h => e h.2
        simp [keep,t,s,p,yy]
        have := sp y t
        omega
    · simp [A,B,far,link,keep,p,yy]
  have r : mass F B P = mass F B A + (into F P x : Int) := by
    change _ = _ + (count B : Int)
    unfold mass
    rw [← indicator, ← total_add]
    apply total_congr
    intro y
    by_cases h : B y
    · have sp : into F A y + count (fun z => z = x) = into F P y := by
        apply Nat.le_antisymm
        · exact count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩)
            (fun _ t => t.symm ▸ (show P x ∧ F.adj y x from ⟨hx,F.symm h.2⟩))
            (fun _ t => t.1.2.1)
        · apply count_cover_le
          intro z a
          by_cases e : z = x
          · exact .inr e
          · exact .inl ⟨⟨a.1,e,fun f => tf x y z ⟨h.2,a.2,F.symm f⟩⟩,a.2⟩
      rw [count_singleton] at sp
      simp [keep,h]
      omega
    · simp [keep,h]
  rw [mass_symm F A B] at l
  change _ = mass F A A + 2 * mass F B P
  omega

theorem total_nonneg {f : V → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ total f := by
  rw [← total_zero]
  exact total_le h

theorem pointwise_zero {f : V → Int} (h : ∀ x, 0 ≤ f x) (zero : total f = 0) (x : V) :
    f x = 0 := by
  have p : total (fun y => keep (y = x) (f x)) ≤ total f := by
    apply total_le
    intro y
    by_cases e : y = x
    · simp [e,keep]
    · simpa [e,keep] using h y
  rw [total_keep,count_singleton] at p
  have := h x
  omega

theorem deficiency (tf : ∀ i j k, ¬ Tri F i j k) (P : Set67) (α β : Int)
    (low : ∀ x, P x → α + β * (into F P x : Int) ≤
      mass F (far F P x) (far F P x) + 2 * ((into F P x : Int) * (into F P x : Int))) :
    β * mass F P P ≤ (mass F P P - α) * (count P : Int) ∧
    (β * mass F P P = (mass F P P - α) * (count P : Int) →
      ∀ x, P x → α + β * (into F P x : Int) =
      mass F (far F P x) (far F P x) + 2 * ((into F P x : Int) * (into F P x : Int))) := by
  let Q := cut F P
  let d := fun x => (degree Q x : Int)
  let f := fun x => (mass F P P - α) * keep (P x) 1 +
    2 * (d x * d x - neighbours Q d x) - β * d x
  have local_eq (x : V) (hx : P x) : f x =
      mass F (far F P x) (far F P x) + 2 * ((into F P x : Int) * (into F P x : Int))
        - (α + β * (into F P x : Int)) := by
    have q : neighbours Q d x = mass F (link F P x) P := by
      apply total_congr
      intro y
      by_cases h : P y
      · have e : Q.adj x y ↔ link F P x y :=
          ⟨fun a => ⟨h,a.1⟩,fun a => ⟨a.2,hx,h⟩⟩
        rw [propext e]; unfold d Q; rw [inside_degree h]
      · have no : ¬ Q.adj x y := fun a => h a.2.2
        simp [keep,no,link,h]
    have eq : d x = (into F P x : Int) := by unfold d Q; rw [inside_degree hx]
    dsimp only [f]
    rw [q,eq,show keep (P x) 1 = 1 by simp [keep,hx],Int.mul_one]
    have := far_identity tf hx
    omega
  have nonneg (x : V) : 0 ≤ f x := by
    by_cases hx : P x
    · rw [local_eq x hx]
      exact Int.sub_nonneg_of_le (low _ hx)
    · have dz : d x = 0 := by simp [d,Q,degree_cut_off hx]
      have off : neighbours Q d x = 0 := by
        rw [← total_zero]
        exact total_congr (fun y => by simp [keep,show ¬ Q.adj x y from fun a => hx a.2.1])
      simp [f,keep,hx,dz,off]
  have total_d : total d = mass F P P := by
    rw [mass_edges,← twice_edges,← sum_degree]
  have total_f : total f = (mass F P P - α) * (count P : Int) - β * mass F P P := by
    unfold f
    rw [total_sub,total_add,total_mul,total_mul,total_mul,total_sub,indicator,balance,total_d]
    simp [d]
  constructor
  · have z := total_nonneg nonneg
    rw [total_f] at z
    omega
  · intro eq x hx
    have z := pointwise_zero nonneg (by rw [total_f,eq,Int.sub_self]) x
    rw [local_eq x hx] at z
    omega

theorem uniform_lo (F : Host) (P : Set67) (d : Int)
    (lo : ∀ x, P x → d ≤ (into F P x : Int)) :
    (count P : Int) * d ≤ mass F P P := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases h : P x
  · simpa [keep,h] using lo x h
  · simp [keep,h]

theorem small {n : Nat} (prev : Upper F k n) (b : Bound F P (k+1)) :
    (count P : Int) * (count P - (n : Int) - 1) ≤ mass F P P := by
  apply uniform_lo
  intro x h
  have := deg_lower prev b h
  omega

theorem tiny (b : Bound F P 2) (n : count P = 3) : 2 ≤ mass F P P := by
  have e : ∃ x y, P x ∧ P y ∧ F.adj x y := by
    apply Classical.byContradiction
    intro no
    have := b P (fun _ h => h) (fun x y p q a => no ⟨x,y,p,q,a⟩)
    omega
  obtain ⟨x,y,p,q,a⟩ := e
  have h : 1 ≤ into F P x := by
    have m : count (fun i => i = y) ≤ into F P x :=
      count_mono (fun _ t => t.symm ▸ (show P y ∧ F.adj x y from ⟨q,a⟩))
    rw [count_singleton] at m
    exact m
  have l : total (fun i => keep (i = x) 1) ≤ mass F P P := by
    apply total_le
    intro i
    by_cases t : i = x
    · subst i
      simp [keep,p]; omega
    · simp [keep,t]
      split <;> omega
  rw [indicator,count_singleton] at l
  rw [mass_edges] at l ⊢
  omega

theorem seven (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P 3) (n : count P = 7) :
    12 ≤ mass F P P := by
  have a := three tf
  have t := step tf (two F)
  suffices 0 * mass F P P ≤ (mass F P P - 12) * (count P : Int) by
    rw [n] at this
    omega
  apply (deficiency tf P 12 0 _).1
  intro x h
  have := deg_upper tf b x
  have := deg_lower a b h
  have := split_size h F
  have di := shrink b h
  have m := small t di
  have alt : into F P x = 1 ∨ into F P x = 2 ∨ into F P x = 3 := by omega
  rcases alt with d | d | d
  · rw [show count (far F P x) = 5 by omega] at m
    rw [d]; omega
  · rw [show count (far F P x) = 4 by omega] at m
    rw [d]; omega
  · have := tiny di (by omega)
    rw [d]; omega

theorem eight (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P 3) (n : count P = 8) :
    20 ≤ mass F P P := by
  suffices 4 * mass F P P ≤ (mass F P P - 10) * (count P : Int) by
    rw [n] at this
    omega
  apply (deficiency tf P 10 4 _).1
  intro x h
  have := deg_upper tf b x
  have := deg_lower (three tf) b h
  have := split_size h F
  have m := small (step tf (two F)) (shrink b h)
  have alt : into F P x = 2 ∨ into F P x = 3 := by omega
  rcases alt with d | d
  · rw [show count (far F P x) = 5 by omega] at m
    rw [d]; omega
  · rw [show count (far F P x) = 4 by omega] at m
    rw [d]; omega

theorem twelve (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P 4) (n : count P = 12) :
    40 ≤ mass F P P ∧
    (mass F P P = 40 → ∀ x, P x →
      (into F P x = 3 ∧ mass F (link F P x) P = 10) ∨
      (into F P x = 4 ∧ mass F (link F P x) P = 14)) := by
  have alt (x : V) (hx : P x) : into F P x = 3 ∨ into F P x = 4 := by
    have := deg_upper tf b x
    have := deg_lower (four tf) b hx
    omega
  have m := deficiency tf P 20 6 (by
    intro x h
    have := split_size h F
    rcases alt x h with d | d
    · have := eight tf (shrink b h) (by omega)
      rw [d]; omega
    · have := seven tf (shrink b h) (by omega)
      rw [d]; omega)
  rw [n] at m
  refine ⟨by omega,?_⟩
  intro eq x h
  have eqn := m.2 (by omega) x h
  have := far_identity tf h
  rcases alt x h with d | d
  · exact .inl ⟨d,by rw [d] at eqn; omega⟩
  · exact .inr ⟨d,by rw [d] at eqn; omega⟩

theorem eighteen (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P 5) (n : count P = 18) :
    ∀ x, P x → into F P x = 5 ∧ count (far F P x) = 12 ∧
    mass F (far F P x) (far F P x) = 40 := by
  have hi := deg_upper tf b
  have alt (x : V) (h : P x) : into F P x = 4 ∨ into F P x = 5 := by
    have := deg_lower (five tf) b h
    have := hi x
    omega
  have m := deficiency tf P 60 6 (by
    intro x h
    have := split_size h F
    rcases alt x h with d | d
    · have q := small (four tf) (shrink b h)
      rw [show count (far F P x) = 13 by omega] at q
      rw [d]; omega
    · have := (twelve tf (shrink b h) (by omega)).1
      rw [d]; omega)
  rw [n] at m
  let f := fun x => keep (P x) 5 - keep (P x) (into F P x : Int)
  have nonneg (x : V) : 0 ≤ f x := by
    have := hi x
    by_cases h : P x <;> simp [f,h,keep]
    omega
  have z : total f = (count P : Int) * 5 - mass F P P := by
    unfold f
    rw [total_sub,total_keep]; rfl
  rw [n] at z
  have := total_nonneg nonneg
  intro x h
  have e := pointwise_zero nonneg (by omega) x
  simp [f,keep,h] at e
  have d : into F P x = 5 := by omega
  have := split_size h F
  have eq := m.2 (by omega) x h
  rw [d] at eq
  exact ⟨d,by omega,by omega⟩

/-- B(x) consists of the non-neighbours sharing exactly one neighbour with x. -/
def B (F : Host) (P : Set67) (x y : V) : Prop :=
  far F P x y ∧ into F (link F P x) y = 1

def overlap (A C : Set67) : Set67 := fun z => A z ∧ C z

theorem common_symm (F : Host) (P : Set67) (x y : V) :
    into F (link F P x) y = into F (link F P y) x :=
  Nat.le_antisymm (count_mono fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    (count_mono fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)

theorem B_symm {x y : V} (hx : P x) (h : B F P x y) : B F P y x :=
  ⟨⟨hx,Ne.symm h.1.2.1,fun e => h.1.2.2 (F.symm e)⟩,(common_symm F P y x).trans h.2⟩

theorem overlap_count {C : Set67} (c : ∀ i, C i → P i) (F : Host) (x : V) :
    count (overlap C (link F P x)) = into F C x :=
  Nat.le_antisymm (count_mono fun _ h => ⟨h.1,h.2.2⟩)
    (count_mono fun i h => ⟨h.1,c i h.1,h.2⟩)

theorem far_degree {x y : V} (h : far F P x y) :
    into F (far F P x) y + into F (link F P x) y = into F P y := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩) (fun _ t => ⟨t.1.1,t.2⟩)
      (fun _ t u => t.1.2.2 u.1.2)
  · apply count_cover_le
    intro z q
    by_cases a : F.adj x z
    · exact .inr ⟨⟨q.1,a⟩,q.2⟩
    · exact .inl ⟨⟨q.1,fun e => h.2.2 (F.symm (e ▸ q.2)),a⟩,q.2⟩

theorem B_mass {C : Set67} {x : V} (sub : ∀ i, C i → far F P x i)
    (deg : ∀ i, far F P x i → into F P i = 5)
    (di : ∀ i, far F P x i → into F (far F P x) i = 3 ∨ into F (far F P x) i = 4) :
    mass F C (far F P x) = (count C : Int) * 3 + (count (overlap C (B F P x)) : Int) := by
  rw [← total_keep,← indicator,← total_add]
  apply total_congr
  intro i
  by_cases h : C i
  · have q := sub i h
    have := far_degree q
    have := deg i q
    have := di i q
    simp [keep,overlap,h,B,q]
    split <;> omega
  · simp [keep,h,overlap]

structure Properties (F : Host) (P : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  deg : ∀ x, P x → into F P x = 5
  size : ∀ x, P x → count (B F P x) = 4
  rows : ∀ x, P x → ∀ i, far F P x i →
      (into F (link F P x) i = 1 ∧ into F (B F P x) i = 2) ∨
      (into F (link F P x) i = 2 ∧ into F (B F P x) i = 1)

theorem properties (tf : ∀ i j k, ¬ Tri F i j k) (b : Bound F P 5) (n : count P = 18) :
    Properties F P := by
  have ext := eighteen tf b n
  have deg (x : V) (h : P x) := (ext x h).1
  have both (x : V) (h : P x) :
      count (B F P x) = 4 ∧ (∀ i, far F P x i →
      (into F (link F P x) i = 1 ∧ into F (B F P x) i = 2) ∨
      (into F (link F P x) i = 2 ∧ into F (B F P x) i = 1)) := by
    obtain ⟨_,s,m⟩ := ext x h
    have local_rows := (twelve tf (shrink b h) s).2 m
    have mass_local {C : Set67} (c : ∀ i, C i → far F P x i) :=
      B_mass c (fun i q => deg i q.1) (fun i q => (local_rows i q).imp And.left And.left)
    constructor
    · have t := mass_local (C := far F P x) (fun _ q => q)
      have a : overlap (far F P x) (B F P x) = B F P x := by
        funext i
        exact propext ⟨And.right,fun q => ⟨q.1,q⟩⟩
      rw [a] at t
      omega
    · intro i q
      have t := mass_local (C := link F (far F P x) i) (fun _ r => r.1)
      have a : overlap (link F (far F P x) i) (B F P x) =
          (fun z => B F P x z ∧ F.adj i z) := by
        funext z
        exact propext ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨z.1.1,z.2⟩,z.1⟩⟩
      rw [a] at t
      change _ = (into F (far F P x) i : Int) * 3 + (into F (B F P x) i : Int) at t
      have := deg i q.1
      have := far_degree q
      have := local_rows i q
      omega
  exact ⟨tf,deg,fun x h => (both x h).1,fun x h => (both x h).2⟩

theorem no_common (tf : ∀ i j k, ¬ Tri F i j k) (P : Set67) {x y : V} (e : F.adj x y) :
    into F (link F P x) y = 0 :=
  count_empty fun i h => tf x y i ⟨e,h.2,F.symm h.1.2⟩

open scoped Classical

theorem row_at_edge (g : Properties F P) {x y : V} (hx : P x) (hy : P y) (e : F.adj x y) :
    count (overlap (B F P x) (B F P y)) + 3 * into F (B F P x) y = 4 := by
  let U := B F P x
  let A := link F P y
  have tr : count (overlap U A) = into F U y :=
    overlap_count (fun _ q => q.1.1) F _
  have orderA : count A = 5 := g.deg _ hy
  have orderU : count U = 4 := g.size _ hx
  have a : mass F A U = (count A : Int) - (count (fun i => i = x) : Int) +
      (count (overlap U A) : Int) := by
    rw [← indicator,← indicator,← indicator,← total_sub,← total_add]
    apply total_congr
    intro i
    by_cases ix : i = x
    · subst i
      have z : into F U x = 0 := count_empty fun _ t => t.1.1.2.2 t.2
      have off : ¬ U x := fun t => t.1.2.1 rfl
      have on : A x := ⟨hx,F.symm e⟩
      simp [keep,z,off,on,overlap]
    by_cases q : A i
    · have f : far F P x i := ⟨q.1,ix,fun t => g.tf x y i ⟨e,q.2,F.symm t⟩⟩
      have := g.rows x hx i f
      simp [keep,q,ix,overlap,U,B,f]
      split <;> omega
    · simp [keep,q,ix,overlap]
  have c : mass F U A = (count U : Int) * 2 - 2 * (count (overlap U A) : Int) -
      (count (overlap U (B F P y)) : Int) := by
    rw [← total_keep,← indicator,← indicator,← total_mul,← total_sub,← total_sub]
    apply total_congr
    intro i
    by_cases q : U i
    · have p := q.1.1
      by_cases u : A i
      · have z : into F A i = 0 := no_common g.tf P u.2
        have off : ¬ B F P y i := fun t => t.1.2.2 u.2
        simp [keep,q,u,z,overlap,off]
      · have f : far F P y i :=
          ⟨p,fun j => q.1.2.2 (j.symm ▸ e),fun t => u ⟨p,t⟩⟩
        have := g.rows y hy i f
        simp only [keep,overlap,q,u,if_true,if_false,true_and]
        change (into F (link F P y) i : Int) = _ - (if B F P y i then 1 else 0)
        by_cases j : B F P y i
        · have := j.2
          rw [if_pos j]; omega
        · have : into F (link F P y) i ≠ 1 := fun t => j ⟨f,t⟩
          rw [if_neg j]; omega
    · simp [keep,q,overlap]
  rw [mass_symm,orderA,count_singleton,tr] at a
  rw [orderU,tr] at c
  change count (overlap U (B F P y)) + 3 * into F U y = 4
  omega

theorem edge_sum (g : Properties F P) {x : V} (hx : P x) :
    mass F (link F P x) (B F P x) = 4 := by
  rw [mass_symm]
  have q : mass F (B F P x) (link F P x) = (count (B F P x) : Int) := by
    rw [← indicator]
    apply total_congr
    intro y
    by_cases h : B F P x y
    · rw [h.2]; rfl
    · simp [keep,h]
  rw [q,g.size x hx]
  rfl

theorem twin (g : Properties F P) {x : V} (hx : P x) :
    ∃ y, P y ∧ x ≠ y ∧ ∀ i, B F P x i → B F P y i := by
  have z : ∃ y, link F P x y ∧ into F (B F P x) y = 0 := by
    apply Classical.byContradiction
    intro no
    have m : (count (link F P x) : Int) ≤ mass F (link F P x) (B F P x) := by
      rw [← indicator]
      apply total_le
      intro y
      by_cases h : link F P x y
      · have : into F (B F P x) y ≠ 0 := fun e => no ⟨y,h,e⟩
        simp [keep,h]
        omega
      · simp [keep,h]
    rw [edge_sum g hx,show count (link F P x) = 5 from g.deg _ hx] at m
    omega
  obtain ⟨y,hy,z⟩ := z
  refine ⟨y,hy.1,fun e => F.loopless y (e ▸ hy.2),?_⟩
  intro i q
  apply Classical.byContradiction
  intro off
  have lt := count_lt (S := overlap (B F P x) (B F P y)) (T := B F P x)
    (fun _ h => h.1) q (fun h => off h.2)
  have := row_at_edge g hx hy.1 hy.2
  have := g.size _ hx
  omega

/-- Equality at 18 would force the overlap of the two B-sets at each edge
to be 4 or 1. Every vertex has a twin with the same B-set, so a singleton
overlap is impossible. Yet the sum of the edge terms at a vertex is 4. -/
theorem six (tf : ∀ i j k, ¬ Tri F i j k) : Upper F 5 17 := by
  intro S b
  apply Classical.byContradiction
  intro big
  obtain ⟨P,sub,n⟩ := select (P := S) (k := 18) (by omega)
  have g := properties tf (P := P) (fun A incl => b A (fun x h => sub x (incl x h))) n
  obtain ⟨x,hx⟩ := member (P := P) (by omega)
  have pick : ∃ y, link F P x y ∧ 0 < into F (B F P x) y := by
    apply Classical.byContradiction
    intro no
    have m : mass F (link F P x) (B F P x) = 0 := by
      rw [← total_zero]
      apply total_congr
      intro y
      by_cases h : link F P x y
      · have z : ¬ 0 < into F (B F P x) y := fun e => no ⟨y,h,e⟩
        simp [keep,h,Nat.eq_zero_of_not_pos z]
      · simp [keep,h]
    rw [edge_sum g hx] at m
    omega
  obtain ⟨y,hy,pos⟩ := pick
  have a := row_at_edge g hx hy.1 hy.2
  let T := overlap (B F P x) (B F P y)
  have size : count T = 1 := by unfold T; omega
  obtain ⟨i,hi⟩ := member (P := T) (by omega)
  obtain ⟨j,pj,ne,same⟩ := twin g hi.1.1.1
  have hj : T j := ⟨B_symm pj (same _ (B_symm hx hi.1)),
    B_symm pj (same _ (B_symm hy.1 hi.2))⟩
  exact ne (one (A := T) (Nat.le_of_eq size) hi hj)

end Ramsey

open Ramsey

theorem independent_of_size {F : Host} (tf : ∀ i j k, ¬ Tri F i j k)
    (P : Set67) (k : Nat) (hk : 1 ≤ k) (le : k ≤ 6)
    (large : ramsey k ≤ count P) :
    ∃ A : Set67, (∀ x, A x → P x) ∧ count A = k ∧ Independent F A := by
  have big : ∃ S, (∀ x, S x → P x) ∧ k ≤ count S ∧ Independent F S := by
    apply Classical.byContradiction
    intro no
    have b : Bound F P (k-1) := by
      intro S sub ind
      have : ¬ k ≤ count S := fun h => no ⟨S,sub,h,ind⟩
      omega
    have alt : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases alt with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ramsey] at large
    · have := two F P b; omega
    · have := step tf (two F) P b; omega
    · have := three tf P b; omega
    · have := four tf P b; omega
    · have := five tf P b; omega
    · have := six tf P b; omega
  obtain ⟨S,sub,h,ind⟩ := big
  obtain ⟨A,t,m⟩ := select h
  exact ⟨A,fun i a => sub _ (t i a),m,fun i j a b => ind i j (t _ a) (t _ b)⟩

end Erdos151.Order67.Weighted27
