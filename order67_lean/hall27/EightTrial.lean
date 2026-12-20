import order67_lean.hall27.EightDensity

/-! The seventeen-position density test reduces to two independent triples
on eight positions. Only their masks on those positions are needed.
We count a cross edge when some demand has just one possible witness. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
namespace Eight

variable {F : Host} {W D A B P : Set67} {v u a : V}

def canJoin (F : Host) (D : Set67) (i j : V) : Prop :=
  ∀ y, D y → F.adj i y → ¬ F.adj j y

def need (F : Host) (D P C E : Set67) : Prop :=
  ∃ X : Set67, (∀ y, X y → D y) ∧ Independent F X ∧
    (∀ i y, C i → X y → ¬ F.adj i y) ∧ (∀ j y, E j → X y → ¬ F.adj j y) ∧
    (6 ≤ count C + count E + count X ∨
      (5 ≤ count C + count E + count X ∧ ∀ y, X y → ¬ P y))

def forced (F : Host) (D P A B : Set67) (i j : V) : Prop :=
  ∃ C E : Set67, (∀ t, C t → A t) ∧ (∀ t, E t → B t) ∧ need F D P C E ∧
    ∀ x y, C x → E y → canJoin F D x y → x = i ∧ y = j

noncomputable def forcedCount (F : Host) (D P A B : Set67) : Int :=
  total fun i => keep (A i) (count (fun j => B j ∧ forced F D P A B i j) : Int)

structure Trial (F : Host) (D P A B : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  size : count D = 8
  alpha : SmallAlpha F D 3
  p : ∀ i, P i → D i
  two : count P = 2
  independent : Independent F P
  threeA : count A = 3
  threeB : count B = 3
  ad : ∀ i, A i → ¬ D i
  bd : ∀ i, B i → ¬ D i
  ab : ∀ i, A i → ¬ B i
  indA : Independent F A
  indB : Independent F B
  capA : SmallAlpha F (fun y => A y ∨ D y) 4
  capB : SmallAlpha F (fun y => B y ∨ D y) 4
  pair : ∀ C E, (∀ x, C x → A x) → (∀ x, E x → B x) →
    need F D P C E → ∃ i j, C i ∧ E j ∧ canJoin F D i j

/-- An incident edge is guaranteed only for a genuine host. The trial
itself asks just for two disjoint masks in each demand. -/
def Realized (F : Host) (D P A B : Set67) : Prop :=
  ∀ C E, (∀ x, C x → A x) → (∀ x, E x → B x) →
    need F D P C E → ∃ i j, C i ∧ E j ∧ F.adj i j

theorem possible (tf : ∀ i j k, ¬ Tri F i j k) {i j : V} (ij : F.adj i j) :
    canJoin F D i j := fun y _ iy jy => tf i j y ⟨ij,jy,F.symm iy⟩

theorem forced_le (tf : ∀ i j k, ¬ Tri F i j k) (r : Realized F D P A B) :
    forcedCount F D P A B ≤ mass F A B := by
  apply total_le
  intro i
  by_cases ai : A i
  · simp only [keep,if_pos ai]
    apply Int.ofNat_le.mpr
    apply count_mono
    rintro j ⟨bj,C,E,ca,eb,q,f⟩
    obtain ⟨x,y,c,e,xy⟩ := r C E ca eb q
    obtain ⟨rfl,rfl⟩ := f x y c e (possible tf xy)
    exact ⟨bj,xy⟩
  · simp [keep,ai]

/-- Add two disjoint collections of vertices. -/
theorem mass_split (F : Host) (D : Set67) (sep : ∀ i, A i → ¬ B i) :
    mass F (fun i => A i ∨ B i) D = mass F A D + mass F B D := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro i
  by_cases ai : A i
  · simp [keep,ai,sep i ai]
  · by_cases bi : B i <;> simp [keep,ai,bi]

theorem add_sets (F : Host) (sep : ∀ i, A i → ¬ B i) :
    twice (cut F (fun i => A i ∨ B i)) =
      twice (cut F A) + twice (cut F B) + 2 * mass F A B := by
  rw [← mass_self,← mass_self,← mass_self,mass_split _ _ sep,mass_symm F A,
    mass_split _ _ sep,mass_symm F B (fun i => A i ∨ B i),mass_split _ _ sep,mass_symm F B A]
  omega

theorem peel (F : Host) (wv : W v) :
    twice (cut F (fun i => W i ∧ i ≠ v)) + 2*(into F W v : Int) ≤ twice (cut F W) := by
  let R := fun i => W i ∧ i ≠ v
  let P := fun i => i = v
  have eq : (fun i => R i ∨ P i) = W := by
    funext i
    exact propext ⟨fun p => p.elim (fun r => r.1) (fun e => e.symm ▸ wv),
      fun t => (Classical.em (i = v)).symm.imp_left (fun ne => ⟨t,ne⟩)⟩
  have e := add_sets F (A := R) (B := P) (fun _ p => p.2)
  rw [eq,mass_symm] at e
  have one : mass F P R = (into F W v : Int) := by
    have row : into F R v = into F W v :=
      Nat.le_antisymm (count_mono fun _ p => ⟨p.1.1,p.2⟩)
        (count_mono fun _ p => ⟨⟨p.1,fun h => F.loopless v (h ▸ p.2)⟩,p.2⟩)
    have t : mass F P R = total (fun i => keep (i = v) (into F R v : Int)) := by
      apply total_congr
      intro i
      by_cases iv : i = v
      · subst i
        rfl
      · simp [P,keep,iv]
    rw [t,total_keep,count_singleton,row]
    simp
  rw [one,twice_edges (cut F P)] at e
  have n : 0 ≤ edges (cut F P) := Int.natCast_nonneg _
  change twice (cut F R) + _ ≤ _
  omega

/-- Peel both leaves before the centre to count the ten removed edges. -/
theorem peel_star (h : FourStar F W v u a) :
    let M := fun i => ((W i ∧ i ≠ u) ∧ i ≠ a) ∧ i ≠ v
    twice (cut F M) + 20 ≤ twice (cut F W) ∧
      into F (fun i => (W i ∧ i ≠ u) ∧ i ≠ a) v = 2 := by
  have vu : v ≠ u := fun eq => F.loopless u (eq ▸ h.vu)
  have va : v ≠ a := fun eq => F.loopless a (eq ▸ h.va)
  have ua : ¬ F.adj a u := fun f => h.tf v a u ⟨h.va,f,F.symm h.vu⟩
  let W₁ := fun i => W i ∧ i ≠ u
  let W₂ := fun i => W₁ i ∧ i ≠ a
  have wa : W₁ a := ⟨h.right.1,Ne.symm h.ne⟩
  have wv : W₂ v := ⟨⟨h.center.1,vu⟩,va⟩
  have keepA : into F W₁ a = into F W a :=
    Nat.le_antisymm (count_mono fun _ p => ⟨p.1.1,p.2⟩)
      (count_mono fun _ p => ⟨⟨p.1,fun eq => ua (eq ▸ p.2)⟩,p.2⟩)
  have v₁ : into F W₁ v + 1 = into F W v := by
    rw [show into F W₁ v = count (side F W v u) by
      unfold into side L W₁
      rw [show (fun y => (W y ∧ y ≠ u) ∧ F.adj v y) =
        (fun y => (W y ∧ F.adj v y) ∧ y ≠ u) by
          funext y; exact propext (and_right_comm)]]
    exact side_size h.left.1 h.vu
  have v₂ : into F W₂ v + 1 = into F W₁ v := by
    rw [show into F W₂ v = count (side F W₁ v a) by
      unfold into side L W₂
      rw [show (fun y => (W₁ y ∧ y ≠ a) ∧ F.adj v y) =
        (fun y => (W₁ y ∧ F.adj v y) ∧ y ≠ a) by
          funext y; exact propext (and_right_comm)]]
    exact side_size wa h.va
  have first := peel F h.left.1
  have second := peel F wa
  have third := peel F wv
  change twice (cut F W₁) + _ ≤ _ at first
  change twice (cut F W₂) + _ ≤ _ at second
  rw [h.center.2] at v₁
  rw [h.left.2] at first
  rw [keepA,h.right.2] at second
  change twice (cut F (fun i => W₂ i ∧ i ≠ v)) + 20 ≤ _ ∧ into F W₂ v = 2
  omega

theorem realized_of_cap (ad : ∀ i, A i → ¬ D i) (bd : ∀ i, B i → ¬ D i)
    (ab : ∀ i, A i → ¬ B i) (ia : Independent F A) (ib : Independent F B)
    (cap : SmallAlpha F (fun i => A i ∨ B i ∨ D i) 5)
    (strong : SmallAlpha F (fun i => A i ∨ B i ∨ D i ∧ ¬ P i) 4) :
    Realized F D P A B := by
  rintro C E ca eb ⟨X,xd,ind,avoidC,avoidE,big⟩
  apply Classical.byContradiction
  intro no
  let U := fun i => C i ∨ E i ∨ X i
  have left := count_disjoint_le (S := C) (T := fun i => E i ∨ X i) (U := U)
    (fun _ p => .inl p) (fun _ t => .inr t)
    (fun i c t => t.elim (fun e => ab i (ca i c) (eb i e)) (fun x => ad i (ca i c) (xd i x)))
  have right := count_disjoint_le (S := E) (T := X) (U := fun i => E i ∨ X i)
    (fun _ p => .inl p) (fun _ t => .inr t) (fun i e x => bd i (eb i e) (xd i x))
  have good : Independent F U := by
    rintro i j (p|p|p) (q|q|q) f
    · exact ia i j (ca i p) (ca j q) f
    · exact no ⟨i,j,p,q,f⟩
    · exact avoidC i j p q f
    · exact no ⟨j,i,q,p,F.symm f⟩
    · exact ib i j (eb i p) (eb j q) f
    · exact avoidE i j p q f
    · exact avoidC j i q p (F.symm f)
    · exact avoidE j i q p (F.symm f)
    · exact ind i j p q f
  rcases big with b|⟨b,avoid⟩
  · have e := cap U (fun i t => t.imp (ca i) (fun e => e.imp (eb i) (xd i))) good
    omega
  · have e := strong U (fun i t => t.imp (ca i) (fun e => e.imp (eb i)
      (fun x => ⟨xd i x,avoid i x⟩))) good
    omega

def baseSet (F : Host) (W : Set67) (u a : V) := remSet F (remSet F W u) a
def marks (F : Host) (W : Set67) (v u a : V) :=
  L F (fun i => (W i ∧ i ≠ u) ∧ i ≠ a) v

theorem disjoint_sides (h : FourStar F W v u a) (i) (p : side F W u v i) :
    ¬ side F W a v i := by
  have r := rem_count (F := F) h.left.1
  rw [h.left.2,h.size] at r
  have xa := rem_count (F := F) (W := remSet F W u) (x := a)
    ⟨h.right.1,Ne.symm h.ne,fun f => h.tf v u a ⟨h.vu,f,F.symm h.va⟩⟩
  rw [h.base] at xa
  have common : into F (L F W u) a ≤ 1 := by
    have bound : into F (remSet F W u) a + into F (L F W u) a ≤ into F W a :=
      far_neighbors F W u a
    rw [h.right.2] at bound
    omega
  exact fun q => p.2 (one (A := L F (L F W u) a) common
    ⟨p.1,q.1.2⟩ ⟨⟨h.center.1,F.symm h.vu⟩,F.symm h.va⟩)

theorem side_cover (h : FourStar F W v u a) (i)
    (q : side F W u v i ∨ side F W a v i ∨ baseSet F W u a i) :
    ((W i ∧ i ≠ u) ∧ i ≠ a) ∧ i ≠ v := by
  have ua : ¬ F.adj u a := fun e => h.tf v u a ⟨h.vu,e,F.symm h.va⟩
  rcases q with p|p|p
  · exact ⟨⟨⟨p.1.1,fun eq => F.loopless u (eq ▸ p.1.2)⟩,
      fun eq => ua (eq ▸ p.1.2)⟩,p.2⟩
  · exact ⟨⟨⟨p.1.1,fun eq => ua (F.symm (eq ▸ p.1.2))⟩,
      fun eq => F.loopless a (eq ▸ p.1.2)⟩,p.2⟩
  · exact ⟨⟨⟨p.1.1,p.1.2.1⟩,p.2.1⟩,fun eq => p.1.2.2 (eq.symm ▸ F.symm h.vu)⟩

theorem to_trial (h : FourStar F W v u a) :
    let D := baseSet F W u a
    let P := marks F W v u a
    let A := side F W u v
    let B := side F W a v
    Trial F D P A B ∧ Realized F D P A B := by
  intro D P A B
  have ua : ¬ F.adj u a := fun e => h.tf v u a ⟨h.vu,e,F.symm h.va⟩
  have uFar : remSet F W u a := ⟨h.right.1,Ne.symm h.ne,ua⟩
  have cA : count A = 3 := by
    have size := side_size h.center.1 (F.symm h.vu)
    rw [h.left.2] at size
    change count (side F W u v) = 3
    omega
  have cB : count B = 3 := by
    have size := side_size h.center.1 (F.symm h.va)
    rw [h.right.2] at size
    change count (side F W a v) = 3
    omega
  have ad (i) (p : A i) (q : D i) := q.1.2.2 p.1.2
  have bd (i) (p : B i) (q : D i) := q.2.2 p.1.2
  have ab := disjoint_sides h
  have ia : Independent F A := side_ind h.tf
  have ib : Independent F B := side_ind h.tf
  have cap : SmallAlpha F (fun i => A i ∨ B i ∨ D i) 5 :=
    fun U s => h.alpha U (fun i t => (side_cover h i (s i t)).1.1.1)
  have strong : SmallAlpha F (fun i => A i ∨ B i ∨ D i ∧ ¬ P i) 4 := by
    intro U sub ind
    apply rem_small (r := 4) h.center.1 h.alpha U _ ind
    intro i ui
    rcases sub i ui with p|p|⟨q,np⟩
    · exact side_far h.tf h.vu p
    · exact side_far h.tf h.va p
    · have t := side_cover h i (.inr (.inr q))
      exact ⟨t.1.1.1,t.2,fun e => np ⟨t.1,e⟩⟩
  have r : Realized F D P A B := realized_of_cap ad bd ab ia ib cap strong
  refine ⟨⟨h.tf,h.base,rem_small (r := 3) uFar (rem_small (r := 4) h.left.1 h.alpha),
    ?_,(peel_star h).2,?_,cA,cB,ad,bd,ab,ia,ib,?_,?_,?_⟩,r⟩
  · intro i t
    exact ⟨⟨t.1.1.1,t.1.1.2,fun e => h.tf v u i ⟨h.vu,e,F.symm t.2⟩⟩,
      t.1.2,fun e => h.tf v a i ⟨h.va,e,F.symm t.2⟩⟩
  · exact fun i j p q e => h.tf v i j ⟨p.2,e,F.symm q.2⟩
  · intro U sub ind
    apply rem_small (r := 4) h.right.1 h.alpha U _ ind
    intro i ui
    rcases sub i ui with p|p
    · exact ⟨p.1.1,(side_cover h i (.inl p)).1.2,fun e => ab i p ⟨⟨p.1.1,e⟩,p.2⟩⟩
    · exact ⟨p.1.1,p.2⟩
  · intro U sub ind
    apply rem_small (r := 4) h.left.1 h.alpha U _ ind
    intro i ui
    rcases sub i ui with p|p
    · exact ⟨p.1.1,(side_cover h i (.inr (.inl p))).1.1.2,
        fun e => ab i ⟨⟨p.1.1,e⟩,p.2⟩ p⟩
    · exact p.1
  · intro C E ca eb q
    obtain ⟨i,j,c,e,f⟩ := r C E ca eb q
    exact ⟨i,j,c,e,possible h.tf f⟩

/-- Three masks must have a repeated position. Its neighbours in the
base and in the first triple are independent, so the base degree is
at most two. The complement of its closed neighbourhood has order five. -/
theorem Trial.root (t : Trial F D P A B) :
    ∃ x, D x ∧ into F D x = 2 ∧ count (remSet F D x) = 5 ∧
      SmallAlpha F (remSet F D x) 2 ∧
      ∀ y, remSet F D x y → into F (remSet F D x) y = 2 := by
  have localCap (C X : Set67) (ca : ∀ i, C i → A i) (xd : ∀ j, X j → D j)
      (ind : Independent F X) (no : ∀ i j, C i → X j → ¬ F.adj i j) :
      count C + count X ≤ 4 :=
    union_cap t.capA (fun i p => .inl (ca i p)) (fun j q => .inr (xd j q))
      (fun i p q => t.ad i (ca i p) (xd i q))
      (fun i j p q => t.indA i j (ca i p) (ca j q)) ind no
  obtain ⟨x,dx,many⟩ := triple_repeat_eight_core t.tf t.alpha
    (Nat.le_of_eq t.size.symm) localCap t.threeA
  have bound : into F A x + into F D x ≤ 4 :=
    localCap (L F A x) (L F D x) (fun _ p => p.1) (fun _ p => p.1)
      (fun i j p q e => t.tf x i j ⟨p.2,e,F.symm q.2⟩)
      (fun i j p q e => t.tf x i j ⟨p.2,e,F.symm q.2⟩)
  have size := rem_count (F := F) dx
  rw [t.size] at size
  have alpha := rem_small (r := 2) dx t.alpha
  have up := alpha_two t.tf _ alpha
  refine ⟨x,dx,by omega,by omega,alpha,?_⟩
  intro y fy
  have := alpha_step (r := 1) (n := 2) t.tf (alpha_one t.tf) alpha y fy
  omega

end Eight

/-- A finite mask test on two triples. The centre contributes one
additional independent vertex exactly when the base choice misses P. -/
def TripleBound : Prop :=
  ∀ {F D P A B}, Eight.Trial F D P A B →
    30 ≤ edges (cut F D) + mass F A D + mass F B D + Eight.forcedCount F D P A B

theorem star_bound (t : TripleBound) : StarBound := by
  intro F W v u a h
  let D := Eight.baseSet F W u a
  let P := Eight.marks F W v u a
  let A := Eight.side F W u v
  let B := Eight.side F W a v
  obtain ⟨tr,r⟩ : Eight.Trial F D P A B ∧ Eight.Realized F D P A B := Eight.to_trial h
  have target := t tr
  have forced := Eight.forced_le h.tf r
  have sep (i) (ai : A i) (p : B i ∨ D i) := p.elim (tr.ab i ai) (tr.ad i ai)
  have ac := Eight.add_sets F sep
  have bc := Eight.add_sets F tr.bd
  have mid : mass F A (fun i => B i ∨ D i) = mass F A B + mass F A D := by
    rw [mass_symm,Eight.mass_split _ _ tr.bd,mass_symm F B,mass_symm F D]
  rw [mid,bc,twice_edges (cut F D)] at ac
  have left : 0 ≤ twice (cut F A) := Int.natCast_nonneg _
  have right : 0 ≤ twice (cut F B) := Int.natCast_nonneg _
  have deleted := (Eight.peel_star h).1
  have mono : twice (cut F (fun i => A i ∨ B i ∨ D i)) ≤
      twice (cut F (fun i => ((W i ∧ i ≠ u) ∧ i ≠ a) ∧ i ≠ v)) :=
    twice_mono (fun i j e => ⟨e.1,Eight.side_cover h i e.2.1,Eight.side_cover h j e.2.2⟩)
  omega

end Erdos151.Order67.LocalHall
