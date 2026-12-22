import order67_lean.lowerprices.Domain

/-! Counting contact incidences at an independent set consisting of all
bare neighbours and the independent retention. The low bare neighbours have
only four additional bare edges each. -/
namespace Erdos151.Order67.LowerPrices.Anchors
open Reduction Exterior41
open scoped Classical
variable {G : Host} {I L U : Set67}
variable {S : Set67} {v x : V}
private theorem bare_rev {x y : V} (e : Bare G x y) : Bare G y x :=
  ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩

private theorem indep_bare (G : Host) (v : V) : Independent G (Bare G v) :=
  fun _ _ a b e => a.2 ⟨_,G.symm b.1,G.symm e⟩

private theorem join {A U : Set67} (cap : Cap G)
    (a : Independent G A) (u : Independent G U) (dis : ∀ y, A y → ¬ U y)
    (cross : ∀ y z, A y → U z → ¬ Bare G y z) : count A + count U ≤ 13 := by
  apply Nat.le_trans (count_disjoint_le (U := fun x => A x ∨ U x)
    (fun _ h => Or.inl h) (fun _ h => Or.inr h) dis)
  apply cap
  constructor
  · rintro i (ai|ui) j (aj|uj) l (al|ul) t
    · exact a i j ai aj t.1
    · exact a i j ai aj t.1
    · exact a l i al ai t.2.2
    · exact u j l uj ul t.2.1
    · exact a j l aj al t.2.1
    · exact u l i ul ui t.2.2
    · exact u i j ui uj t.1
    · exact u i j ui uj t.1
  · rintro i (ai|ui) j (aj|uj) e
    · exact a i j ai aj e.1
    · exact cross _ _ ai uj e
    · exact cross _ _ aj ui (bare_rev e)
    · exact u i j ui uj e.1

private def bounded (G : Host) (S : Set67) (n : Nat) : Prop :=
  ∀ U, (∀ x, U x → S x) → Independent G U → count U ≤ n

private def anti (G : Host) (S : Set67) (x : V) : Set67 :=
  fun y => S y ∧ y ≠ x ∧ ¬ G.adj x y

private theorem splitSize (G : Host) (S : Set67) (x : V) :
    count S ≤ 1 + into G S x + count (anti G S x) := by
  let T := fun y => y = x ∨ (S y ∧ G.adj x y)
  have left : count T ≤ count (fun y => y = x) + into G S x := count_cover_le fun _ h => h
  have right : count S ≤ count T + count (anti G S x) := by
    apply count_cover_le
    intro y sy
    by_cases e : y = x
    · exact Or.inl (Or.inl e)
    by_cases a : G.adj x y
    · exact Or.inl (Or.inr ⟨sy,a⟩)
    exact Or.inr ⟨sy,e,a⟩
  rw [count_singleton] at left
  omega

private theorem antiBound {n : Nat} (h : bounded G S (n+1)) (sx : S x) :
    bounded G (anti G S x) n := by
  intro U sub ind
  let T := fun y => y = x ∨ U y
  have big : count U < count T :=
    count_lt (fun _ a => Or.inr a) (Or.inl rfl : T x) (fun u => (sub x u).2.1 rfl)
  have sm : count T ≤ n + 1 := by
    apply h
    · rintro y (rfl|u)
      · exact sx
      exact (sub y u).1
    · rintro y z (rfl|a) (rfl|b) e
      · exact G.loopless _ e
      · exact (sub z b).2.2 e
      · exact (sub y a).2.2 (G.symm e)
      · exact ind _ _ a b e
  omega

private theorem empty (h : bounded G S 0) : count S = 0 := by
  apply count_empty
  intro x sx
  have a := h (fun y => y = x) (fun _ e => e.symm ▸ sx)
    (by rintro i j rfl rfl; exact G.loopless _)
  rw [count_singleton] at a
  omega

private theorem tfBound {n m : Nat} (b : bounded G S n)
    (tf : WitnessCore.TriangleFreeOn G S)
    (sub : ∀ x, S x → count (anti G S x) ≤ m) :
    count S ≤ 1+n+m := by
  by_cases has : ∃ x, S x
  · obtain ⟨x,sx⟩ := has
    have a : into G S x ≤ n := b _ (fun _ h => h.1)
      (fun y t sy st edge => tf x y t sx sy.1 st.1 ⟨sy.2,edge,G.symm st.2⟩)
    have := sub x sx
    have := splitSize G S x
    omega
  · rw [count_empty (fun x sx => has ⟨x,sx⟩)]
    omega

private theorem tfOne (b : bounded G S 1) (tf : WitnessCore.TriangleFreeOn G S) :
    count S ≤ 2 := tfBound (m := 0) b tf (fun _ sx => Nat.le_of_eq (empty (antiBound b sx)))

private theorem tfTwo (b : bounded G S 2) (tf : WitnessCore.TriangleFreeOn G S) :
    count S ≤ 5 := tfBound (m := 2) b tf (fun _ sx =>
      tfOne (antiBound b sx) (fun i j l ai aj al => tf i j l ai.1 aj.1 al.1))

private theorem fourOne (h4 : K4Free G) (b : bounded G S 1) : count S ≤ 3 := by
  by_cases has : ∃ x, S x
  · obtain ⟨x,sx⟩ := has
    have a : into G S x ≤ 2 := tfOne
      (S := fun y => S y ∧ G.adj x y)
      (fun U sub => b U fun y h => (sub y h).1)
      (fun i j l ai aj al => h4 x i j l ai.2 aj.2 al.2)
    have := empty (antiBound b sx)
    have := splitSize G S x
    omega
  · rw [count_empty (fun x sx => has ⟨x,sx⟩)]
    omega

/-- In an exceptional nine-set every induced degree would be five,
contradicting the even sum of degrees. -/
private theorem fourTwo (h4 : K4Free G) (b : bounded G S 2) : count S ≤ 8 := by
  apply Nat.le_of_not_gt
  intro big
  have val (x) (sx : S x) : count S = 9 ∧ into G S x = 5 := by
    have a : into G S x ≤ 5 := tfTwo
      (S := fun y => S y ∧ G.adj x y)
      (fun U sub => b U fun y h => (sub y h).1)
      (fun i j l ai aj al => h4 x i j l ai.2 aj.2 al.2)
    have := fourOne h4 (antiBound b sx)
    have := splitSize G S x
    omega
  have eq : twice (cut G S) = count S * (5:Int) := by
    rw [← sum_degree,← total_keep]
    apply total_congr
    intro x
    by_cases sx : S x
    · rw [inside_degree sx,(val x sx).2]
      simp [keep,sx]
    · have z : degree (cut G S) x = 0 := count_empty fun _ a => sx a.2.1
      simp [z,keep,sx]
  have ex : ∃ x, S x := by
    apply Classical.byContradiction
    intro none
    have := count_empty (S := S) fun x a => none ⟨x,a⟩
    omega
  obtain ⟨x,sx⟩ := ex
  rw [twice_edges,(val x sx).1] at eq
  omega


private theorem independent_size (cap : Cap G) (ind : Independent G I) : count I ≤ 13 :=
  cap I ⟨fun i a j b _ _ t => ind i j a b t.1,fun i a j b t => ind i j a b t.1⟩

private theorem countDiff (sub : ∀ i, L i → I i) :
    count L + count (fun i => I i ∧ ¬ L i) = count I :=
  Nat.le_antisymm (count_disjoint_le sub (fun _ a => a.1) (fun _ a b => b.2 a))
    (count_cover_le fun i a => by by_cases h : L i; exact Or.inl h; exact Or.inr ⟨a,h⟩)

private theorem missed (G : Host) (I L : Set67) (v : V)
    (low : ∀ y, L y → Bare G v y ∧ bareDegree G y ≤ 5) :
    66 ≤ count I + 4 * count L +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x) := by
  let C := fun x => x ≠ v ∧ ∃ y, L y ∧ Bare G y x
  let R := fun x => ¬ I x ∧ x ≠ v
  have a : count (fun _ : V => True) ≤ count I + count (fun x => ¬ I x) :=
    count_cover_le (fun x _ => Classical.em (I x))
  have b : count (fun x => ¬ I x) ≤ count (fun x => x = v) + count R :=
    count_cover_le fun x hx => by by_cases h : x = v; exact Or.inl h; exact Or.inr ⟨hx,h⟩
  have d : count R ≤ count C +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x) := by
    apply count_cover_le
    intro x hx
    by_cases h : C x
    · exact Or.inl h
    exact Or.inr ⟨hx.1,hx.2,fun y ly e => h ⟨hx.2,y,ly,e⟩⟩
  have c : count C ≤ 4 * count L := by
    unfold count
    apply count_covered _ (fun y x => x ≠ v ∧ Bare G y x)
    · rintro x ⟨ne,y,ly,e⟩
      exact ⟨y,by simp [ly],ne,e⟩
    · intro y m
      have ly : L y := by simpa using m
      have f := low y ly
      have lt : count (fun x => x ≠ v ∧ Bare G y x) < bareDegree G y :=
        count_lt (fun _ u => u.2) (bare_rev f.1) (fun u => u.1 rfl)
      omega
  rw [count_all] at a
  rw [count_singleton] at b
  omega

private noncomputable def hitsI (G : Host) (I : Set67) (x : V) := count fun y => I y ∧ Bare G y x

private theorem payment (h4 : K4Free G) (cap : Cap G) (ind : Independent G I) (sub : ∀ x, L x → I x)
    {J : Set67} (inc : ∀ x, I x → G.adj v x) (jin : ∀ x, J x → I x ∧ ¬ L x ∧ (marked G).adj v x)
    (dis : ∀ x, U x → ¬ I x) (miss : ∀ x, U x → ∀ y, L y → ¬ Bare G y x) (y : V) :
    (count (fun x => U x ∧ I y ∧ Bare G y x) : Int) +
      count (fun x => (U x ∧ I y ∧ Bare G y x) ∧ hitsI G I x = 1) ≤
      keep (I y ∧ ¬ L y) (27 - (count L : Int) - count I) - keep (J y) 1 := by
  by_cases a : I y ∧ ¬ L y
  · let T := fun x => U x ∧ I y ∧ Bare G y x
    let P := fun x => T x ∧ hitsI G I x = 1
    let A := fun z => I z ∧ z ≠ y
    have q : count L + count T ≤ 13 := join cap
      (fun i j e f => ind i j (sub i e) (sub j f))
      (fun _ _ e f => indep_bare G y _ _ e.2.2 f.2.2)
      (fun i e f => dis i f.1 (sub i e)) (fun i j e f => miss j f.1 i e)
    let R := fun x => P x ∨ (J y ∧ G.adj v x ∧ G.adj x y)
    have p : count A + count R ≤ 13 := join cap
      (fun i j e f => ind i j e.1 f.1)
      (by
        rintro i j (e|e) (f|f) ij
        · exact indep_bare G y _ _ e.1.2.2 f.1.2.2 ij
        · exact e.1.2.2.2 ⟨j,f.2.2,G.symm ij⟩
        · exact f.1.2.2.2 ⟨i,e.2.2,ij⟩
        · exact h4 v i j y e.2.1 f.2.1 (inc y a.1) ⟨ij,f.2.2,G.symm e.2.2⟩)
      (by
        rintro i e (f|f)
        · exact dis i f.1.1 e.1
        · exact ind i y e.1 a.1 f.2.2) (by
        rintro i j e (f|f) ij
        case inr => exact ij.2 ⟨v,inc i e.1,f.2.1⟩
        have lt : count (fun z => z = y) < hitsI G I j :=
          count_lt (fun z eq => eq.symm ▸ f.1.2) (v := i) ⟨e.1,ij⟩ e.2
        rw [count_singleton,f.2] at lt
        omega)
    have r : count (fun z => z = y) + count A = count I :=
      countDiff (fun _ eq => eq.symm ▸ a.1)
    rw [count_singleton] at r
    rw [keep,if_pos a]
    change (count T : Int) + count P ≤ _
    unfold keep
    split
    next h =>
      obtain ⟨z,zv,zy⟩ := (jin y h).2.2.2
      have lt : count P < count R :=
        count_lt (fun _ e => Or.inl e) (Or.inr ⟨h,G.symm zv,zy⟩ : R z)
          (fun t => t.1.2.2.2 ⟨v,inc y a.1,G.symm zv⟩)
      omega
    next =>
      have le : count P ≤ count R := count_mono fun _ e => Or.inl e
      omega
  · have z : ∀ x, ¬(U x ∧ I y ∧ Bare G y x) :=
      fun x h => a ⟨h.2.1,fun ly => miss x h.1 y ly h.2.2⟩
    have nj : ¬ J y := fun j => a ⟨(jin y j).1,(jin y j).2.1⟩
    rw [count_empty z,count_empty (fun x h => z x h.1)]
    simp [keep,a,nj]

private theorem tally (h4 : K4Free G) (cap : Cap G) (ind : Independent G I) (sub : ∀ x, L x → I x)
    {J : Set67} (inc : ∀ x, I x → G.adj v x) (jin : ∀ x, J x → I x ∧ ¬ L x ∧ (marked G).adj v x)
    (dis : ∀ x, U x → ¬ I x) (miss : ∀ x, U x → ∀ y, L y → ¬ Bare G y x) :
    2 * (count U : Int) ≤ 2 * count (fun x => U x ∧ hitsI G I x = 0) +
      (((count I : Int)-count L) * (27 - (count L : Int) - count I) - count J) := by
  have pay := Exterior41.total_le (payment h4 cap ind sub inc jin dis miss)
  rw [total_sub,total_keep,indicator] at pay
  have card := countDiff sub
  rw [show (count I : Int) - count L = count (fun i => I i ∧ ¬ L i) by omega]
  apply Int.le_trans _ (Int.add_le_add_left pay _)
  simp only [← indicator,← total_add,← total_mul]
  rw [total_add, transpose (fun y x => keep (U x ∧ I y ∧ Bare G y x) 1 +
    keep ((U x ∧ I y ∧ Bare G y x) ∧ hitsI G I x = 1) 1),← total_add]
  apply Exterior41.total_le
  intro x
  rw [total_add,indicator,indicator]
  by_cases h : U x
  · by_cases b : hitsI G I x = 1
    · simp only [keep,h,b,true_and,and_true,if_true]
      unfold hitsI at b
      rw [b]; split <;> decide
    · simp only [keep,h,b,true_and,and_false,if_true]
      change _ ≤ _ + ((hitsI G I x : Int) + _)
      split <;> omega
  · simp [h,keep,count_empty (S := fun _ : V => False) (by simp)]

private theorem small_zero (h4 : K4Free G) (cap : Cap G) (ind : Independent G I)
    (dis : ∀ x, U x → ¬ I x) :
    let m := count (fun x => U x ∧ hitsI G I x = 0)
    (count I = 11 → m ≤ 8) ∧ (count I = 12 → m ≤ 3) ∧ (count I = 13 → m = 0) := by
  have lim : bounded G (fun x => U x ∧ hitsI G I x = 0) (13 - count I) := by
    intro P sub ok
    have b := join cap ind ok (fun _ a u => dis _ (sub _ u).1 a) (by
      intro y x iy px yx
      have one : count (fun z => z = y) ≤ hitsI G I x :=
        count_mono (fun z eq => eq.symm ▸ (show I y ∧ Bare G y x from ⟨iy,yx⟩))
      rw [count_singleton,(sub x px).2] at one
      omega)
    omega
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;> rw [e] at lim
  · exact fourTwo h4 lim
  · exact fourOne h4 lim
  · exact empty lim

private theorem scalar {i l u z : Nat} (low : 11 ≤ i) (hi : i ≤ 13) (sub : l ≤ i)
    (zs : (i = 11 → z ≤ 8) ∧ (i = 12 → z ≤ 3) ∧ (i = 13 → z = 0))
    (miss : 66 ≤ i + 4*l + u)
    (price : 2*(u : Int) ≤ 2*z + ((i : Int)-l)*(27-(l : Int)-i)) :
    l ≤ 6 ∧ (i = 13 → l ≤ 5) ∧ (i = 12 → l = 6 → z = 3 ∧ u = 30) := by
  by_cases lt : l < 6
  · omega
  have di : i = 11 ∨ i = 12 ∨ i = 13 := by omega
  have dl : l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 := by omega
  rcases di with rfl|rfl|rfl <;>
    rcases dl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem limits (h4 : K4Free G) (cap : Cap G) (ind : Independent G I)
    (sub : ∀ x, L x → I x) (low : ∀ y, L y → Bare G v y ∧ bareDegree G y ≤ 5)
    {J : Set67} (inc : ∀ x, I x → G.adj v x) (jin : ∀ x, J x → I x ∧ ¬ L x ∧ (marked G).adj v x)
    (size : 11 ≤ count I) :
    count L ≤ 6 ∧ (count I = 13 → count L ≤ 5) ∧ (count I = 12 → count L = 6 → count J = 0) := by
  let U := fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x
  have dis : ∀ x, U x → ¬ I x := fun _ h => h.1
  have a := tally h4 cap ind sub inc jin dis (fun _ h => h.2.2)
  have s := scalar (u := count U) size (independent_size cap ind) (count_mono sub)
    (small_zero h4 cap ind dis) (missed G I L v low) (by omega)
  refine ⟨s.1,s.2.1,fun i l => ?_⟩
  obtain ⟨z,u⟩ := s.2.2 i l
  rw [i,l,u,z] at a
  omega

theorem profile (h4 : K4Free G) (cap : Cap G) {r : Nat}
    (ret : Retains G v r) (size : 11 ≤ bareDegree G v + r) :
    bareDegree G v - highBare G v ≤ 6 ∧
      (13 ≤ bareDegree G v + r → bareDegree G v - highBare G v ≤ 5) ∧
      (12 ≤ bareDegree G v + r → 6 ≤ bareDegree G v - highBare G v →
        r = 0 ∧ bareDegree G v = 12 ∧ highBare G v = 6) := by
  obtain ⟨J,rfl,mark,ind⟩ := ret
  let I := fun y => Bare G v y ∨ J y
  let L := fun y => Bare G v y ∧ ¬ 6 ≤ bareDegree G y
  have independent : Independent G I := by
    rintro i j (a|a) (b|b) e
    · exact indep_bare G v i j a b e
    · exact a.2 ⟨j,G.symm (mark j b).1,G.symm e⟩
    · exact b.2 ⟨i,G.symm (mark i a).1,e⟩
    · exact ind a b e
  have ic : count I = bareDegree G v + count J :=
    Nat.le_antisymm (count_cover_le fun _ h => h)
      (count_disjoint_le (fun _ h => Or.inl h) (fun _ h => Or.inr h)
        (fun y b j => b.2 (mark y j).2))
  have lc : highBare G v + count L = bareDegree G v :=
    Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
      (fun _ b l => l.2 b.2)) (count_cover_le fun y b => by
        by_cases a : 6 ≤ bareDegree G y
        · exact Or.inl ⟨b,a⟩
        exact Or.inr ⟨b,a⟩)
  have s := limits (v := v) (L := L) h4 cap independent (fun _ h => Or.inl h.1)
    (fun _ h => ⟨h.1,Nat.le_of_not_gt h.2⟩)
    (fun y h => h.elim (fun e => e.1) (fun t => (mark y t).1))
    (J := J) (fun y j => ⟨Or.inr j,fun t => t.1.2 (mark y j).2,mark y j⟩)
    (by omega)
  have := independent_size cap independent
  omega

theorem eleven (h4 : K4Free G) (cap : Cap G) {r : Nat} (ret : Retains G v r)
    (size : 11 ≤ bareDegree G v + r) : bareDegree G v - highBare G v ≤ 6 :=
  (profile h4 cap ret size).1

theorem eleven_thirteen (h4 : K4Free G) (cap : Cap G) {r : Nat}
    (ret : Retains G v r) (size : 11 ≤ bareDegree G v + r) :
    bareDegree G v - highBare G v ≤ 6 ∧
      (13 ≤ bareDegree G v + r → bareDegree G v - highBare G v ≤ 5) :=
  ⟨(profile h4 cap ret size).1,(profile h4 cap ret size).2.1⟩

/-- Only the pure (12,6) case still needs the six-anchor exchange. -/
theorem twelve (h4 : K4Free G) (cap : Cap G) {k : V → Nat} (L : Links G k)
    (ret : Retains G v (k v))
    (res : degree G v = 12 → bareDegree G v = 12 → highBare G v = 6 → False)
    (size : 12 ≤ bareDegree G v + k v) : bareDegree G v - highBare G v ≤ 5 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨z,b,t⟩ := (profile h4 cap ret (by omega)).2.2 size large
  have ok := L.linkOK_of_retains ret
  have zero : degree (marked G) v = 0 := by
    apply Classical.byContradiction
    intro ne
    simp [linkOK,ne,z] at ok
  have := degree_split G v
  exact res (by omega) b t

end Erdos151.Order67.LowerPrices.Anchors
