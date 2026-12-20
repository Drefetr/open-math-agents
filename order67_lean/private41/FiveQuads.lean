import order67_lean.private41.FourQuads

/-! The relaxation to five quads. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

namespace FiveQuads
open FourQuads

variable {F : Host} {A W I : Set67} {D : V → Set67} {y : V}

structure Row (F : Host) (A W I : Set67) (D : V → Set67) : Prop where
  fam : Family F A W D
  size : count A = 10
  six : count W = 6
  sub : ∀ x, I x → A x
  five : count I = 5
  quads : ∀ x, I x → count (D x) = 4

namespace Row
variable (r : Row F A W I D)
include r

theorem four : ∃ J, FourQuads.Row F A W J D := by
  obtain ⟨J,sub,n⟩ := select (P := I) (k := 4) (by rw [r.five]; decide)
  exact ⟨J,r.fam,r.size,r.six,fun x j => r.sub x (sub x j),n,fun x j => r.quads x (sub x j)⟩

theorem manySingles (y : V) :
    into F W y + 2 ≤ count (single F I D y) := by
  have h : (count I : Int) - count (single F I D y) ≤
      over A (fun x => max 0 ((into F (D x) y : Int) - 1)) := by
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro x
    by_cases i : I x
    · simp only [keep,single,i,true_and,if_true,if_pos (r.sub x i)]
      split <;> omega
    · simp only [keep,single,i,false_and,if_false]
      split <;> omega
  have := charge r.fam y
  have := r.size
  have := r.five
  omega

/-- At an isolated edge the residual four-set has three edges if
the base has four. Every singleton hit produces a full triple there. -/
theorem isolated (wy : W y) (d : into F W y = 1) {u : V} (wu : W u) (e : F.adj y u)
    (du : into F W u = 1) : edges (cut F W) ≤ 3 := by
  have z := r.six
  have := remote_count F wy
  have size : count (remote F W y) = 4 := by omega
  have a := r.size
  obtain ⟨B,inc,n,g⟩ := familyAfter r.fam (by omega) wy
  have sub (x) (h : single F I D y x) := inc x (r.sub x h.1)
  have three (x) (h : single F I D y x) : count (restGroup F A D y x) = 3 := by
    have := restCount F A D (r.sub x h.1) y
    have := g.size x (sub x h)
    have := h.2
    have := r.quads x h.1
    omega
  have hi := costLimit g sub 1 (fun x i => by rw [n,a,three x i])
    (fun x i => by rw [size,three x i]; decide)
  rw [n,a,size] at hi
  have id := remoteEdges r.fam.tf wy
  have h (v : V) (hv : W v ∧ F.adj y v) : (into F W v : Int) = into F W u := by
    have eq : v = u := one (A := fun i => W i ∧ F.adj y i) (Nat.le_of_eq d) hv ⟨wu,e⟩
    rw [eq]
  rw [Eighteen.constSum h] at id
  change _ = _ + (into F W y : Int) * _ at id
  rw [d,du] at id
  have := r.manySingles y
  omega

theorem three : edges (cut F W) = 3 := by
  obtain ⟨J,j⟩ := r.four
  have hi := costLimit r.fam r.sub 2 (fun x h => by rw [r.size,r.quads x h])
    (fun x h => by rw [r.six,r.quads x h]; decide)
  rw [r.five,r.size,r.six] at hi
  have cnt := j.degreeCounts
  dsimp only at cnt
  by_cases eq : edges (cut F W) ≤ 3
  · have := j.lower
    omega
  have l : count (leafSet F W) = 4 := by omega
  let L := leafSet F W
  let H := core F W
  have matchL (i : V) (li : L i) : into F H i = 1 := by
    have id : (fun u => H u ∧ F.adj i u) = (fun u => W u ∧ F.adj i u) := by
      funext u
      refine propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ?_⟩
      have := j.noIsolate h.1
      have ne : into F W u ≠ 1 := fun d => eq (r.isolated li.1 li.2 h.1 h.2 d)
      exact ⟨⟨h.1,by omega⟩,h.2⟩
    unfold into
    rw [id]
    exact li.2
  have low := Eighteen.constSum (S := L) (f := fun i => (into F H i : Int)) (k := 1)
    (fun i li => by rw [matchL i li]; rfl)
  have high := Eighteen.sumCap (S := H) (f := fun i => (into F L i : Int)) (k := 1)
    (fun _ h => Int.ofNat_le.mpr (j.noFork h.1))
  rw [swap] at low
  have sep := count_disjoint_le (S := L) (T := H) (U := W) (fun _ h => h.1)
    (fun _ h => h.1) (fun _ a b => by have := a.2; have := b.2; omega)
  have := r.six
  change count L = 4 at l
  omega

theorem matching (wy : W y) : into F W y = 1 := by
  obtain ⟨J,j⟩ := r.four
  have h := j.degreeCounts
  dsimp only at h
  have := r.three
  have := r.six
  apply Classical.byContradiction
  intro ne
  have := count_lt (S := leafSet F W) (T := W) (fun _ h => h.1) wy (fun h => ne h.2)
  omega

end Row

/-- Local two-group demand remaining after the matching reduction. -/
def Collision : Prop :=
  ∀ {F : Host} {A W : Set67} {D : V → Set67}, Family F A W D →
  count A = 10 → count W = 6 → (∀ y, W y → into F W y = 1) →
  ∀ x u, A x → A u → x ≠ u → count (D x) = 4 → count (D u) = 4 →
  cost F W (D x) = 2 → ∀ y, W y → 2 ≤ into F (D x) y → 2 ≤ into F (D u) y →
    ∃ a b, W a ∧ W b ∧ a ≠ y ∧ b ≠ y ∧ F.adj a b ∧
      2 ≤ into F (D u) a ∧ 2 ≤ into F (D u) b

def heavy (F : Host) (W U : Set67) (y : V) : Prop := W y ∧ 2 ≤ into F U y

def cheap (F : Host) (W I : Set67) (D : V → Set67) (x : V) : Prop :=
  I x ∧ cost F W (D x) = 2

/-- Local orientation after choosing a doubly hit pair. -/
def Clash : Prop :=
  ∀ {F : Host} {A W : Set67} {D : V → Set67}, Family F A W D →
  count A = 10 → (∀ v, W v → into F W v = 1) →
  ∀ x u, A x → A u → x ≠ u → count (D x) = 4 → count (D u) = 4 →
  ∀ y z a b c d, W y → W z → W a → W b → W c → W d →
  F.adj y z → F.adj a b → F.adj c d →
  ¬ F.adj z c → ¬ F.adj z d → ¬ F.adj b d → ¬ F.adj y b → ¬ F.adj y d →
  ¬ F.adj y a → ¬ F.adj a d →
  y ≠ b → y ≠ a → y ≠ d → a ≠ d → b ≠ d → z ≠ c → z ≠ d →
  y ≠ c → a ≠ c → z ≠ a → b ≠ c →
  into F (D x) y = 2 → into F (D u) y = 2 →
  into F (D x) b ≤ 1 → into F (D x) c ≤ 1 → into F (D x) d ≤ 1 →
  into F (D u) b ≤ 1 → into F (D u) d ≤ 1 →
  (∀ k, D x k → F.adj y k → ¬ F.adj c k ∧ ¬ F.adj d k) →
  ∀ p q, D x p → D x q → F.adj y p → F.adj a p → F.adj z q → F.adj c q →
  ¬ F.adj d p → ¬ F.adj b q → False

namespace Row
variable (r : Row F A W I D)
include r

theorem weight (x : V) (i : I x) :
    2 ≤ count (heavy F W (D x)) ∧ (count (heavy F W (D x)) : Int) ≤ cost F W (D x) := by
  constructor
  · have h := saturatedSingles r.fam (r.sub x i) (by rw [r.size,r.quads x i])
    have cover := count_cover_le (U := W) (S := fun y => W y ∧ into F (D x) y ≤ 1)
      (T := heavy F W (D x)) (fun y h => by
        by_cases t : into F (D x) y ≤ 1
        · exact .inl ⟨h,t⟩
        · exact .inr ⟨h,Nat.lt_of_not_ge t⟩)
    rw [r.quads x i] at h
    rw [r.six] at cover
    omega
  · rw [← indicator]
    unfold cost over
    apply total_le
    intro y
    by_cases wy : W y <;> simp [keep,heavy,wy]
    split <;> omega

theorem costBound : over A (fun x => cost F W (D x)) ≤ 12 := by
  have h := charges r.fam
  rw [deficit_eq,r.three,r.size,r.six] at h
  exact h

theorem cheapLower : 3 ≤ count (cheap F W I D) := by
  have low : (count I : Int) * 3 - count (cheap F W I D) ≤
      over A (fun x => cost F W (D x)) := by
    rw [← total_keep,← indicator,← total_sub]
    apply total_le
    intro x
    by_cases h : I x
    · have := r.weight x h
      simp only [keep,cheap,h,if_true,true_and,if_pos (r.sub x h)]
      split <;> omega
    · have := cost_nonneg F W (D x)
      simp only [keep,cheap,h,if_false,false_and]
      split <;> omega
  rw [r.five] at low
  have := r.costBound
  omega

/-- No two cost-two groups can spend at the same base point. -/
theorem noShare (block : Collision) (x u y : V) (cx : cheap F W I D x)
    (cu : cheap F W I D u) (hx : heavy F W (D x) y) (hu : heavy F W (D u) y) :
    x = u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,wa,wb,ay,by',ab,ha,hb⟩ := block r.fam r.size r.six
    (fun _ h => r.matching h) x u (r.sub x cx.1) (r.sub u cu.1) ne
    (r.quads x cx.1) (r.quads u cu.1) cx.2 y hx.1 hx.2 hu.2
  let H := heavy F W (D u)
  let R := fun i => H i ∧ i ≠ y
  have hi := count_lt (S := R) (T := H) (fun _ h => h.1) hu (fun h => h.2 rfl)
  have w := r.weight u cu.1
  change _ ∧ (count H : Int) ≤ _ at w
  have := cu.2
  have eq := one (A := R) (x := a) (y := b) (by omega) ⟨⟨wa,ha⟩,ay⟩ ⟨⟨wb,hb⟩,by'⟩
  exact F.loopless b (eq ▸ ab)

theorem cover (block : Collision) :
    count (cheap F W I D) = 3 ∧ ∀ y, W y → ∃ x, cheap F W I D x ∧ heavy F W (D x) y := by
  let C := cheap F W I D
  let P := fun x => heavy F W (D x)
  let U := fun y => ∃ x, C x ∧ P x y
  have eq : (count U : Int) = over C (fun x => (count (P x) : Int)) := by
    unfold over
    simp only [← indicator,take_out]
    rw [transpose]
    apply total_congr
    intro y
    have e : total (fun x => keep (C x) (keep (P x y) 1)) =
        (count (fun x => C x ∧ P x y) : Int) := by
      rw [← indicator]
      apply total_congr
      intro x
      simp only [keep]; grind
    rw [e]
    by_cases h : U y
    · obtain ⟨i,ci,hi⟩ := h
      have oneHit : (fun x => C x ∧ P x y) = fun x => x = i := by
        funext x
        exact propext ⟨fun k => r.noShare block x i y k.1 ci k.2 hi,
          fun e => e.symm ▸ (show C i ∧ P i y from ⟨ci,hi⟩)⟩
      simp [keep,show U y from ⟨i,ci,hi⟩,oneHit,count_singleton]
    · rw [count_empty (fun i a => h ⟨i,a⟩)]
      simp [keep,h]
  have two (x : V) (cx : C x) : (count (P x) : Int) = 2 := by
    have w := r.weight x cx.1
    have := cx.2
    unfold P
    omega
  rw [Eighteen.constSum two] at eq
  have sub : ∀ y, U y → W y := by rintro y ⟨_,_,h⟩; exact h.1
  have := count_mono sub
  have : 3 ≤ count C := r.cheapLower
  have := r.six
  refine ⟨show count C = 3 by omega,?_⟩
  intro y wy
  apply Classical.byContradiction
  intro no
  have := count_lt sub wy no
  omega

/-- A non-cheap group must charge a whole matching edge away from
each of its charged positions, so must pay for at least four. -/
theorem expensive (block : Collision) (u : V) (iu : I u) (off : ¬ cheap F W I D u) :
    4 ≤ cost F W (D u) := by
  let H := heavy F W (D u)
  have more (y) (hy : H y) : ∃ a b, H a ∧ H b ∧ a ≠ y ∧ b ≠ y ∧ F.adj a b := by
    obtain ⟨x,cx,hx⟩ := (r.cover block).2 y hy.1
    have ne : x ≠ u := fun e => off (e ▸ cx)
    obtain ⟨a,b,wa,wb,ay,by',ab,ha,hb⟩ := block r.fam r.size r.six
      (fun _ h => r.matching h) x u (r.sub x cx.1) (r.sub u iu) ne
      (r.quads x cx.1) (r.quads u iu) cx.2 y hy.1 hx.2 hy.2
    exact ⟨a,b,⟨wa,ha⟩,⟨wb,hb⟩,ay,by',ab⟩
  have w := r.weight u iu
  change 2 ≤ count H ∧ (count H : Int) ≤ _ at w
  obtain ⟨y,hy⟩ := Eighteen.pick (S := H) (by omega)
  obtain ⟨a,b,ha,hb,_,_,ab⟩ := more y hy
  obtain ⟨c,d,hc,hd,ca,da,cd⟩ := more a ha
  let T := fun v => H v ∧ v ≠ a ∧ v ≠ b
  have cb : c ≠ b := by
    intro eq
    subst c
    exact da (one (A := fun v => W v ∧ F.adj b v)
      (Nat.le_of_eq (r.matching hb.1)) ⟨hd.1,cd⟩ ⟨ha.1,F.symm ab⟩)
  have db : d ≠ b := by
    intro eq
    subst d
    exact ca (one (A := fun v => W v ∧ F.adj b v)
      (Nat.le_of_eq (r.matching hb.1)) ⟨hc.1,F.symm cd⟩ ⟨ha.1,F.symm ab⟩)
  let S := fun v => H v ∧ v ≠ a
  have lo := count_lt (S := T) (T := S) (fun _ h => ⟨h.1,h.2.1⟩)
    (v := b) ⟨hb,fun e => F.loopless a (e ▸ ab)⟩ (fun h => h.2.2 rfl)
  have hi := count_lt (S := S) (T := H) (fun _ h => h.1) ha (fun h => h.2 rfl)
  have ne : ¬ count T ≤ 1 := fun t => F.loopless d
    ((one (A := T) (x := c) (y := d) t ⟨hc,ca,cb⟩ ⟨hd,da,db⟩) ▸ cd)
  omega

theorem impossible (block : Collision) : False := by
  have low : (count I : Int) * 4 - 2 * count (cheap F W I D) ≤
      over A (fun x => cost F W (D x)) := by
    rw [← total_keep,← indicator,← total_mul,← total_sub]
    apply total_le
    intro x
    by_cases h : cheap F W I D x
    · simp [keep,h,h.1,h.2,r.sub x h.1]
    · by_cases i : I x
      · have := r.expensive block x i h
        simp [keep,h,i,r.sub x i,this]
      · have := cost_nonneg F W (D x)
        simp only [keep,if_neg h,if_neg i]
        split <;> omega
  rw [r.five,(r.cover block).1] at low
  have := r.costBound
  omega

end Row

variable {x : V} {S : Set67}

def links (F : Host) (P : Set67) (i y : V) : Prop :=
  ∃ a, P a ∧ F.adj i a ∧ F.adj y a

/-- At equality the four single hits cover every member of the group. -/
private theorem coverSingle (f : Family F A W D) (ax : A x)
    (full : count A + count (D x) = 14)
    (sub : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    (same : count S = count (D x)) (u : V) (du : D x u) :
    ∃ i, S i ∧ F.adj i u := by
  classical
  let L := (List.finRange 67).filter fun i => decide (D x i ∧ i ≠ u)
  have mem (a) : a ∈ L ↔ D x a ∧ a ≠ u := by simp [L]
  apply Classical.byContradiction
  intro no
  have lo := count_covered (S := S) L (fun a i => S i ∧ F.adj i a) 1 (by
    intro i si
    have pos := saturatedExchange f ax full (S := fun y => y = i)
      (R := fun y => D x y ∧ F.adj i y) (fun _ e => e.symm ▸ (sub i si).1)
      (by rintro _ _ rfl rfl; exact F.loopless _) (fun _ _ e d h => ⟨d,e ▸ h⟩)
    rw [count_singleton] at pos
    obtain ⟨a,da,ia⟩ := Eighteen.pick pos
    exact ⟨a,(mem a).mpr ⟨da,fun e => no ⟨i,si,e ▸ ia⟩⟩,si,ia⟩) (by
    intro a h
    rw [← count_singleton a]
    apply saturatedExchange f ax full (fun i hi => (sub i hi.1).1)
      (fun i j hi hj e => f.tf i j a ⟨e,hj.2,F.symm hi.2⟩)
    intro i v si dv e
    exact one (A := fun z => D x z ∧ F.adj i z) (sub i si.1).2
      ⟨dv,e⟩ ⟨((mem a).mp h).1,si.2⟩)
  rw [Nat.one_mul] at lo
  have lt := count_lt (S := fun a => D x a ∧ a ≠ u) (T := D x)
    (fun _ h => h.1) du (fun h => h.2 rfl)
  have len : L.length = count (fun a => D x a ∧ a ≠ u) := by simp [L,count]
  omega

/-- The two single hits linked to a doubled position are adjacent. -/
private theorem linkEdge (f : Family F A W D) (ax : A x)
    (full : count A + count (D x) = 14) (wy : W y) (d : into F (D x) y = 2)
    (sub : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    (same : count S = count (D x)) :
    ∃ a b, S a ∧ S b ∧ F.adj a b ∧ links F (D x) a y ∧ links F (D x) b y := by
  let U := fun k => D x k ∧ F.adj y k
  have nu : count U = 2 := d
  obtain ⟨p,dp,yp⟩ := Eighteen.pick (S := U) (by omega)
  have other : ∃ q, U q ∧ q ≠ p := by
    apply Classical.byContradiction
    intro no
    have h := count_mono (S := U) (T := fun q => q = p) (fun q uq =>
      Classical.byContradiction fun ne => no ⟨q,uq,ne⟩)
    rw [count_singleton] at h
    omega
  obtain ⟨q,⟨dq,yq⟩,qp⟩ := other
  obtain ⟨a,sa,ap⟩ := coverSingle f ax full sub same p dp
  obtain ⟨b,sb,bq⟩ := coverSingle f ax full sub same q dq
  have ab : a ≠ b := by
    intro h
    subst b
    exact qp (one (A := fun i => D x i ∧ F.adj a i) (sub a sa).2 ⟨dq,bq⟩ ⟨dp,ap⟩)
  refine ⟨a,b,sa,sb,?_,⟨p,dp,ap,yp⟩,⟨q,dq,bq,yq⟩⟩
  apply Classical.byContradiction
  intro off
  let P := fun i => i = a ∨ i = b
  let R := fun i => i = y ∨ P i
  have ya : ¬ F.adj y a := fun e => f.tf y a p ⟨e,ap,F.symm yp⟩
  have yb : ¬ F.adj y b := fun e => f.tf y b q ⟨e,bq,F.symm yq⟩
  have ind : Independent F R := by
    rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) <;>
      first | exact F.loopless _ | assumption | exact fun e => ya (F.symm e)
            | exact fun e => yb (F.symm e) | exact fun e => off (F.symm e)
  have si (i) (s : S i) (v) (uv : U v) (e : F.adj i v) (j) (dj : D x j)
      (h : F.adj i j) : U j := by
    have eq : j = v := one (A := fun k => D x k ∧ F.adj i k) (sub i s).2 ⟨dj,h⟩ ⟨uv.1,e⟩
    exact eq.symm ▸ uv
  have lim : count R ≤ count U := by
    apply saturatedExchange f ax full _ ind
    · rintro i j (rfl|rfl|rfl) dj e
      · exact ⟨dj,e⟩
      · exact si _ sa p ⟨dp,yp⟩ ap j dj e
      · exact si _ sb q ⟨dq,yq⟩ bq j dj e
    · rintro i (rfl|rfl|rfl)
      · exact wy
      · exact (sub _ sa).1
      · exact (sub _ sb).1
  have lo := count_disjoint_le (S := fun i => i = a) (T := fun i => i = b) (U := P)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ e h => ab (e.symm.trans h))
  rw [count_singleton,count_singleton] at lo
  have sy : ¬ S y := fun h => by have := (sub y h).2; omega
  have := count_lt (S := P) (T := R) (fun _ h => .inr h) (.inl rfl : R y)
    (fun h => sy (h.elim (fun e => e.symm ▸ sa) (fun e => e.symm ▸ sb)))
  omega

private theorem otherEnd (f : Family F A W D) (ax : A x)
    (a : count A = 10) (w : count W = 6) (q : count (D x) = 4)
    (cost2 : cost F W (D x) = 2) (matchW : ∀ v, W v → into F W v = 1)
    (wy : W y) (dy : 2 ≤ into F (D x) y) {z : V} (wz : W z) (yz : F.adj y z) :
    count (fun i => W i ∧ into F (D x) i ≤ 1) = count (D x) ∧
    into F (D x) y = 2 ∧ into F (D x) z = 2 := by
  let P := fun i => W i ∧ into F (D x) i ≤ 1
  let H := heavy F W (D x)
  have full : count A + count (D x) = 14 := by omega
  have np : count P = count (D x) := by
    have lo := keep_single_cost F W (D x)
    have hi := saturatedSingles f ax full
    change (count W : Int) ≤ count P + _ at lo
    change count P ≤ _ at hi
    omega
  have nh : 2 ≤ count H := by
    have := count_cover_le (U := W) (S := P) (T := H) (fun i h => by
      by_cases k : into F (D x) i ≤ 1
      · exact .inl ⟨h,k⟩
      · exact .inr ⟨h,Nat.lt_of_not_ge k⟩)
    omega
  have two (i : V) (h : H i) : into F (D x) i = 2 := by
    have le (u : V) (_ : W u) :
        keep (H u) 1 ≤ max 0 ((into F (D x) u : Int) - 1) := by
      unfold keep
      split
      · have := (show H u by assumption).2
        omega
      · omega
    have eq : over W (fun u => keep (H u) 1) = count H := by
      rw [← indicator]
      apply total_congr
      intro u
      by_cases wu : W u <;> simp [keep,H,heavy,wu]
    have t := Eighteen.tight le (by rw [eq]; change cost F W (D x) ≤ _; omega) i h.1
    simp only [keep,if_pos h] at t
    omega
  refine ⟨np,two y ⟨wy,dy⟩,two z ⟨wz,?_⟩⟩
  have edge := Quad.distinctEdges f ax full (S := P) (T := H)
    (fun _ h => h) np (fun i hi => ⟨hi.1,two i hi⟩)
  have oneN (i) (pi : P i) : (into F P i : Int) ≤ 1 := by
    have h : into F P i ≤ into F W i := count_mono fun _ k => ⟨k.1.1,k.2⟩
    rw [matchW i pi.1] at h
    omega
  apply Nat.le_of_not_lt
  intro small
  have pz : P z := ⟨wz,Nat.le_of_lt_succ small⟩
  have e := Eighteen.tight oneN (by
    rw [countIntoSum,Eighteen.constSum (k := 1) (fun _ _ => rfl)]
    omega) z pz
  have empty : into F P z = 0 := by
    apply count_empty
    intro j h
    have eq : j = y := one (A := fun i => W i ∧ F.adj z i)
      (Nat.le_of_eq (matchW z wz)) ⟨h.1.1,h.2⟩ ⟨wy,F.symm yz⟩
    subst j
    have := h.1.2
    omega
  omega

private theorem twoHits (f : Family F A W D) (a : count A = 10)
    (ax : A x) {u : V} (au : A u) (ne : x ≠ u)
    (deg : into F W y = 1) (dx : into F (D x) y = 2)
    (du : 2 ≤ into F (D u) y) : into F (D u) y = 2 := by
  have h : (count (fun i => i = x) : Int) +
      (count (fun i => i = u) : Int) * ((into F (D u) y : Int) - 1) ≤
      over A (fun i => max 0 ((into F (D i) y : Int) - 1)) := by
    rw [← total_keep,← indicator,← total_add]
    apply total_le
    intro i
    by_cases ix : i = x
    · subst i
      simp [keep,ne,ax,dx]
      omega
    by_cases iu : i = u
    · subst i
      simp [keep,ix,au]
      omega
    · simp only [keep,if_neg ix,if_neg iu]
      split <;> omega
  rw [count_singleton,count_singleton] at h
  have := charge f y
  omega

/-- In a cheap group the two cost-generating vertices are the two
endpoints of one edge. The other two edges each attach to one endpoint.
A second charge at y must double both ends of one of the latter edges,
else orient both so that b,d are singles and use the local clash. -/
theorem collision (bad : Clash) : Collision := by
  intro F A W D f n w matching x u ax au xu dx du cost2 y wy hy hu
  apply Classical.byContradiction
  intro no
  obtain ⟨z,wz,yz⟩ := Eighteen.pick (S := fun i => W i ∧ F.adj y i)
    (show 0 < into F W y by rw [matching y wy]; decide)
  let S := fun i => W i ∧ into F (D x) i ≤ 1
  have full : count A + count (D x) = 14 := by omega
  obtain ⟨same,dy,dz⟩ := otherEnd f ax n w dx cost2 matching wy hy wz yz
  have uy := twoHits f n ax au xu (matching y wy) dy hu
  have yn (i) (si : S i) : y ≠ i := by
    intro eq
    subst i
    have := si.2
    omega
  have zn (i) (si : S i) : z ≠ i := by
    intro eq
    subst i
    have := si.2
    omega
  have orient (t : V) (wt : W t) (dt : into F (D x) t = 2) :
      ∃ i j, S i ∧ S j ∧ F.adj i j ∧ links F (D x) i t ∧ links F (D x) j t ∧
        into F (D u) j ≤ 1 := by
    obtain ⟨i,j,si,sj,ij,a,b⟩ := linkEdge f ax full wt dt (S := S) (fun _ h => h) same
    by_cases lo : into F (D u) j ≤ 1
    · exact ⟨i,j,si,sj,ij,a,b,lo⟩
    · exact ⟨j,i,sj,si,F.symm ij,b,a,by
        apply Nat.le_of_not_lt
        intro high
        exact no ⟨i,j,si.1,sj.1,Ne.symm (yn i si),Ne.symm (yn j sj),ij,high,
          Nat.lt_of_not_ge lo⟩⟩
  obtain ⟨a,b,sa,sb,ab,la,lb,ub⟩ := orient y wy dy
  obtain ⟨c,d,sc,sd,cd,lc,ld,ud⟩ := orient z wz dz
  have sep (i : V) (si : S i) (li : links F (D x) i z) (k) (dk : D x k)
      (yk : F.adj y k) : ¬ F.adj i k := by
    obtain ⟨v,dv,iv,zv⟩ := li
    intro ik
    have eq := one (A := fun j => D x j ∧ F.adj i j) si.2 ⟨dk,ik⟩ ⟨dv,iv⟩
    exact f.tf y z v ⟨yz,zv,F.symm (eq ▸ yk)⟩
  have diff (i j : V) (sj : S j) (li : links F (D x) i y) (lj : links F (D x) j z) :
      i ≠ j := by
    obtain ⟨k,dk,ik,yk⟩ := li
    intro eq
    exact sep j sj lj k dk yk (eq ▸ ik)
  have ac := diff a c sc la lc
  have bc := diff b c sc lb lc
  have ad := diff a d sd la ld
  have bd := diff b d sd lb ld
  have miss (t i j : V) (wt : W t) (wi : W i) (wj : W j) (ti : F.adj t i)
      (ne : i ≠ j) : ¬ F.adj t j :=
    fun tj => ne (one (A := fun k => W k ∧ F.adj t k)
      (Nat.le_of_eq (matching t wt)) ⟨wi,ti⟩ ⟨wj,tj⟩)
  obtain ⟨p,dp,ap,yp⟩ := la
  have save := lc
  obtain ⟨q,dq,cq,zq⟩ := save
  have bq : ¬ F.adj b q := by
    intro e
    obtain ⟨k,dk,bk,yk⟩ := lb
    have eq := one (A := fun i => D x i ∧ F.adj b i) sb.2 ⟨dk,bk⟩ ⟨dq,e⟩
    exact f.tf y z q ⟨yz,zq,F.symm (eq ▸ yk)⟩
  exact bad f n matching x u ax au xu dx du y z a b c d wy wz sa.1 sb.1 sc.1 sd.1
    yz ab cd (miss z y c wz wy sc.1 (F.symm yz) (yn c sc))
    (miss z y d wz wy sd.1 (F.symm yz) (yn d sd))
    (miss b a d sb.1 sa.1 sd.1 (F.symm ab) ad)
    (miss y z b wy wz sb.1 yz (zn b sb)) (miss y z d wy wz sd.1 yz (zn d sd))
    (miss y z a wy wz sa.1 yz (zn a sa)) (miss a b d sa.1 sb.1 sd.1 ab bd)
    (yn b sb) (yn a sa) (yn d sd) ad bd (zn c sc) (zn d sd)
    (yn c sc) ac (zn a sa) bc dy uy sb.2 sc.2 sd.2 ub ud
    (fun k dk yk => ⟨sep c sc lc k dk yk,sep d sd ld k dk yk⟩)
    p q dp dq yp ap zq cq (sep d sd ld p dp yp) bq

end FiveQuads

theorem fiveQuads (bad : FiveQuads.Clash) : Excludes 10 6 3 [(5,5)] := by
  intro F A W D f n w b k h shape
  obtain ⟨I,J,ij,ja,bi,_,quads,_,_⟩ := shape
  simp at h
  have r : FiveQuads.Row F A W I D :=
    ⟨f,n,w,fun i hi => ja i (ij i hi),by omega,quads⟩
  exact r.impossible (FiveQuads.collision bad)

end Erdos151.Order67.Private41
