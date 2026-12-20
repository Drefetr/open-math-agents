import order67_lean.private41.Joint
import order67_lean.private41.Cost
import order67_lean.private41.Triple

/-! Rotate three disjoint masks on seventeen positions. This leaves
three independent classes over their common missed set U. All
neighbourhoods and degrees below are relative to the same comparison. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41 Eighteen Rows

namespace Mask17

variable {F : Host} {A W U T : Set67} {D : V → Set67} {i j k x : V}

theorem shrink (p : MaskTriple F W T 5) (h : missed F W T x) :
    MaskTriple F (remote F W x) T 4 := by
  refine ⟨p.tf,p.size,fun u hu q => p.dis u hu q.1,p.ind,fun y hy => p.unique y hy.1,
    remote_bound p.base h.1,?_⟩
  intro S s ind
  apply remote_bound (W := fun v => W v ∨ T v) p.single (.inl h.1 : W x ∨ T x) S _ ind
  intro y hy
  rcases s y hy with r|t
  · exact ⟨.inl r.1,r.2⟩
  · exact ⟨.inr t,fun e => p.dis y t (e.symm ▸ h.1),h.2 y t⟩

structure Layout (F : Host) (A U T : Set67) (D : V → Set67) : Prop where
  family : Family F A U D
  a : count A = 10
  sub : ∀ i, T i → A i
  n : count (zone U T D) = 17
  bound : ∀ S : Set67, (∀ y, S y → zone U T D y) → Independent F S → count S ≤ 5
  sat : ∀ x, U x → into F (zone U T D) x = 5

theorem rotate (small : NoMaskTriple 4 12) (p : MaskTriple F W T 5) (n : count W = 17) :
    ∃ B, Layout F B (missed F W T) T (tripleMasks F W T) := by
  have sum := count_cover_le (U := fun _ => True) (S := T) (T := fun u => ¬ T u)
    (fun i _ => Classical.em (T i))
  rw [count_all,p.size] at sum
  have enough : 7 ≤ count (fun u => ¬ T u) :=
    Nat.le_trans (by decide : 7 ≤ 64) (Nat.sub_le_iff_le_add'.mpr sum)
  obtain ⟨E,out,ne⟩ := select enough
  let B := fun u => T u ∨ E u
  have t := p.size
  have nb : count B = 10 := by
    have lo := count_disjoint_le (S := T) (T := E) (U := B)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun u ht he => out u he ht)
    have hi := count_cover_le (U := B) (S := T) (T := E) (fun _ h => h)
    omega
  refine ⟨B,?_,nb,fun _ h => .inl h,by rw [masksCover,n],by rw [masksCover]; exact p.base,?_⟩
  · refine ⟨p.tf,fun u y _ h k => k.2 u h.1 h.2.2,?_,?_,?_,?_⟩
    · intro u v y _ _ h k
      exact one (A := fun i => T i ∧ F.adj y i) (p.unique y h.2.1) ⟨h.1,h.2.2⟩ ⟨k.1,k.2.2⟩
    · intro u _ i j hi hj e
      exact p.tf i j u ⟨e,hj.2.2,F.symm hi.2.2⟩
    · intro u _
      exact p.base (tripleMasks F W T u) (fun _ h => h.2.1)
        (fun i j hi hj e => p.tf i j u ⟨e,hj.2.2,F.symm hi.2.2⟩)
    intro I _ S inS free
    let R := fun u => T u ∧ ¬ I u
    let V' := fun y => S y ∨ R y
    have sw (y) (h : S y) : W y := by
      rcases inS y h with m|⟨_,_,d⟩
      · exact m.1
      · exact d.2.1
    have avoid (y u) (h : S y) (r : R u) (e : F.adj y u) : False := by
      rcases inS y h with m|⟨v,i,d⟩
      · exact m.2 u r.1 e
      · have eq : v = u := one (A := fun z => T z ∧ F.adj y z) (p.unique y d.2.1)
          ⟨d.1,d.2.2⟩ ⟨r.1,e⟩
        exact r.2 (eq ▸ i)
    have ind : Independent F V' := by
      rintro i j (hi|hi) (hj|hj) e
      · exact free _ _ hi hj e
      · exact avoid i j hi hj e
      · exact avoid j i hj hi (F.symm e)
      · exact p.ind i j hi.1 hj.1 e
    have lim := p.single V'
      (fun i h => h.elim (fun s => .inl (sw i s)) (fun r => .inr r.1)) ind
    have low := count_disjoint_le (S := S) (T := R) (U := V')
      (fun _ h => .inl h) (fun _ h => .inr h) (fun i s r => p.dis i r.1 (sw i s))
    have cover := count_cover_le (U := T) (S := I) (T := R)
      (fun i h => (Classical.em (I i)).imp_right fun no => ⟨h,no⟩)
    omega
  · rw [masksCover]
    intro x hx
    have := minimum17 p.tf p.base n hx.1
    have := degree_top p.tf p.base x
    have := remote_count F hx.1
    apply Classical.byContradiction
    intro no
    exact small (shrink p hx) (by omega)

noncomputable def flow (F : Host) (U B : Set67) : Int :=
  over U fun y => (into F B y : Int)

def unpaid (F : Host) (U B : Set67) : Set67 := fun y => U y ∧ into F B y = 0

theorem flow_eq (F : Host) (U B : Set67) :
    flow F U B + count (unpaid F U B) = (count U : Int) + cost F U B := by
  unfold flow cost over
  rw [← indicator,← indicator,← total_add,← total_add]
  apply total_congr
  intro y
  by_cases hy : U y <;> simp [keep,unpaid,hy]
  split <;> omega

theorem sorted (D : V → Set67) (n : count T = 3) :
    ∃ i j k, Three T i j k ∧ count (D j) ≤ count (D i) ∧ count (D k) ≤ count (D j) := by
  obtain ⟨i,j,k,p⟩ := trio n
  by_cases h : count (D j) ≤ count (D i)
  · by_cases g : count (D k) ≤ count (D j)
    · exact ⟨i,j,k,p,h,g⟩
    by_cases t : count (D k) ≤ count (D i)
    · exact ⟨i,k,j,⟨p.ti,p.tk,p.tj,p.ik,p.ij,Ne.symm p.jk,n⟩,t,by omega⟩
    · exact ⟨k,i,j,⟨p.tk,p.ti,p.tj,Ne.symm p.ik,Ne.symm p.jk,p.ij,n⟩,by omega,h⟩
  · by_cases g : count (D k) ≤ count (D i)
    · exact ⟨j,i,k,⟨p.tj,p.ti,p.tk,Ne.symm p.ij,p.jk,p.ik,n⟩,by omega,g⟩
    by_cases t : count (D k) ≤ count (D j)
    · exact ⟨j,k,i,⟨p.tj,p.tk,p.ti,p.jk,Ne.symm p.ij,Ne.symm p.ik,n⟩,t,by omega⟩
    · exact ⟨k,j,i,⟨p.tk,p.tj,p.ti,Ne.symm p.jk,Ne.symm p.ik,Ne.symm p.ij,n⟩,by omega,by omega⟩

namespace Layout

variable (m : Layout F A U T D)
include m

theorem size (ti : T i) : count (D i) ≤ 4 := by
  have := m.a
  have := m.family.size i (m.sub i ti)
  omega

theorem rem (ti : T i) {S : Set67} (s : ∀ y, S y → unpaid F U (D i) y)
    (ind : Independent F S) : count S + count (D i) ≤ 4 := by
  let B := fun z => S z ∨ D i z
  have no (u v) (h : S u) (e : D i v) (a : F.adj u v) : False := by
    have l : count (fun t => t = v) ≤ into F (D i) u :=
      count_mono (fun _ eq => eq.symm ▸ (show D i v ∧ F.adj u v from ⟨e,a⟩))
    rw [count_singleton,(s u h).2] at l
    omega
  have lo := count_disjoint_le (S := S) (T := D i) (U := B)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun y h d => m.family.dis i y (m.sub i ti) d (s y h).1)
  have hi := m.family.bound (fun v => v = i) (fun _ e => e.symm ▸ m.sub i ti) B
    (fun y h => h.elim (fun t => .inl (s y t).1) (fun d => .inr ⟨i,rfl,d⟩)) (by
      rintro x y (a|a) (b|b)
      · exact ind x y a b
      · exact no x y a b
      · exact fun e => no y x b a (F.symm e)
      · exact m.family.ind i (m.sub i ti) x y a b)
  rw [count_singleton] at hi
  have := m.a
  omega

theorem fees (ti : T i) :
    0 ≤ flow F U (D i) ∧
    (count (D i) = 2 → (count U : Int) - 5 ≤ flow F U (D i)) ∧
    (count (D i) = 3 → (count U : Int) - 2 ≤ flow F U (D i) ∧
      2 * (count U : Int) - 9 ≤ flow F U (D i)) ∧
    (count (D i) = 4 → 2 * (count U : Int) - 4 ≤ flow F U (D i)) := by
  have eq := flow_eq F U (D i)
  have lo := cost_nonneg F U (D i)
  have a := m.a
  have u := count_mono (S := unpaid F U (D i)) (T := U) (fun _ h => h.1)
  refine ⟨by omega,?_,?_,?_⟩
  · intro d
    have := w2 m.family.tf (W := unpaid F U (D i)) fun _ s ind => by
      have := m.rem ti s ind
      omega
    omega
  · intro d
    have := w1 m.family.tf (W := unpaid F U (D i)) fun _ s ind => by
      have := m.rem ti s ind
      omega
    have := nearFullCost m.family i (m.sub i ti) (by omega)
    omega
  · intro d
    have := w0 (F := F) (W := unpaid F U (D i)) fun _ s ind => by
      have := m.rem ti s ind
      omega
    have := saturatedCost m.family (m.sub i ti) (by omega)
    omega


theorem flow_sum (p : Three T i j k) :
    2 * edges (cut F U) + flow F U (D i) + flow F U (D j) + flow F U (D k) =
      (count U : Int) * 5 := by
  rw [← countIntoSum]
  unfold flow over
  rw [← total_add,← total_add,← total_add,← total_keep]
  apply total_congr
  intro x
  by_cases hx : U x
  · have eq := m.family.into_zone m.sub x
    rw [p.sum,m.sat x hx] at eq
    simp [keep,hx]
    omega
  · simp [keep,hx]

theorem alpha (S : Set67) (s : ∀ y, S y → U y) (ind : Independent F S) : count S ≤ 3 := by
  have := m.a
  have := m.family.base S s ind
  omega

theorem sparse :
    (count U = 5 → 2 ≤ edges (cut F U)) ∧ (count U = 6 → 3 ≤ edges (cut F U)) ∧
    (count U = 7 → 6 ≤ edges (cut F U)) ∧ (count U = 8 → 10 ≤ edges (cut F U)) := by
  have tf := m.family.tf
  have high {k : Nat} (h : ¬ ∃ x, U x ∧ into F U x < k) :
      (count U : Int)*k ≤ 2*edges (cut F U) :=
    edgeAtLeast fun x hx => Nat.le_of_not_lt fun e => h ⟨x,hx,e⟩
  have low (x) (hx : U x) (k : Nat) (h : 3+k ≤ count (remote F U x)) :
      (count (remote F U x) : Int)*k + 2*(into F U x : Int)*((count U : Int)-6) ≤
        2*edges (cut F U) := by
    have er := remoteEdges tf hx
    have lb := edgeAtLeast (W := remote F U x) (F := F) (k := k) fun _ hy => by
      have := degree2 tf (remote_bound m.alpha hx) hy
      omega
    change edges (cut F U) = edges (cut F (remote F U x)) + over (N F U x) _ at er
    have s : (count (N F U x) : Int)*((count U : Int)-6) ≤
        over (N F U x) (fun z => (into F U z : Int)) := by
      rw [← total_keep]
      apply total_le
      intro z
      by_cases hz : N F U x z
      · have := degree3 tf m.alpha hz.1
        simp [keep,hz]
        omega
      · simp [keep,hz]
    rw [show count (N F U x) = into F U x from rfl] at s
    rw [Int.mul_assoc]
    omega
  refine ⟨?_,?_,?_,dense8 tf m.alpha⟩
  · intro n
    by_cases e : ∃ x, U x ∧ into F U x < 1
    · obtain ⟨x,hx,d⟩ := e
      have := remote_count F hx
      have h := low x hx 1 (by omega)
      rw [n] at h
      omega
    · have := high e
      omega
  · intro n
    by_cases e : ∃ x, U x ∧ into F U x < 1
    · obtain ⟨x,hx,d⟩ := e
      have := remote_count F hx
      have h := low x hx 2 (by omega)
      rw [n] at h
      omega
    · have := high e
      omega
  · intro n
    by_cases e : ∃ x, U x ∧ into F U x < 2
    · obtain ⟨x,hx,d⟩ := e
      have := remote_count F hx
      have := degree3 tf m.alpha hx
      have h := low x hx 2 (by omega)
      rw [n] at h
      omega
    · have := high e
      omega



omit m in
private theorem erase {x : V} (hx : U x) (F : Host) :
    edges (cut F U) = edges (cut F (fun y => U y ∧ y ≠ x)) + into F U x := by
  let P := fun y => U y ∧ y ≠ x
  have eq : over U (fun z => (into F U z : Int)) =
      over P (fun z => (into F P z : Int)) + into F U x +
      (count (N F U x) : Int) * 1 := by
    unfold over
    have sing := total_keep (fun y => y = x) (into F U x : Int)
    rw [count_singleton,Int.ofNat_one,Int.one_mul] at sing
    rw [← sing,← total_keep,← total_add,← total_add]
    apply total_congr
    intro z
    by_cases e : z = x
    · subst z
      simp [keep,hx,P,N,F.loopless]
    by_cases hz : U z
    · have d : into F U z = count (N F U z) := rfl
      by_cases a : F.adj x z
      · have l := Rows.more (S := N F U z) (x := x) ⟨hx,F.symm a⟩
        have ex : (fun y => N F U z y ∧ y ≠ x) = (fun y => P y ∧ F.adj z y) := by
          funext y
          exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
        rw [ex] at l
        change into F P z + 1 = into F U z at l
        simp only [keep,if_pos hz,if_neg e,if_pos (show P z from ⟨hz,e⟩),
          if_pos (show N F U x z from ⟨hz,a⟩)]
        omega
      · have ex : N F U z = N F P z := by
          funext y
          exact propext ⟨fun h => ⟨⟨h.1,fun eq => a (eq ▸ F.symm h.2)⟩,h.2⟩,
            fun h => ⟨h.1.1,h.2⟩⟩
        have l : into F U z = into F P z := congrArg count ex
        simp only [keep,if_pos hz,if_neg e,if_pos (show P z from ⟨hz,e⟩),
          if_neg (show ¬ N F U x z from fun h => a h.2)]
        omega
    · simp [keep,P,N,e,hz]
  rw [countIntoSum,countIntoSum,show count (N F U x) = into F U x from rfl] at eq
  change _ = edges (cut F P) + _
  omega

private theorem sevenPair {a b : V} (n : count U = 7) (ha : U a) (hb : U b)
    (da : into F U a = 3) (db : into F U b = 3) (ab : F.adj a b) :
    8 ≤ edges (cut F U) := by
  have ex : ∃ z, U z ∧ ¬ F.adj a z ∧ ¬ F.adj b z := by
    apply Classical.byContradiction
    intro no
    have l := count_cover_le (U := U) (S := N F U a) (T := N F U b) fun y hy => by
      by_cases h : F.adj a y
      · exact .inl ⟨hy,h⟩
      · exact .inr ⟨hy,Classical.byContradiction fun e => no ⟨y,hy,h,e⟩⟩
    change count U ≤ into F U a + into F U b at l
    omega
  obtain ⟨z,hz,az,bz⟩ := ex
  have near (x) (dx : into F U x = 3) (off : ¬ F.adj x z) :
      ∃ y, N F U x y ∧ F.adj z y := by
    apply Classical.byContradiction
    intro no
    have h := remote_bound (h := 2) m.alpha hz (N F U x)
      (fun i u => ⟨u.1,fun e => off (e ▸ u.2),fun t => no ⟨i,u,t⟩⟩)
      (fun i j u v e => m.family.tf x i j ⟨u.2,e,F.symm v.2⟩)
    change into F U x ≤ 2 at h
    omega
  obtain ⟨y,hy,yz⟩ := near a da az
  obtain ⟨w,hw,wz⟩ := near b db bz
  let P := fun t => U t ∧ t ≠ a
  let Q := fun t => P t ∧ t ≠ b
  let R := fun t => Q t ∧ t ≠ z
  have hbp : P b := ⟨hb,fun e => F.loopless a (e ▸ ab)⟩
  have hzq : Q z := ⟨⟨hz,fun e => bz (e.symm ▸ F.symm ab)⟩,
    fun e => az (e.symm ▸ ab)⟩
  have yq : Q y := ⟨⟨hy.1,fun e => F.loopless a (e ▸ hy.2)⟩,fun e => bz (e ▸ F.symm yz)⟩
  have wq : Q w := ⟨⟨hw.1,fun e => az (e ▸ F.symm wz)⟩,fun e => F.loopless b (e ▸ hw.2)⟩
  have dz : 2 ≤ into F Q z := by
    apply Nat.le_of_not_lt
    intro lo
    have eq := one (A := N F Q z) (show into F Q z ≤ 1 by omega) ⟨yq,yz⟩ ⟨wq,wz⟩
    exact m.family.tf a b y ⟨ab,eq.symm ▸ hw.2,F.symm hy.2⟩
  have dp : 2 ≤ into F P b := by
    have e := count_cover_le (U := N F U b) (S := N F P b) (T := fun t => t = a)
      (fun t h => (Classical.em (t = a)).symm.imp_left (fun ne => ⟨⟨h.1,ne⟩,h.2⟩))
    rw [count_singleton] at e
    change into F U b ≤ into F P b + 1 at e
    omega
  have nr : count R = 4 := by
    have l : count P + 1 = count U := Rows.more ha
    have l' : count Q + 1 = count P := Rows.more hbp
    have l'' : count R + 1 = count Q := Rows.more hzq
    omega
  have er : 1 ≤ edges (cut F R) := by
    apply Int.le_of_not_gt
    intro no
    have h := countIntoSum F R
    have gg : ∀ t, R t → (0 : Int) ≤ into F R t := fun _ _ => by omega
    have eq := tight gg (by rw [h,constSum (k := 0) (fun _ _ => rfl)]; omega)
    have := m.alpha R (fun _ r => r.1.1.1) (by
      intro i j ri rj e
      have l : count (fun t => t = j) ≤ into F R i := count_mono fun _ h =>
        h.symm ▸ (show N F R i j from ⟨rj,e⟩)
      rw [count_singleton] at l
      have := eq i ri
      omega)
    omega
  have h1 : edges (cut F U) = edges (cut F P) + into F U a := erase ha F
  have h2 : edges (cut F P) = edges (cut F Q) + into F P b := erase hbp F
  have h3 : edges (cut F Q) = edges (cut F R) + into F Q z := erase hzq F
  omega

/-- At seven missed vertices a triple using only five edges would
leave an adjacent pair each having degree three. Deleting that pair
and their common missed vertex forces at least eight base edges. -/
private theorem three7 (ti : T i) (d : count (D i) = 3) (n : count U = 7)
    (few : edges (cut F U) ≤ 7) : 6 ≤ flow F U (D i) := by
  apply Int.le_of_not_gt
  intro no
  have eq := flow_eq F U (D i)
  have nn := cost_nonneg F U (D i)
  have cap := w1 m.family.tf (W := unpaid F U (D i)) fun _ s ind => by
    have := m.rem ti s ind
    omega
  have small (y) (hy : U y) : into F (D i) y ≤ 1 := by
    have lo : ∀ z, U z → (0 : Int) ≤ max 0 ((into F (D i) z : Int)-1) :=
      fun _ _ => by omega
    have h := tight lo (by
      change cost F U (D i) ≤ over U (fun _ => 0)
      rw [constSum (k := 0) (fun _ _ => rfl)]
      omega) y hy
    omega
  have reg (y) (hy : unpaid F U (D i) y) : into F U y = 3 := by
    have miss (v) (hv : D i v) (e : F.adj v y) : False := by
      have l : count (fun t => t = v) ≤ into F (D i) y := count_mono fun _ h =>
        h.symm ▸ (show N F (D i) y v from ⟨hv,F.symm e⟩)
      rw [count_singleton,hy.2] at l
      omega
    obtain ⟨A',ai,c,f⟩ := missRestrict m.family i (m.sub i ti) hy.1 miss
    have t : (fun v => i = i ∧ D i v) = D i :=
      funext fun _ => propext ⟨And.right,fun h => ⟨rfl,h⟩⟩
    have := m.a
    have l := saturatedSingles f ai (by rw [t]; omega)
    rw [t] at l
    have r := count_mono (S := remote F U y) (T := fun z =>
      remote F U y z ∧ into F (D i) z ≤ 1) (fun z h => ⟨h,small z h.1⟩)
    have := remote_count F hy.1
    have := degree3 m.family.tf m.alpha hy.1
    omega
  obtain ⟨a,ha⟩ := pick (show 0 < count (unpaid F U (D i)) by omega)
  have size := Rows.more ha
  obtain ⟨b,hb,ne⟩ := pick (show 0 < count (fun z => unpaid F U (D i) z ∧ z ≠ a) by omega)
  have ab : F.adj a b := by
    apply Classical.byContradiction
    intro off
    let S := fun z => z = a ∨ z = b
    have lim := m.rem ti (S := S)
      (fun _ h => h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) (by
        rintro x y (rfl|rfl) (rfl|rfl)
        · exact F.loopless _
        · exact off
        · exact fun e => off (F.symm e)
        · exact F.loopless _)
    have l := count_disjoint_le (S := fun z => z = a) (T := fun z => z = b)
      (U := S) (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h k => ne (k.symm.trans h))
    rw [count_singleton,count_singleton] at l
    omega
  have := m.sevenPair n ha.1 hb.1 (reg a ha) (reg b hb) ab
  omega

end Layout

/-- (missed order, missed edges, three mask sizes). The order-eight
case is impossible even before testing any cross edges. -/
def rows (r : Nat) (e : Int) (a b c : Nat) : Prop :=
  (r = 5 ∧ 2 ≤ e ∧ e ≤ 3 ∧ a = 4 ∧ b = 4 ∧ c = 4) ∨
  (r = 6 ∧ 3 ≤ e ∧ e ≤ 5 ∧ a = 4 ∧ b = 4 ∧ c = 3) ∨
  (r = 7 ∧ e = 6 ∧ a = 4 ∧ b = 4 ∧ c = 2) ∨
  (r = 7 ∧ e = 6 ∧ a = 4 ∧ b = 3 ∧ c = 3)

theorem Layout.classify (m : Layout F A U T D) (p : Three T i j k)
    (hij : count (D j) ≤ count (D i)) (hjk : count (D k) ≤ count (D j)) :
    rows (count U) (edges (cut F U)) (count (D i)) (count (D j)) (count (D k)) := by
  have h := zoneCard m.family m.sub
  rw [p.sum,m.n] at h
  have z := w3 m.family.tf m.alpha
  have hi := m.size p.ti
  have split : count U = 5 ∨ count U = 6 ∨ count U = 7 ∨ count U = 8 := by omega
  have eq := m.flow_sum p
  unfold rows
  rcases split with r|r|r|r
  · have d : count (D i) = 4 ∧ count (D j) = 4 ∧ count (D k) = 4 := by omega
    have := (m.fees p.ti).2.2.2 d.1
    have := (m.fees p.tj).2.2.2 d.2.1
    have := (m.fees p.tk).2.2.2 d.2.2
    exact .inl ⟨r,m.sparse.1 r,by omega,d⟩
  · have d : count (D i) = 4 ∧ count (D j) = 4 ∧ count (D k) = 3 := by omega
    have := (m.fees p.ti).2.2.2 d.1
    have := (m.fees p.tj).2.2.2 d.2.1
    have := (m.fees p.tk).2.2.1 d.2.2
    exact .inr (.inl ⟨r,m.sparse.2.1 r,by omega,d⟩)
  · right; right
    have := m.sparse.2.2.1 r
    by_cases four : count (D j) = 4
    · have d : count (D i) = 4 ∧ count (D j) = 4 ∧ count (D k) = 2 := by omega
      have := (m.fees p.ti).2.2.2 d.1
      have := (m.fees p.tj).2.2.2 d.2.1
      have := (m.fees p.tk).2.1 d.2.2
      exact .inl ⟨r,by omega,d⟩
    · have d : count (D i) = 4 ∧ count (D j) = 3 ∧ count (D k) = 3 := by omega
      have := (m.fees p.ti).2.2.2 d.1
      have := (m.fees p.tj).2.2.1 d.2.1
      have := (m.fees p.tk).2.2.1 d.2.2
      have he : edges (cut F U) ≤ 7 := by omega
      have := m.three7 p.tj d.2.1 r he
      have := m.three7 p.tk d.2.2 r he
      exact .inr ⟨r,by omega,d⟩
  · have := m.sparse.2.2.2 r
    by_cases four : count (D i) = 4
    · have := (m.fees p.ti).2.2.2 four
      have t : count (D j) = 3 ∨ count (D j) = 4 := by omega
      rcases t with t|t
      · have := (m.fees p.tj).2.2.1 t
        have := (m.fees p.tk).2.1 (by omega)
        omega
      · have := (m.fees p.tj).2.2.2 t
        have := (m.fees p.tk).1
        omega
    · have := (m.fees p.ti).2.2.1 (by omega)
      have := (m.fees p.tj).2.2.1 (by omega)
      have := (m.fees p.tk).2.2.1 (by omega)
      omega

/-- Every non-neighbour of x must see some member of the
independent five-set somewhere. This condition couples all three groups. -/
theorem Layout.distance (m : Layout F A U T D) (hx : U x) {y : V}
    (hy : zone U T D y) (off : ¬ F.adj x y) :
    ∃ z, zone U T D z ∧ F.adj x z ∧ F.adj y z := by
  apply Classical.byContradiction
  intro no
  have h := remote_bound (h := 4) m.bound hy (N F (zone U T D) x)
    (fun i u => ⟨u.1,fun e => off (e ▸ u.2),fun t => no ⟨i,u.1,u.2,t⟩⟩)
    (fun i j u v e => m.family.tf x i j ⟨u.2,e,F.symm v.2⟩)
  change into F (zone U T D) x ≤ 4 at h
  rw [m.sat x hx] at h
  omega


/-- Conditions on one graph of minimal pair choices. The stronger
five-set limit on the union applies to the enlarged graph as well.
All distances from U to U use edges fixed by the incidence data. -/
structure Screen (M : Host) (A U T : Set67) (D : V → Set67) : Prop where
  candidate : Candidate M A U D
  a : count A = 10
  sub : ∀ i, T i → A i
  n : count (zone U T D) = 17
  sat : ∀ x, U x → into M (zone U T D) x = 5
  cover : ∀ x y, U x → U y → ¬ M.adj x y →
    ∃ z, zone U T D z ∧ M.adj x z ∧ M.adj y z
  maxDegree : ∀ x, into M (zone U T D) x ≤ 5
  minPossible : ∀ x, zone U T D x → 4 ≤ count (fun y => zone U T D y ∧ possible M A U D x y)
  enlarged : ∀ S : Set67, (∀ y, S y → zone U T D y) →
    (∀ x y, S x → S y → ¬ possible M A U D x y) → count S ≤ 5

theorem Layout.screen (m : Layout F A U T D) :
    ∃ M, Sub M F ∧ Fixed F M U ∧ Screen M A U T D ∧ edges (cut M U) = edges (cut F U) := by
  obtain ⟨M,le,fix,c⟩ := minimisePairs m.family
  have same : cut M U = cut F U :=
    Graph.ext (fun _ _ h => ⟨le h.1,h.2⟩) (fun _ _ h => ⟨fix _ _ h.2.1 h.1,h.2⟩)
  refine ⟨M,le,fix,⟨c,m.a,m.sub,m.n,?_,?_,?_,?_,?_⟩,by rw [same]⟩
  · intro x hx
    rw [← m.sat x hx]
    exact Nat.le_antisymm (into_mono le _ _) (count_mono fun y h => ⟨h.1,fix x y hx h.2⟩)
  · intro x y hx hy off
    obtain ⟨z,hz,xz,yz⟩ := m.distance hx (.inl hy) (fun e => off (fix x y hx e))
    exact ⟨z,hz,fix _ _ hx xz,fix _ _ hy yz⟩
  · exact fun x => Nat.le_trans (into_mono le _ _) (degree_top m.family.tf m.bound x)
  · intro x hx
    apply Nat.le_trans (minimum17 m.family.tf m.bound m.n hx)
    exact count_mono fun _ h => ⟨h.1,possible_of_edge m.family le fix h.2⟩
  · intro S s ind
    exact m.bound S s (fun _ _ a b e => ind _ _ a b (possible_of_edge m.family le fix e))

/-- The remaining three-mask test. It requires only four size patterns
over bases of five to seven vertices, with the fixed-edge and possible-edge
checks in Screen. The actual completion is available whenever the
enlargement is too coarse. All unused anchor groups are empty. -/
def Test : Prop :=
  ∀ {M F : Host} {A U T : Set67} {D : V → Set67} {i j k : V}, Screen M A U T D →
    Sub M F → Fixed F M U → Layout F A U T D → 40 ≤ edges (cut F (zone U T D)) →
    (∀ u, ¬ T u → count (D u) = 0) → Three T i j k →
    rows (count U) (edges (cut M U)) (count (D i)) (count (D j)) (count (D k)) → False

theorem noMask17 (dense : Seventeen.NoMasks) (test : Test) : NoMaskTriple 5 17 := by
  intro F W T p n
  obtain ⟨B,m⟩ := rotate noMask12 p n
  obtain ⟨i,j,k,q,s,t⟩ := sorted (tripleMasks F W T) p.size
  have r := m.classify q s t
  obtain ⟨M,le,fix,c,e⟩ := m.screen
  have b : Seventeen.Base F (zone (missed F W T) T (tripleMasks F W T)) :=
    ⟨p.tf,m.bound,m.n⟩
  exact test c le fix m (b.sharp dense) (fun _ off => count_empty fun _ h => off h.1) q (by rw [e]; exact r)

end Mask17
end Erdos151.Order67.Private41
