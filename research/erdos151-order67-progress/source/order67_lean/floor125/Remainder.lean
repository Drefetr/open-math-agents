import order67_lean.exterior41.Exterior41
import order67_lean.floor125.Joint

/-! The all-start case at degree eight. All degrees in the calculation are
in the individual witness or its common remainder. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41
open scoped Classical

def remSet (Q : Host) (x y : V) : Prop := support Q y ∧ y ≠ x ∧ ¬ Q.adj x y
abbrev remGraph (Q : Host) (x : V) := cut Q (remSet Q x)
noncomputable def shortage (Q : Host) (x : V) :=
  neighbours Q (fun v => max 0 (6 - (count (prescribed Q x v) : Int))) x

def RemainderTest (Q : Host) : Prop :=
  ∀ x, degree Q x = 8 →
    (∀ v, Q.adj x v → ¬ Blue (remGraph Q x) (prescribed Q x v)) →
    edges (remGraph Q x) ≤ 68 →
    67 ≤ edges (remGraph Q x) ∧ shortage Q x ≤ edges (remGraph Q x) - 65

structure RemainderInput (Q : Host) : Prop where
  path : ∀ F X, Sub F Q → Colourable F → order F ≤ 16 → NoTriangle F X →
    count X ≤ 3 → Blue F X

variable {Q F : Host} {x y z : V}

private theorem partCount {A B C : Set67} (p : ∀ i, C i ↔ A i ∨ B i)
    (dis : ∀ i, A i → ¬ B i) : count C = count A + count B :=
  Nat.le_antisymm (count_cover_le fun i => (p i).mp)
    (count_disjoint_le (fun i h => (p i).mpr (.inl h))
      (fun i h => (p i).mpr (.inr h)) dis)

private theorem peel {S : Set67} (h : S y) :
    count S = count (fun i => S i ∧ i ≠ y) + 1 := by
  have a := partCount (A := fun i => S i ∧ i ≠ y) (B := fun i => i = y) (C := S)
    (fun i => ⟨fun k => (Classical.em (i = y)).symm.imp_left (fun n => ⟨k,n⟩),
      fun k => k.elim And.left (fun e => e.symm ▸ h)⟩) (fun _ k => k.2)
  rwa [count_singleton] at a

theorem rem_size (n : order Q = 27) (hx : support Q x) :
    count (remSet Q x) + degree Q x = 26 := by
  have a := peel (S := support Q) hx
  have b := partCount (C := fun i => support Q i ∧ i ≠ x)
    (A := remSet Q x) (B := Q.adj x)
    (fun i => ⟨fun h => (Classical.em (Q.adj x i)).symm.imp_left (fun k => ⟨h.1,h.2,k⟩),
       fun h => h.elim (fun k => ⟨k.1,k.2.1⟩)
         (fun e => ⟨⟨x,Q.symm e⟩,fun t => Q.loopless _ (t ▸ e)⟩)⟩) (fun _ k => k.2.2)
  unfold order at n
  unfold degree
  rw [a,b] at n
  omega

theorem rem_degree (hy : remSet Q x y) :
    degree Q y = into Q (Q.adj x) y + degree (remGraph Q x) y := by
  rw [inside_degree hy]
  apply partCount
  · intro i
    constructor
    · intro e
      by_cases h : Q.adj x i
      · exact .inl ⟨h,e⟩
      · exact .inr ⟨⟨⟨y,Q.symm e⟩,fun t => hy.2.2 (t ▸ Q.symm e),h⟩,e⟩
    · exact fun h => h.elim And.right And.right
  · exact fun _ a b => b.1.2.2 a.1

/-- If all neighbours of a remainder vertex were in H, identifying it
with x would pull a colouring of a proper subgraph back to Q. -/
theorem rem_positive (m : Minimal Q) (hy : remSet Q x y) :
    1 ≤ degree (remGraph Q x) y := by
  apply Classical.byContradiction
  intro no
  have covered (i) (e : Q.adj y i) : Q.adj x i := by
    apply Classical.byContradiction
    intro miss
    have ri : remSet Q x i := ⟨⟨y,Q.symm e⟩,fun t => hy.2.2 (t ▸ Q.symm e),miss⟩
    have h : count (fun j => j = i) ≤ degree (remGraph Q x) y :=
      count_mono fun j a => a.symm ▸ (show (remGraph Q x).adj y i from ⟨e,hy,ri⟩)
    exact no (by rw [count_singleton] at h; exact h)
  let f := fun i => if i = y then x else i
  have map (i j) (e : Q.adj i j) : (minus Q y).adj (f i) (f j) := by
    by_cases a : i = y
    · subst i
      have b : j ≠ y := fun k => Q.loopless _ (k ▸ e)
      simp only [f,if_pos rfl,if_neg b]
      exact ⟨covered j e,Ne.symm hy.2.1,b⟩
    by_cases b : j = y
    · subst j
      simp only [f,if_neg a,if_pos rfl]
      exact ⟨Q.symm (covered i (Q.symm e)),a,Ne.symm hy.2.1⟩
    simp only [f,if_neg a,if_neg b]
    exact ⟨e,a,b⟩
  obtain ⟨v,e⟩ := hy.1
  obtain ⟨c,g⟩ := unrestricted m (Q.symm e)
  exact m.1 ⟨fun i j => c (f i) (f j),fun i j => g.1 _ _,
    fun i j k a b d => g.2 _ _ _ (map i j a) (map j k b) (map k i d)⟩

private theorem minus_degree (F : Host) (y z : V) (ne : z ≠ y) :
    (degree (minus F y) z : Int) = degree F z - keep (F.adj z y) 1 := by
  unfold minus
  rw [inside_degree (G := F) (S := fun i => i ≠ y) ne]
  by_cases h : F.adj z y
  · have p := peel (S := F.adj z) h
    have eq : (fun i => F.adj z i ∧ i ≠ y) = (fun i => i ≠ y ∧ F.adj z i) :=
      funext fun _ => propext and_comm
    rw [eq] at p
    simp only [keep,if_pos h,into,degree]
    rw [p]
    simp
  · have s : degree F z = into F (fun i => i ≠ y) z :=
      Nat.le_antisymm (count_mono fun _ e => ⟨fun t => h (t ▸ e),e⟩)
        (count_mono fun _ e => e.2)
    simp [keep,h,s]

theorem minus_edges (F : Host) (y : V) :
    edges F = edges (minus F y) + degree F y := by
  have a : total (fun i => (degree F i : Int)) = total (fun i =>
      (degree (minus F y) i : Int) + keep (F.adj y i) 1 + keep (i = y) (degree F y)) := by
    apply total_congr
    intro i
    by_cases e : i = y
    · subst i
      have off : degree (minus F y) y = 0 := count_empty (fun _ h => h.2.1 rfl)
      simp [keep,F.loopless,off]
    · rw [minus_degree F y i e]
      have eq : F.adj i y = F.adj y i := propext ⟨fun k => F.symm k,fun k => F.symm k⟩
      simp [keep,eq,e]
  rw [total_add,total_add,sum_degree,sum_degree,twice_edges,twice_edges,indicator,
    total_keep,count_singleton] at a
  unfold degree
  unfold degree at a
  omega


theorem missed_restores (k : K4Free F) {X : Set67} (bad : ¬ Blue F X)
    (low : degree F y ≤ 7) (off : ¬ X y) : ¬ Blue (minus F y) X := by
  rintro ⟨c,g,b⟩
  obtain ⟨d,h,eq⟩ := WitnessCore.restore_vertex (v := y) (Q := F) g
    (WitnessCore.split_of_le_seven (k y) low)
  apply bad
  refine ⟨d,h,?_⟩
  intro i j hi hj e
  have t : (minus F y).adj i j :=
    ⟨e,fun z => off (z ▸ hi),fun z => off (z ▸ hj)⟩
  exact (eq _ _ t).trans (b _ _ hi hj t)

/-- A pivot leaves at most one other non-neighbour, or the link is a matching. -/
theorem four_partition (k : K4Free F) (low : degree F y ≤ 4) :
    ∃ b : V → Bool, ∀ i j, F.adj y i → F.adj y j → F.adj i j → b i ≠ b j := by
  let S := F.adj y
  by_cases pivot : ∃ v, S v ∧ 2 ≤ into F S v
  · obtain ⟨v,hv,p⟩ := pivot
    let A := fun i => S i ∧ F.adj v i
    let B := fun i => S i ∧ i ≠ v ∧ ¬ F.adj v i
    have dis := count_disjoint_le (U := fun i => S i ∧ i ≠ v) (S := A) (T := B)
      (fun i h => ⟨h.1,fun e => F.loopless v (e ▸ h.2)⟩)
      (fun _ h => ⟨h.1,h.2.1⟩) (fun _ a b => b.2.2 a.2)
    have size := peel (S := S) hv
    change count S ≤ 4 at low
    change 2 ≤ count A at p
    have small : count B ≤ 1 := by omega
    refine ⟨fun i => decide (F.adj v i),?_⟩
    intro i j hi hj e eq
    have iff : F.adj v i ↔ F.adj v j := decide_eq_decide.mp eq
    by_cases vi : F.adj v i
    · exact k y v i j hv hi hj ⟨vi,e,F.symm (iff.mp vi)⟩
    have vj := mt iff.mpr vi
    have a : B i := ⟨hi,fun t => vj (t ▸ e),vi⟩
    have b : B j := ⟨hj,fun t => vi (t ▸ F.symm e),vj⟩
    exact F.loopless j (one small a b ▸ e)
  · let P := fun i => ∃ j, S j ∧ F.adj i j ∧ i < j
    have orient (i j) (hi : S i) (hj : S j) (e : F.adj i j) (lt : i < j) :
        P i ∧ ¬ P j := by
      refine ⟨⟨j,hj,e,lt⟩,?_⟩
      rintro ⟨t,ht,jt,jt'⟩
      have small : into F S j ≤ 1 :=
        Nat.le_of_not_gt fun high => pivot ⟨j,hj,high⟩
      have eq : i = t := one (A := fun i => S i ∧ F.adj j i) small ⟨hi,F.symm e⟩ ⟨ht,jt⟩
      exact Nat.lt_irrefl _ (Nat.lt_trans lt (eq.symm ▸ jt' : j < i))
    refine ⟨fun i => decide (P i),?_⟩
    intro i j hi hj e eq
    have iff : P i ↔ P j := decide_eq_decide.mp eq
    by_cases lt : i < j
    · have a := orient i j hi hj e lt
      exact a.2 (iff.mp a.1)
    · have gt : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt)
        (fun t => F.loopless _ (Fin.ext t ▸ e))
      have a := orient j i hj hi (F.symm e) gt
      exact a.2 (iff.mpr a.1)

private theorem blue_spokes {X : Set67} (k : K4Free F)
    (tf : NoTriangle F X) (xy : X y)
    (small : degree F y ≤ 3 ∨ (degree F y ≤ 4 ∧ into F X y ≤ 1)) :
    ∃ b : V → Bool, (∀ i j, F.adj y i → F.adj y j → F.adj i j → b i ≠ b j) ∧
      ∀ i, X i → F.adj y i → b i = true := by
  by_cases few : into F X y ≤ 1
  · obtain ⟨a,ok⟩ := four_partition k (show degree F y ≤ 4 by omega)
    by_cases any : ∃ i, X i ∧ F.adj y i
    · obtain ⟨i,p⟩ := any
      refine ⟨fun j => decide (a j = a i),?_,?_⟩
      · intro r s hr hs e eq
        have same : a r = a i ↔ a s = a i := decide_eq_decide.mp eq
        have ne := ok r s hr hs e
        cases ar : a r <;> cases as' : a s <;> cases ai : a i <;> simp [ar,as',ai] at ne same
      · intro j hj e
        have eq : j = i := one (A := fun i => X i ∧ F.adj y i) few ⟨hj,e⟩ p
        simp [eq]
    · exact ⟨a,ok,fun i h e => (any ⟨i,h,e⟩).elim⟩
  · let A := fun i => X i ∧ F.adj y i
    let B := fun i => ¬ X i ∧ F.adj y i
    have dis := count_disjoint_le (S := A) (T := B) (U := F.adj y)
      (fun _ h => h.2) (fun _ h => h.2) (fun _ a b => b.1 a.1)
    have three : degree F y ≤ 3 := small.resolve_right (fun h => few h.2)
    change ¬ count A ≤ 1 at few
    unfold degree at three
    have l : count B ≤ 1 := by omega
    refine ⟨fun i => decide (X i),?_,fun _ h _ => decide_eq_true h⟩
    intro i j hi hj e eq
    have iff : X i ↔ X j := decide_eq_decide.mp eq
    by_cases h : X i
    · exact tf y i j xy h (iff.mp h) ⟨hi,e,F.symm hj⟩
    · have t : i = j := one l ⟨h,hi⟩ ⟨mt iff.mpr h,hj⟩
      exact F.loopless j (t ▸ e)

theorem restore_spokes {X : Set67} (bad : ¬ Blue F X) (b : V → Bool)
    (ok : ∀ i j, F.adj y i → F.adj y j → F.adj i j → b i ≠ b j)
    (blue : ∀ i, X i → F.adj y i → b i = true) : ¬ Blue (minus F y) X := by
  rintro ⟨c,g,p⟩
  let f := fun i j => if i = y then b j else if j = y then b i else c i j
  have sym (i j) : f i j = f j i := by
    by_cases a : i = y <;> by_cases t : j = y <;> simp [f,a,t,g.1 i j]
  have centre (i j) (hi : F.adj y i) (e : F.adj i j) (hj : F.adj j y)
      (a : f y i = f i j) (t : f i j = f j y) : False := by
    apply ok i j hi (F.symm hj) e
    simpa [f] using (a.trans t).trans (sym j y)
  apply bad
  refine ⟨f,⟨sym,?_⟩,?_⟩
  · rintro i j l ij jl li ⟨a,t⟩
    by_cases iy : i = y
    · subst i; exact centre j l ij jl li a t
    by_cases jy : j = y
    · subst j; exact centre l i jl li ij t (a.trans t).symm
    by_cases ly : l = y
    · subst l; exact centre i j li ij jl (a.trans t).symm a
    simp only [f,if_neg iy,if_neg jy,if_neg ly] at a t
    exact g.2 i j l ⟨ij,iy,jy⟩ ⟨jl,jy,ly⟩ ⟨li,ly,iy⟩ ⟨a,t⟩
  · intro i j h t e
    by_cases iy : i = y
    · subst i; simp [f,blue j t e]
    by_cases jy : j = y
    · subst j; simp [f,iy,blue i h (F.symm e)]
    simp [f,iy,jy,p i j h t ⟨e,iy,jy⟩]

theorem small_restores {X : Set67} (k : K4Free F)
    (tf : NoTriangle F X) (bad : ¬ Blue F X)
    (small : degree F y ≤ 3 ∨ (degree F y ≤ 4 ∧ into F X y ≤ 1)) :
    ¬ Blue (minus F y) X := by
  by_cases xy : X y
  case neg => exact missed_restores k bad (by omega) xy
  obtain ⟨b,ok,blue⟩ := blue_spokes k tf xy small
  exact restore_spokes bad b ok blue

theorem exists_nbr (h : 1 ≤ degree F y) : support F y := by
  apply Classical.byContradiction
  intro no
  have := isolated no
  omega

/-- A degree-four vertex seeing all starts has at most one prescribed
neighbour for some start. Otherwise every edge of H splits its four
neighbours into two complementary pairs, giving a bipartition of H. -/
theorem fourth (m : Minimal Q) (k : K4Free Q) (hx : support Q x)
    (sees : ∀ v, Q.adj x v → Q.adj v y)
    (low : degree (remGraph Q x) y = 4) :
    ∃ v, Q.adj x v ∧ into (remGraph Q x) (prescribed Q x v) y ≤ 1 := by
  let R := remGraph Q x
  let P := fun v i => prescribed Q x v i ∧ R.adj y i
  apply Classical.byContradiction
  intro no
  have two (v) (h : Q.adj x v) : 2 ≤ count (P v) :=
    Nat.le_of_not_gt fun small => no ⟨v,h,Nat.le_of_lt_succ small⟩
  have deg : degree R y = 4 := low
  obtain ⟨a,ea⟩ := exists_nbr (show 1 ≤ degree R y by omega)
  apply WitnessCore.no_split m hx
  refine ⟨fun v => decide (Q.adj v a),?_⟩
  intro i j _ _ hi hj e same
  have dis (b) (p : P i b) (q : P j b) : False :=
    k y i j b (Q.symm (sees i hi)) (Q.symm (sees j hj)) p.2.1 ⟨e,q.1.1,Q.symm p.1.1⟩
  have yes (v) (h : Q.adj v a) : P v a := ⟨⟨h,ea.2.2.2⟩,ea⟩
  have iff : Q.adj i a ↔ Q.adj j a := decide_eq_decide.mp same
  have miss : ¬ (P i a ∨ P j a) := fun h =>
    h.elim (fun p => dis a p (yes j (iff.mp p.1.1))) (fun q => dis a (yes i (iff.mpr q.1.1)) q)
  have lt := count_lt (S := fun b => P i b ∨ P j b) (T := R.adj y)
    (fun _ s => s.elim And.right And.right) ea miss
  have add := count_disjoint_le (S := P i) (T := P j) (U := fun b => P i b ∨ P j b)
    (fun _ h => .inl h) (fun _ h => .inr h) dis
  have := two i hi
  have := two j hj
  unfold degree at deg
  omega

private theorem no_middle (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ v, support Q v → degree Q v ≤ 12)
    (sizes : ∀ i v, Q.adj i v → count (prescribed Q i v) ≤ 9)
    (floor : Failure65 Q) (d : degree Q x = 8)
    (bad : ∀ v, Q.adj x v → ¬ Blue (remGraph Q x) (prescribed Q x v))
    (few : edges (remGraph Q x) ≤ 68)
    (hy : remSet Q x y) (small : degree (remGraph Q x) y ≤ 7) :
    degree (remGraph Q x) y ≤ 3 := by
  let R := remGraph Q x
  have low : degree R y ≤ 7 := small
  have hx := exists_nbr (show 1 ≤ degree Q x by omega)
  have sub : Sub R Q := cut_sub ..
  have tf (v) : NoTriangle R (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono sub)
  have must (v) (e : Q.adj x v) (del : ¬ Blue (minus R y) (prescribed Q x v)) :
      degree R y ≤ 3 := by
    have ok : Colourable R := m.2 _ sub (fun rev => (rev e).2.1.2.1 rfl)
    have le : Sub (minus R y) R := cut_sub ..
    have b := floor _ _ (le.trans sub) (k.mono (le.trans sub)) (ok.mono le)
      (fun i j l a b c t => tf v i j l a b c (t.mono le)) (sizes x v e) del
    rw [twice_edges] at b
    have := minus_edges R y
    change edges R ≤ 68 at few
    omega
  by_cases sees : ∀ v, Q.adj x v → Q.adj v y
  · have all : degree Q x ≤ into Q (Q.adj x) y :=
      count_mono fun v h => ⟨h,Q.symm (sees v h)⟩
    have := rem_degree hy
    have := hi y hy.1
    by_cases four : degree (remGraph Q x) y = 4
    · obtain ⟨v,e,one⟩ := fourth m k hx sees four
      exact must v e (small_restores (k.mono sub) (tf v) (bad v e) (.inr ⟨Nat.le_of_eq four,one⟩))
    · omega
  · obtain ⟨v,no⟩ := Classical.not_forall.mp sees
    obtain ⟨e,miss⟩ := Classical.not_imp.mp no
    exact must v e (missed_restores (k.mono sub) (bad v e) low (fun h => miss h.1))

private theorem two_small (m : Minimal Q) (n : order Q = 27) (d : degree Q x = 8)
    (few : edges (remGraph Q x) ≤ 68)
    (no : ∀ i, remSet Q x i → degree (remGraph Q x) i ≤ 7 →
      degree (remGraph Q x) i ≤ 3) :
    ∃ y z, remSet Q x y ∧ remSet Q x z ∧ y ≠ z ∧
      degree (remGraph Q x) y ≤ 3 ∧ degree (remGraph Q x) z ≤ 3 := by
  let R := remGraph Q x
  let L := fun i => remSet Q x i ∧ degree R i ≤ 3
  have a : total (fun i => keep (remSet Q x i) 8 - keep (L i) 7) ≤
      total (fun i => (degree R i : Int)) := by
    apply total_le
    intro i
    by_cases h : remSet Q x i
    · have pos : 1 ≤ degree R i := rem_positive m h
      have b : degree R i ≤ 7 → degree R i ≤ 3 := no i h
      by_cases g : degree R i ≤ 3
      · simp [L,keep,h,g]; omega
      · have : 8 ≤ degree R i := Nat.le_of_not_gt (fun lt => g (b (Nat.le_of_lt_succ lt)))
        simp [L,keep,h,g]; omega
    · simp [L,keep,h]
  rw [total_sub,total_keep,total_keep,sum_degree,twice_edges] at a
  have size := rem_size n (exists_nbr (show 1 ≤ degree Q x by omega))
  change edges R ≤ 68 at few
  have two : 2 ≤ count L := by omega
  have existsMem {P : Set67} (p : 1 ≤ count P) : ∃ i, P i := by
    apply Classical.byContradiction
    intro miss
    have := count_empty (S := P) (fun i h => miss ⟨i,h⟩)
    omega
  obtain ⟨y,hy⟩ := existsMem (show 1 ≤ count L by omega)
  have peelY := peel (S := L) hy
  obtain ⟨z,hz,ne⟩ := existsMem (show 1 ≤ count (fun i => L i ∧ i ≠ y) by omega)
  exact ⟨y,z,hy.1,hz.1,Ne.symm ne,hy.2,hz.2⟩

private theorem not_adjacent (k : K4Free Q) (m : Minimal Q) (lo : MinEight Q)
    (d : degree Q x = 8) (hy : remSet Q x y) (hz : remSet Q x z)
    (cost : (degree (remGraph Q x) y : Int) + degree (remGraph Q x) z -
      keep ((remGraph Q x).adj z y) 1 ≤ 3) : ¬ Q.adj y z := by
  intro e
  rw [show keep ((remGraph Q x).adj z y) 1 = 1 from
    if_pos (show (remGraph Q x).adj z y from ⟨Q.symm e,hz,hy⟩)] at cost
  let A := fun i => Q.adj x i ∧ Q.adj y i
  let B := fun i => Q.adj x i ∧ Q.adj z i
  let C := fun i => Q.adj y i ∧ Q.adj z i
  have cover := count_cover_le (U := B) (S := C) (T := fun i => B i ∧ ¬ A i)
    (fun i h => (Classical.em (A i)).imp (fun p => ⟨p.2,h.2⟩) (fun k => ⟨h,k⟩))
  have dis := count_disjoint_le (S := A) (T := fun i => B i ∧ ¬ A i) (U := Q.adj x)
    (fun _ a => a.1) (fun _ b => b.1.1) (fun _ a b => b.2 a)
  have dy : degree Q y = count A + degree (remGraph Q x) y := rem_degree hy
  have dz : degree Q z = count B + degree (remGraph Q x) z := rem_degree hz
  have bound : count C + 4 ≤ degree Q y := codegree k m y z e
  have bound' := codegree k m z y (Q.symm e)
  have rev : (fun i => Q.adj z i ∧ Q.adj y i) = C := funext fun _ => propext and_comm
  rw [rev] at bound'
  have := lo y hy.1
  have := lo z hz.1
  change count (Q.adj x) = 8 at d
  have endpt : count C ≤ 3 := twoLight k m y z e (by omega) (by omega)
  omega

private theorem remove_two (m : Minimal Q) (n : order Q = 27)
    (d : degree Q x = 8) (hy : remSet Q x y) (hz : remSet Q x z) (ne : y ≠ z)
    (k : K4Free Q) (data : RemainderInput Q)
    (bad : ∀ v, Q.adj x v → ¬ Blue (minus (minus (remGraph Q x) y) z) (prescribed Q x v)) :
    shortage Q x ≤ (degree (remGraph Q x) y : Int) + degree (remGraph Q x) z := by
  let F := minus (minus (remGraph Q x) y) z
  have sub : Sub F Q := (cut_sub ..).trans ((cut_sub ..).trans (cut_sub ..))
  have hx := exists_nbr (show 1 ≤ degree Q x by omega)
  have size := rem_size n hx
  let S := fun i => remSet Q x i ∧ i ≠ y
  have a : count (remSet Q x) = count S + 1 := peel hy
  have b := peel (S := S) (show S z from ⟨hz,Ne.symm ne⟩)
  have cover : order F ≤ count (fun i => S i ∧ i ≠ z) := by
    apply count_mono
    rintro i ⟨j,e⟩
    exact ⟨⟨e.1.1.2.1,e.1.2.1⟩,e.2.1⟩
  have ord : order F ≤ 16 := by omega
  obtain ⟨v0,e0⟩ := hx
  have col : Colourable F := m.2 F sub (fun rev => (rev e0).1.1.2.1.2.1 rfl)
  let shift := fun i v => keep (Q.adj x v) (1 - keep (Q.adj i v) 1)
  have budget (i) (ri : remSet Q x i) : total (shift i) ≤ degree (remGraph Q x) i := by
    have eq : total (shift i) = total (fun v =>
        keep (Q.adj x v) 1 - keep (Q.adj x v ∧ Q.adj i v) 1) := by
      apply total_congr
      intro v
      by_cases p : Q.adj x v <;> simp [keep,shift,p]
    rw [eq,total_sub,indicator,indicator]
    have dg := rem_degree ri
    have eight : 8 ≤ degree Q i := by
      exact WitnessCore.witness_degree k (G := Q) (Q := Q)
        ⟨fun _ _ e => by
          obtain ⟨u,_,_,i',j',_,_⟩ := m.two_triangles e
          exact ⟨e,u,Q.symm i',Q.symm j'⟩,m⟩ ri.1
    let a := count (fun v => Q.adj x v ∧ Q.adj i v)
    have h : a + degree (remGraph Q x) i ≥ 8 := dg ▸ eight
    change (count (Q.adj x) : Int) - (a : Int) ≤ _
    change count (Q.adj x) = 8 at d
    omega
  apply Int.le_trans _ (Int.add_le_add (budget y hy) (budget z hz))
  unfold shortage neighbours
  rw [← total_add]
  apply total_le
  intro v
  by_cases xv : Q.adj x v
  case neg => simp [keep,shift,xv]
  let X := prescribed Q x v
  let X' := fun i => (X i ∧ i ≠ y) ∧ i ≠ z
  have four : 4 ≤ count X' := by
    apply Nat.le_of_not_gt
    intro small
    have tf : NoTriangle F X' := fun i j l p q r t =>
      k v i j l p.1.1.1 q.1.1.1 r.1.1.1 (t.mono sub)
    obtain ⟨c,g,blue⟩ := data.path F X' sub col ord tf (Nat.le_of_lt_succ small)
    exact bad v xv ⟨c,g,fun _ _ p q e =>
      blue _ _ ⟨⟨p,e.1.2.1⟩,e.2.1⟩ ⟨⟨q,e.1.2.2⟩,e.2.2⟩ e⟩
  have hits (i) (ri : remSet Q x i) : X i ↔ Q.adj i v :=
    ⟨fun h => Q.symm h.1,fun e => ⟨Q.symm e,ri.2⟩⟩
  have drop (T : Set67) (i) : (count T : Int) =
      count (fun j => T j ∧ j ≠ i) + keep (T i) 1 := by
    by_cases p : T i
    · simp [keep,p,peel (S := T) p]
    · have eq : (fun j => T j ∧ j ≠ i) = T :=
        funext fun _ => propext ⟨And.left,fun h => ⟨h,fun e => p (e ▸ h)⟩⟩
      simp [keep,p,eq]
  have u := drop X y
  have t := drop (fun j => X j ∧ j ≠ y) z
  rw [hits y hy] at u
  rw [show (X z ∧ z ≠ y) = X z from propext ⟨And.left,fun h => ⟨h,Ne.symm ne⟩⟩,hits z hz] at t
  change (count (fun j => X j ∧ j ≠ y) : Int) = (count X' : Int) + _ at t
  change keep (Q.adj x v) (max 0 (6 - (count X : Int))) ≤ _
  simp only [shift,keep,if_pos xv] at u t ⊢
  split <;> split <;> split at u <;> split at t <;> omega

/-- The same two deletions work for every start. -/
theorem remainder_pair (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (lo : ∀ v, support Q v → 8 ≤ degree Q v)
    (hi : ∀ v, support Q v → degree Q v ≤ 12)
    (sizes : ∀ i v, Q.adj i v → count (prescribed Q i v) ≤ 9)
    (floor : Failure65 Q) (d : degree Q x = 8)
    (bad : ∀ v, Q.adj x v → ¬ Blue (remGraph Q x) (prescribed Q x v))
    (few : edges (remGraph Q x) ≤ 68) :
    ∃ y z, remSet Q x y ∧ remSet Q x z ∧ y ≠ z ∧ ¬ Q.adj y z ∧
      (∀ v, Q.adj x v → ¬ Blue (minus (minus (remGraph Q x) y) z) (prescribed Q x v)) ∧
      2 ≤ (degree (remGraph Q x) y : Int) + degree (remGraph Q x) z ∧
      (degree (remGraph Q x) y : Int) + degree (remGraph Q x) z ≤ edges (remGraph Q x) - 65 := by
  let R := remGraph Q x
  obtain ⟨y,z,hy,hz,ne,dy,dz⟩ := two_small m n d few
    (fun _ h s => no_middle k m hi sizes floor d bad few h s)
  let F := minus (minus R y) z
  have subR : Sub R Q := cut_sub ..
  have subY : Sub (minus R y) Q := (cut_sub ..).trans subR
  have sub : Sub F Q := (cut_sub ..).trans subY
  have tf {J : Host} (s : Sub J Q) (v) : NoTriangle J (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono s)
  have after (v) (e : Q.adj x v) : ¬ Blue F (prescribed Q x v) := by
    have one := small_restores (k.mono subR) (tf subR v) (bad v e) (.inl dy)
    have le : degree (minus R y) z ≤ degree R z := degree_mono (cut_sub ..) z
    exact small_restores (k.mono subY) (tf subY v) one (.inl (Nat.le_trans le dz))
  obtain ⟨v,e⟩ := exists_nbr (show 1 ≤ degree Q x by omega)
  have col : Colourable F := m.2 F sub (fun rev => (rev e).1.1.2.1.2.1 rfl)
  have bound := floor F _ sub (k.mono sub) col (tf sub v) (sizes x v e) (after v e)
  rw [twice_edges] at bound
  have a := minus_edges R y
  have b : edges (minus R y) = edges F + degree (minus R y) z := minus_edges ..
  have c := minus_degree R y z (Ne.symm ne)
  change edges R ≤ 68 at few
  have no := not_adjacent k m lo d hy hz (by
    change (degree R y : Int) + degree R z - keep (R.adj z y) 1 ≤ 3
    omega)
  have off : ¬ R.adj z y := fun t => no (Q.symm t.1)
  rw [show keep (R.adj z y) 1 = 0 from if_neg off] at c
  have posY : 1 ≤ degree R y := rem_positive m hy
  have posZ : 1 ≤ degree R z := rem_positive m hz
  refine ⟨y,z,hy,hz,ne,no,after,?_,?_⟩
  · change 2 ≤ (degree R y : Int) + degree R z
    omega
  · change (degree R y : Int) + degree R z ≤ edges R - 65
    omega

/-- R14's degree-eight, all-start test uses no path lemma. -/
theorem remainder67 (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (lo : ∀ v, support Q v → 8 ≤ degree Q v)
    (hi : ∀ v, support Q v → degree Q v ≤ 12)
    (sizes : ∀ i v, Q.adj i v → count (prescribed Q i v) ≤ 9)
    (floor : Failure65 Q) (d : degree Q x = 8)
    (bad : ∀ v, Q.adj x v → ¬ Blue (remGraph Q x) (prescribed Q x v)) :
    67 ≤ edges (remGraph Q x) := by
  by_cases few : edges (remGraph Q x) ≤ 68
  · obtain ⟨_,_,_,_,_,_,_,a,b⟩ := remainder_pair k m n lo hi sizes floor d bad few
    omega
  · omega

/-- R15's stronger degree-eight test only needs the path input after
both deletions have been justified. -/
theorem remainder_bound (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (lo : ∀ v, support Q v → 8 ≤ degree Q v)
    (hi : ∀ v, support Q v → degree Q v ≤ 12)
    (sizes : ∀ i v, Q.adj i v → count (prescribed Q i v) ≤ 9)
    (floor : Failure65 Q) (data : RemainderInput Q) : RemainderTest Q := by
  intro x d bad few
  obtain ⟨y,z,hy,hz,ne,_,after,a,b⟩ := remainder_pair k m n lo hi sizes floor d bad few
  exact ⟨by omega,Int.le_trans (remove_two m n d hy hz ne k data after) b⟩

end Erdos151.Order67.Floor125
