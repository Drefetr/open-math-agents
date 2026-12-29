import Basic110

/-! Restoring a selection from the joined graph to the two original graphs.
    One common refill is used for both copies and for both triple colours. -/

namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86

open Classical in
private noncomputable def pick (T : Port → Prop) : Pick :=
  ⟨decide (T .a), decide (T .b), decide (T .c), decide (T .d),
   decide (T .e), decide (T .f)⟩

private theorem pick_size (T : Port → Prop) : sites.card T = size (pick T) := by
  classical
  have unit (t : Port) : (decide (T t)).toNat = tag T t := by
    by_cases h : T t <;> simp [tag, h]
  simp only [size, pick, unit, Nat.add_assoc]
  change tag T .a + (tag T .b + (tag T .c + (tag T .d + (tag T .e + (tag T .f + 0))))) = _
  rw [Nat.add_zero]

private theorem pick_internal {T : Port → Prop} (h : Independent link T) :
    internal (pick T) = true := by
  have ab := h .a .b
  have ac := h .a .c
  have af := h .a .f
  have bd := h .b .d
  have be := h .b .e
  have cd := h .c .d
  have ef := h .e .f
  simp [link, edge] at ab ac af bd be cd ef
  simp [internal, pick]
  grind

private theorem pick_cross {T U : Port → Prop}
    (ad : T .a → U .d → False) (bc : T .b → U .c → False)
    (ca : T .c → U .a → False) (db : T .d → U .b → False) :
    crossing (pick T) (pick U) = true := by
  simp [crossing, pick]
  grind

/-- A triple changes the right charge in the opposite copy. No right charge
for a second triple is needed, even for two nonempty selections. -/
private theorem account {u v : Pick} (iu : internal u = true) (iv : internal v = true)
    (cross : crossing u v = true) {l r p q : Nat}
    (hL : l + (left u).toNat + (left v).toNat ≤ p)
    (hR : r + (right u).toNat + (right v).toNat ≤ q)
    (r₀ : red u = true → r + 2 + (v.c || v.e).toNat ≤ q)
    (s₀ : blue u = true → r + 2 + (v.d || v.f).toNat ≤ q)
    (r₁ : red v = true → r + (u.d || u.f).toNat + 2 ≤ q)
    (s₁ : blue v = true → r + (u.c || u.e).toNat + 2 ≤ q) :
    l + r + (size u + size v) ≤ p+q := by
  obtain ⟨cu, _, mu⟩ := requests u iu
  obtain ⟨cv, _, mv⟩ := requests v iv
  have pay (t : Pick) (h : (red t || blue t) = true) : (left t).toNat = 1 := by
    have e : left t = true := by unfold left; unfold red blue at h; grind
    rw [e]; rfl
  by_cases hu : (red u || blue u) = true
  · have b := pay u hu
    rcases Bool.or_eq_true_iff.mp hu with h|h
    · have f := (forced u v iv).1 (.inl ⟨cross, h⟩)
      have a := r₀ h
      omega
    · have f := (forced u v iv).2 (.inl ⟨cross, h⟩)
      have a := s₀ h
      omega
  by_cases hv : (red v || blue v) = true
  · have b := pay v hv
    rcases Bool.or_eq_true_iff.mp hv with h|h
    · have f := (forced v u iu).2 (.inr ⟨cross, h⟩)
      have a := r₁ h
      omega
    · have f := (forced v u iu).1 (.inr ⟨cross, h⟩)
      have a := s₁ h
      omega
  rw [Bool.eq_false_iff.mpr hu] at cu
  rw [Bool.eq_false_iff.mpr hv] at cv
  simp only [Bool.toNat_false] at cu cv
  omega


variable {p q u v : Nat}

/-- At most one endpoint per pair, with its actual row clear. -/
private theorem choose_end {α : Type} {I : α → Prop} {z : α → Zone} {i flag : Bool}
    (ready : flag = true → ∃ b, Apart I (endRow z i b)) :
    ∃ T, Independent pair T ∧ ends.card T = flag.toNat ∧
      ∀ b, T b → Apart I (endRow z i b) := by
  cases flag
  · exact ⟨fun _ => False, fun _ _ h => False.elim h,
      by simp [ends, Enumeration.card], fun _ h => False.elim h⟩
  · obtain ⟨b, miss⟩ := ready rfl
    exact ⟨fun c => c = b, by rintro _ _ rfl rfl; exact fun h => h rfl,
      by cases b <;> simp [ends, Enumeration.card], by rintro _ rfl; exact miss⟩

private theorem restore_ends (A : Frame p u) {I : A.V → Prop} (hi : Independent A.K I)
    {a b : Bool} (ha : a = true → ∃ t, Apart I (endRow A.z false t))
    (hb : b = true → ∃ t, Apart I (endRow A.z true t)) :
    A.d.card I + a.toNat + b.toNat ≤ p := by
  obtain ⟨X, hx, nx, mx⟩ := choose_end ha
  obtain ⟨Y, hy, ny, my⟩ := choose_end hb
  have ok : Independent endEdge (Sum.elim X Y) :=
    (independent_iff _).mpr ⟨hy, hx, fun _ _ _ _ h => h⟩
  have h := cap_iff.mp A.good.2.2 _ _ ok hi
    (by rintro (x|y); exact mx x; exact my y)
  unfold endEnum at h
  rw [Enumeration.card_sum] at h
  change A.d.card I + (ends.card X + ends.card Y) ≤ p at h
  rwa [nx, ny, ← Nat.add_assoc] at h

/-- After refill, these are the exact exclusions needed on the right. -/
private structure Ready (B : Frame q v) (J : B.V → Prop) (i : Bool) (t : Pick) : Prop where
  l : (t.c || t.e) = true → Apart J (endRow B.z i false)
  d : (t.d || t.f) = true → Apart J (endRow B.z i true)
  r : red t = true → Apart J (fun x => R i (B.z x) = true)
  s : blue t = true → Apart J (fun x => S i (B.z x) = true)

private theorem ordinary {B : Frame q v} {J : B.V → Prop} {i : Bool} {t : Pick}
    (h : Ready B J i t) (e : right t = true) : ∃ b, Apart J (endRow B.z i b) := by
  by_cases c : (t.c || t.e) = true
  · exact ⟨false, h.l c⟩
  · exact ⟨true, h.d (by unfold right at e; grind)⟩

/-- In a triple, insert a special point before making either endpoint return. -/
private theorem special (B : Frame q v) {J : B.V → Prop} (hj : Independent B.K J)
    (x : B.V) (fresh : ¬ J x) (free : ∀ y, J y → ¬ B.K x y)
    (f g : Bool) (xf : ¬ endRow B.z false f x) (xg : ¬ endRow B.z true g x)
    {a b : Bool} (ha : a = true → Apart J (endRow B.z false f))
    (hb : b = true → Apart J (endRow B.z true g)) :
    B.d.card J + 1 + a.toNat + b.toNat ≤ q := by
  have ins := ind_insert B.host.symm x (B.host.irr x) hj free
  rw [← B.d.counts x J fresh]
  refine restore_ends B ins ?_ ?_
  · exact fun h => ⟨f, fun y hy => hy.elim (fun eq => eq.symm ▸ xf) (ha h y)⟩
  · exact fun h => ⟨g, fun y hy => hy.elim (fun eq => eq.symm ▸ xg) (hb h y)⟩

private theorem red_gain {B : Frame q v} {J : B.V → Prop} (hj : Independent B.K J)
    {i : Bool} {t : Pick} (h : Ready B J i t) (ht : red t = true)
    {a b : Bool} (ha : a = true → Apart J (endRow B.z false true))
    (hb : b = true → Apart J (endRow B.z true false)) :
    B.d.card J + 1 + a.toNat + b.toNat ≤ q := by
  have ml := h.l (by unfold red at ht; grind)
  have md := h.d (by unfold red at ht; grind)
  have clear (y) (hy : J y)
      (hit : R false (B.z y) = true ∨ B.z y = .t0 ∨ B.z y = .t1) : False := by
    have g := (restore (B.z y) i).1 (by
      rcases hit with h'|h'|h'
      · simp [h']
      all_goals rw [h']; cases i <;> decide)
    simp only [Bool.or_eq_true] at g
    exact g.elim (fun k => k.elim (h.r ht y hy) (md y hy)) (ml y hy)
  refine special B hj B.r (fun e => clear B.r e (.inr (.inl B.zr))) ?_ true false
    (by unfold endRow; rw [B.zr]; decide) (by unfold endRow; rw [B.zr]; decide) ha hb
  intro y hy edge
  apply clear y hy
  rcases (B.rowR y).mp edge with rfl | hit
  · exact .inr (.inr B.zs)
  · exact .inl hit

private theorem blue_gain {B : Frame q v} {J : B.V → Prop} (hj : Independent B.K J)
    {i : Bool} {t : Pick} (h : Ready B J i t) (ht : blue t = true)
    {a b : Bool} (ha : a = true → Apart J (endRow B.z false false))
    (hb : b = true → Apart J (endRow B.z true true)) :
    B.d.card J + 1 + a.toNat + b.toNat ≤ q := by
  have ml := h.l (by unfold blue at ht; grind)
  have md := h.d (by unfold blue at ht; grind)
  have clear (y) (hy : J y)
      (hit : S false (B.z y) = true ∨ B.z y = .t0 ∨ B.z y = .t1) : False := by
    have g := (restore (B.z y) i).2 (by
      rcases hit with h'|h'|h'
      · simp [h']
      all_goals rw [h']; cases i <;> decide)
    simp only [Bool.or_eq_true] at g
    exact g.elim (fun k => k.elim (h.s ht y hy) (ml y hy)) (md y hy)
  refine special B hj B.s (fun e => clear B.s e (.inr (.inr B.zs))) ?_ false true
    (by unfold endRow; rw [B.zs]; decide) (by unfold endRow; rw [B.zs]; decide) ha hb
  intro y hy edge
  apply clear y hy
  rcases (B.rowS y).mp edge with rfl | hit
  · exact .inr (.inl B.zr)
  · exact .inl hit

/-- The two outer rows have the same anchor traces in both copies. -/
private theorem traces (B : Frame q v) {p : Nat} (le : p ≤ q) (i : Bool) (j : Fin (p-2)) :
    let z := B.z (mate B le j)
    R i z = R true z ∧ S i z = S true z := by
  intro z
  cases i
  · apply (compatibility z false).2.2.2
    have hl : L false z ≠ true := mate_free B le j false false
    have hd : D false z ≠ true := mate_free B le j false true
    have hL : L true z ≠ true := mate_free B le j true false
    have hD : D true z ≠ true := mate_free B le j true true
    simp [hl, hd, hL, hD]
  · exact ⟨rfl, rfl⟩

private theorem exclusions (A : Frame p u) (B : Frame q v) (le : p ≤ q)
    {I : A.V → Prop} {J : B.V → Prop} {U : BaseV A B → Prop}
    (first : ∀ a, I a → U (.inl (.inl a)) ∨ ∃ j, A.x j = a)
    (second : ∀ b, J b → U (.inl (.inr b)) ∨ ∃ j, mate B le j = b ∧ U (.inl (.inl (A.x j))))
    {i : Bool} {T : Port → Prop} (away : ∀ t, T t → Apart U (rowAt A B le i t)) :
    (left (pick T) = true → ∃ b, Apart I (endRow A.z i b)) ∧ Ready B J i (pick T) := by
  have l (t : Port) (b : Bool) (eq : leftAt A B le i t = endRow A.z i b)
      (st : T t) : Apart I (endRow A.z i b) := by
    intro a ia ua
    rcases first a ia with old|⟨j, rfl⟩
    · rw [← eq] at ua
      exact away t st (.inl (.inl a)) old ua
    · exact A.free j i b ua
  have r (t : Port) (b : Bool) (eq : rightAt B i t = endRow B.z i b)
      (st : T t) : Apart J (endRow B.z i b) := by
    intro y jy uy
    rcases second y jy with old|⟨j, rfl, _⟩
    · rw [← eq] at uy
      exact away t st (.inl (.inr y)) old uy
    · exact mate_free B le j i b uy
  constructor
  · simp only [left, pick, Bool.or_eq_true, decide_eq_true_eq]
    rintro (((a|b)|e)|f)
    · exact ⟨false, l .a false rfl a⟩
    · exact ⟨true, l .b true rfl b⟩
    · exact ⟨false, l .e false rfl e⟩
    · exact ⟨true, l .f true rfl f⟩
  constructor
  · simp only [pick, Bool.or_eq_true, decide_eq_true_eq]
    exact fun h => h.elim (r .c false rfl) (r .e false rfl)
  · simp only [pick, Bool.or_eq_true, decide_eq_true_eq]
    exact fun h => h.elim (r .d true rfl) (r .f true rfl)
  · simp only [red, pick, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨a,d⟩,_⟩ y jy hit
    rcases second y jy with old|⟨j, rfl, used⟩
    · exact away .a a (.inl (.inr y)) old hit
    · rw [(traces B le i j).1] at hit
      exact away .d d (.inl (.inl (A.x j))) used ⟨j, rfl, hit⟩
  · simp only [blue, pick, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨b,c⟩,_⟩ y jy hit
    rcases second y jy with old|⟨j, rfl, used⟩
    · exact away .b b (.inl (.inr y)) old hit
    · rw [(traces B le i j).2] at hit
      exact away .c c (.inl (.inl (A.x j))) used ⟨j, rfl, hit⟩

private theorem combine {A : Frame p u} {B : Frame q v}
    {I : A.V → Prop} {J : B.V → Prop} (hi : Independent A.K I) (hj : Independent B.K J)
    {x y : Pick} (ix : internal x = true) (iy : internal y = true)
    (cross : crossing x y = true)
    (lx : left x = true → ∃ t, Apart I (endRow A.z false t))
    (ly : left y = true → ∃ t, Apart I (endRow A.z true t))
    (rx : Ready B J false x) (ry : Ready B J true y) :
    A.d.card I + B.d.card J + (size x + size y) ≤ p+q := by
  refine account ix iy cross (restore_ends A hi lx ly)
    (restore_ends B hj (ordinary rx) (ordinary ry)) ?_ ?_ ?_ ?_
  · intro h
    have hit : (x.d || x.f) = true := by unfold red at h; grind
    have g := red_gain hj rx h rx.d ry.l
    rw [hit] at g
    exact g
  · intro h
    have hit : (x.c || x.e) = true := by unfold blue at h; grind
    have g := blue_gain hj rx h rx.l ry.d
    rw [hit] at g
    exact g
  · intro h
    have hit : (y.c || y.e) = true := by unfold red at h; grind
    have g := red_gain hj ry h rx.d ry.l
    rw [hit, Bool.toNat_true] at g
    omega
  · intro h
    have hit : (y.d || y.f) = true := by unfold blue at h; grind
    have g := blue_gain hj ry h rx.l ry.d
    rw [hit, Bool.toNat_true] at g
    omega

/-- Actual independent selections, counted after simultaneous refill.
    The second right endpoint is conditional on the cross edges. -/
theorem double_bound (A : Frame p u) (B : Frame q v) (le : p ≤ q)
    (T : SiteV → Prop) (U : BaseV A B → Prop) (ht : Independent siteEdge T)
    (hu : Independent (baseEdge A B le) U)
    (away : ∀ i, T i → Apart U (siteRows A B le i)) :
    (baseEnum A B).card U + siteEnum.card T ≤ p+q := by
  obtain ⟨I, J, hi, hj, sz, first, second⟩ := refill A.d B.d (indices (p-2))
    A.host B.host A.inj (mate_inj B le) A.ind (mate_ind B le) hu
  let X := fun i => T (.inl i)
  let Y := fun i => T (.inr i)
  obtain ⟨iy, ix, _⟩ := (independent_iff _).mp ht
  have cross : crossing (pick X) (pick Y) = true := pick_cross
    (fun a d => ht (.inl .a) (.inr .d) a d trivial)
    (fun b c => ht (.inl .b) (.inr .c) b c trivial)
    (fun c a => ht (.inl .c) (.inr .a) c a trivial)
    (fun d b => ht (.inl .d) (.inr .b) d b trivial)
  obtain ⟨lx, rx⟩ := exclusions A B le first second (i := false) (T := X)
    (fun t => away (.inl t))
  obtain ⟨ly, ry⟩ := exclusions A B le first second (i := true) (T := Y)
    (fun t => away (.inr t))
  unfold baseEnum siteEnum
  rw [← sz, Enumeration.card_sum, pick_size, pick_size]
  exact combine hi hj (pick_internal ix) (pick_internal iy) cross lx ly rx ry

/-- The anchors already saturate the cap with any two compatible ends.
Each special vertex must therefore have an anchor neighbour. -/
private theorem special_hit (B : Frame q v) (x : B.V) (f g : Bool)
    (seen : endRow B.z false (!f) x) (xf : ¬ endRow B.z false f x)
    (xg : ¬ endRow B.z true g x) : ∃ j, B.K x (B.x j) := by
  apply Classical.byContradiction
  intro miss
  let J := image B.x allV
  have ind : Independent B.K J := by
    rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact B.ind i j
  have clear (i b : Bool) : Apart J (endRow B.z i b) := by
    rintro _ ⟨j, _, rfl⟩
    exact B.free j i b
  have fresh : ¬ J x := fun h => clear _ _ x h seen
  have safe : ∀ y, J y → ¬ B.K x y := by
    rintro _ ⟨i, _, rfl⟩ h
    exact miss ⟨i, h⟩
  have ub := special B ind x fresh safe f g xf xg (a := true) (b := true)
    (fun _ => clear _ _) (fun _ => clear _ _)
  unfold J at ub
  rw [card_image B.d (indices _) B.inj, card_indices, Bool.toNat_true] at ub
  omega

theorem Frame.anchor_hits (B : Frame q v) :
    ∃ i j, i ≠ j ∧ B.z (B.x i) = .r ∧ B.z (B.x j) = .s := by
  obtain ⟨i, ri⟩ := special_hit B B.r true false
    (by unfold endRow; rw [B.zr]; decide) (by unfold endRow; rw [B.zr]; decide)
    (by unfold endRow; rw [B.zr]; decide)
  obtain ⟨j, sj⟩ := special_hit B B.s false true
    (by unfold endRow; rw [B.zs]; decide) (by unfold endRow; rw [B.zs]; decide)
    (by unfold endRow; rw [B.zs]; decide)
  have hr : R false (B.z (B.x i)) = true := by
    rcases (B.rowR _).mp ri with eq|h
    · exact False.elim (B.free i false true (by rw [eq]; unfold endRow; rw [B.zs]; decide))
    · exact h
  have hs : S false (B.z (B.x j)) = true := by
    rcases (B.rowS _).mp sj with eq|h
    · exact False.elim (B.free j false false (by rw [eq]; unfold endRow; rw [B.zr]; decide))
    · exact h
  have r (z : Zone) : R false z = true → L true z ≠ true → z = .r := by cases z <;> decide
  have s (z : Zone) : S false z = true → D true z ≠ true → z = .s := by cases z <;> decide
  have a := r _ hr (B.free i true false)
  have b := s _ hs (B.free j true true)
  refine ⟨i, j, ?_, a, b⟩
  rintro rfl
  rw [a] at b
  contradiction

theorem prepared_min {n : Nat} (h : Prepared q n) : 4 ≤ q := by
  obtain ⟨B⟩ := h
  obtain ⟨i, j, ne, _⟩ := B.anchor_hits
  have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  omega

end Prepared110
