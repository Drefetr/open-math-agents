import Std

/-! Simultaneous defect return, and the two-centre order inequality.
Predicates are subsets of the ambient vertex type. The two external inputs
for the order step are stated as hypotheses, including the exact induction
interface for this host. -/
namespace Erdos151.RamseyRelative.Tips79

variable {V : Type} {E : V → V → Prop}
abbrev Domain (V : Type) := V → Prop

def Sub (U R : Domain V) : Prop := ∀ a, U a → R a
def Mark (E : V → V → Prop) (R : Domain V) (a b : V) : Prop :=
  ∃ w, R w ∧ E w a ∧ E w b
def Paid (E : V → V → Prop) (R U : Domain V) : Prop :=
  ∀ a b, U a → U b → E a b → Mark E R a b
def Clear (E : V → V → Prop) (U : Domain V) : Prop :=
  ∀ a b c, U a → U b → U c → E a b → E c a → E c b → False
def Safe (E : V → V → Prop) (R U : Domain V) : Prop :=
  Sub U R ∧ Paid E R U ∧ Clear E U
def allV (_ : V) := True

/-- Every pair in a selected triangle meets S, i.e. two or more centres.
The record can have triangles on several different pairs of centres. -/
def Record (E : V → V → Prop) (S W : Domain V) : Prop :=
  Sub S W ∧ Paid E allV W ∧
    ∀ a b c, W a → W b → W c → E a b → E c a → E c b → S a ∨ S b

def BareAt (E : V → V → Prop) (S : Domain V) (b : V) : Prop :=
  ∃ s, S s ∧ E s b ∧ ¬ Mark E allV s b
def ThickOpp (E : V → V → Prop) (s a b : V) : Prop :=
  E s a ∧ E s b ∧ E a b ∧ ∃ w, w ≠ s ∧ E w a ∧ E w b
def Cover (E : V → V → Prop) (s : V) (P F : Domain V) : Prop :=
  ∀ a b, P a → P b → ThickOpp E s a b → F a ∨ F b

/-- Intrinsic safety on R pays all one-centre triangles. This needs only
the selected vertices to avoid the covers, not the support witnesses. -/
theorem return_record {S P R U : Domain V}
    (sym : ∀ a b, E a b → E b a)
    (roots : Paid E allV S)
    (free : ∀ a, R a → ¬ S a)
    (safe : Safe E R U) (inside : Sub U P)
    (bare : ∀ b, U b → ¬ BareAt E S b)
    (links : ∀ s, S s → ∃ F, Cover E s P F ∧ ∀ a, U a → ¬ F a) :
    Record E S (fun v => S v ∨ U v) := by
  refine ⟨fun _ h => .inl h, ?_, ?_⟩
  · intro a b ha hb e
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact roots a b ha hb e
    · apply Classical.byContradiction
      intro no
      exact bare b hb ⟨a, ha, e, no⟩
    · apply Classical.byContradiction
      intro no
      apply bare a ha
      refine ⟨b, hb, sym _ _ e, ?_⟩
      rintro ⟨w, -, wb, wa⟩
      exact no ⟨w, trivial, wa, wb⟩
    · obtain ⟨w, -, wa, wb⟩ := safe.2.1 _ _ ha hb e
      exact ⟨w, trivial, wa, wb⟩
  · intro a b c ha hb hc ab ca cb
    rcases ha with ha|ha
    · exact .inl ha
    rcases hb with hb|hb
    · exact .inr hb
    exfalso
    rcases hc with hc|hc
    · obtain ⟨w, hw, wa, wb⟩ := safe.2.1 _ _ ha hb ab
      have ne : w ≠ c := by rintro rfl; exact free w hw hc
      obtain ⟨F, cov, avoid⟩ := links c hc
      rcases cov a b (inside a ha) (inside b hb) ⟨ca, cb, ab, w, ne, wa, wb⟩ with f|f
      · exact avoid a ha f
      · exact avoid b hb f
    · exact safe.2.2 a b c ha hb hc ab ca cb

def Ends (x y : V) (a : V) := a = x ∨ a = y
def Erase (E : V → V → Prop) (x y a b : V) :=
  E a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)

/-- Erasure is used to save a cover point on each side. It does not
restrict the records tested by the return. -/
theorem genuine {x y : V} {W : Domain V}
    (marked : Mark E allV x y) (ends : Sub (Ends x y) W) (ed : Safe (Erase E x y) allV W) :
    Record E (Ends x y) W := by
  have keep : ∀ a b, ¬ Ends x y a → E a b → Erase E x y a b :=
    fun _ _ h ab => ⟨ab, fun e => h (.inl e.1), fun e => h (.inr e.1)⟩
  have keep' : ∀ a b, ¬ Ends x y b → E a b → Erase E x y a b :=
    fun _ _ h ab => ⟨ab, fun e => h (.inr e.2), fun e => h (.inl e.2)⟩
  refine ⟨ends, ?_, ?_⟩
  · intro a b ha hb ab
    by_cases e : Erase E x y a b
    · obtain ⟨w, -, wa, wb⟩ := ed.2.1 a b ha hb e
      exact ⟨w, trivial, wa.1, wb.1⟩
    · obtain ⟨w, -, wx, wy⟩ := marked
      by_cases r : a = x ∧ b = y
      · rw [r.1, r.2]; exact ⟨w, trivial, wx, wy⟩
      by_cases t : a = y ∧ b = x
      · rw [t.1, t.2]; exact ⟨w, trivial, wy, wx⟩
      exact False.elim (e ⟨ab, r, t⟩)
  · intro a b c ha hb hc ab ca cb
    by_cases h : Ends x y a
    · exact .inl h
    by_cases i : Ends x y b
    · exact .inr i
    exact False.elim (ed.2.2 a b c ha hb hc (keep a b h ab)
      (keep' c a h ca) (keep' c b i cb))

theorem saved_edges {x y z : V} {W : Domain V}
    (sym : ∀ a b, E a b → E b a) (xy : E x y)
    (ends : Sub (Ends x y) W) (ed : Safe (Erase E x y) allV W)
    (hz : W z) (xz : E x z) (yz : E y z) (zx : z ≠ x) (zy : z ≠ y) :
    ThickOpp E x y z ∧ ThickOpp E y x z := by
  obtain ⟨w, -, wy, wz⟩ := ed.2.1 y z (ends y (.inr rfl)) hz
    ⟨yz, fun e => zy e.2, fun e => zx e.2⟩
  obtain ⟨v, -, vx, vz⟩ := ed.2.1 x z (ends x (.inl rfl)) hz
    ⟨xz, fun e => zy e.2, fun e => zx e.2⟩
  exact ⟨⟨xy, xz, yz, w, fun e => wy.2.1 ⟨e, rfl⟩, wy.1, wz.1⟩,
    ⟨sym x y xy, yz, xz, v, fun e => vx.2.2 ⟨e, rfl⟩, vx.1, vz.1⟩⟩

open Classical in
noncomputable def pop (L : List V) (P : Domain V) : Nat :=
  (L.filter (fun a => decide (P a))).length

private theorem plus (L : List V) (S T : Domain V)
    (dis : ∀ v, T v → ¬ S v) :
    pop L (fun v => S v ∨ T v) = pop L S + pop L T := by
  classical
  induction L with
  | nil => simp [pop]
  | cons v L ih =>
    unfold pop at *
    simp at ih
    by_cases t : T v
    · simp [t, dis v t, ih, Nat.add_assoc]
    by_cases s : S v <;> simp [t, s, ih] <;> omega

private theorem subadd (L : List V) {U S T : Domain V}
    (sub : ∀ a, U a → S a ∨ T a) :
    pop L U ≤ pop L S + pop L T := by
  classical
  induction L with
  | nil => simp [pop]
  | cons v L ih =>
    unfold pop at *
    by_cases u : U v
    · rcases sub v u with s|t
      · by_cases t : T v <;> simp [s, t, u] <;> omega
      · by_cases s : S v <;> simp [s, t, u] <;> omega
    · by_cases s : S v <;> by_cases t : T v <;>
        simp [s, t, u] <;> omega

private theorem positive (L : List V) (P : Domain V) (a : V)
    (mem : a ∈ L) (yes : P a) : 1 ≤ pop L P := by
  classical
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true yes⟩)

/-- A deleted link edge forces a loss in the restriction of any full cover. -/
theorem save (L : List V) (full : ∀ v, v ∈ L) {P A F : Domain V} {s a b : V}
    (whole : Cover E s allV A)
    (best : ∀ X, Cover E s P X → pop L F ≤ pop L X)
    (e : ThickOpp E s a b) (ha : ¬ P a) (hb : ¬ P b) :
    pop L F + 1 ≤ pop L A := by
  let X := fun v => P v ∧ A v
  let Y := fun v => ¬ P v ∧ A v
  have cv : Cover E s P X := by
    intro i j pi pj ij
    rcases whole i j trivial trivial ij with ai|aj
    · exact .inl ⟨pi, ai⟩
    · exact .inr ⟨pj, aj⟩
  have pos : 1 ≤ pop L Y := by
    rcases whole a b trivial trivial e with aa|ab
    · exact positive L Y a (full a) ⟨ha, aa⟩
    · exact positive L Y b (full b) ⟨hb, ab⟩
  have h := plus L X Y (fun _ y x => y.1 x.1)
  have eq : (fun v => X v ∨ Y v) = A := by
    funext v
    by_cases p : P v <;> simp [X,Y,p]
  rw [eq] at h
  have := best X cv
  omega

def Rem (E : V → V → Prop) (S H : Domain V) (v : V) :=
  ¬ S v ∧ ¬ BareAt E S v ∧ ¬ H v

/-- M is an order function, and p+2 is the cap. The comparison input
uses only induced domains at p. The size and hit hypotheses concern
the original graph, except for the one genuine erasure witness. -/
theorem pair_bound (L : List V) (full : ∀ v, v ∈ L) (M : Nat → Nat) (p : Nat)
    (order : pop L allV = M (p+2) + 1)
    (smaller : ∀ R, M p < pop L R → ∃ U, Safe E R U ∧ pop L U = p+1)
    (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (x y : V) (xy : E x y) (marked : Mark E allV x y)
    (two : pop L (Ends x y) = 2)
    (W : Domain V) (ends : Sub (Ends x y) W) (wsize : pop L W = p+3)
    (ed : Safe (Erase E x y) allV W)
    (H : Domain V) (tips : ∀ z, H z → E x z ∧ E y z)
    (hit : ∀ T, Record E (Ends x y) T → pop L T = p+3 → ∃ z, T z ∧ H z)
    (A B F J : Domain V)
    (ax : Cover E x allV A) (by' : Cover E y allV B)
    (fx : Cover E x (Rem E (Ends x y) H) F) (jy : Cover E y (Rem E (Ends x y) H) J)
    (bestx : ∀ X, Cover E x (Rem E (Ends x y) H) X → pop L F ≤ pop L X)
    (besty : ∀ X, Cover E y (Rem E (Ends x y) H) X → pop L J ≤ pop L X) :
    M (p+2) + 1 ≤ M p + pop L (BareAt E (Ends x y)) + pop L A + pop L B + pop L H := by
  let S := Ends x y
  let P := Rem E S H
  let R := fun v => P v ∧ ¬ F v ∧ ¬ J v
  obtain ⟨z, wz, hz⟩ := hit W (genuine marked ends ed) wsize
  obtain ⟨xz, yz⟩ := tips z hz
  obtain ⟨ex, ey⟩ := saved_edges sym xy ends ed wz xz yz
    (fun a => irr x (a ▸ xz)) (fun a => irr y (a ▸ yz))
  have zOut : ¬ P z := fun h => h.2.2 hz
  have dx := save L full ax bestx ex (fun h => h.1 (.inr rfl)) zOut
  have dy := save L full by' besty ey (fun h => h.1 (.inl rfl)) zOut
  have paid : Paid E allV S := by
    intro a b ha hb e
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (irr _ e)
    · exact marked
    · obtain ⟨w, -, wx, wy⟩ := marked
      exact ⟨w, trivial, wy, wx⟩
    · exact False.elim (irr _ e)
  have bound : pop L R ≤ M p := by
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨U, safe, size⟩ := smaller R gt
    have pu : Sub U P := fun a u => (safe.1 a u).1
    have recd := return_record (P := P) sym paid (fun _ r => r.1.1) safe pu
      (fun a u => (pu a u).2.1) (by
        intro s hs
        rcases hs with h|h
        · subst s; exact ⟨F, fx, fun a u => (safe.1 a u).2.1⟩
        · subst s; exact ⟨J, jy, fun a u => (safe.1 a u).2.2⟩)
    have total := plus L S U (fun a u => (pu a u).1)
    rw [show pop L S = 2 from two, size] at total
    obtain ⟨i, hi, ih⟩ := hit _ recd (total.trans (by omega))
    obtain ⟨xi, yi⟩ := tips i ih
    rcases hi with (rfl|rfl)|ui
    · exact irr _ xi
    · exact irr _ yi
    · exact (pu i ui).2.2 ih
  have split1 : pop L allV ≤ pop L S + pop L (fun v => BareAt E S v ∨ (H v ∨ P v)) := by
    apply subadd
    intro v _
    by_cases s : S v
    · exact .inl s
    by_cases b : BareAt E S v
    · exact .inr (.inl b)
    by_cases h : H v
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr ⟨s,b,h⟩))
  have split2 : pop L (fun v => BareAt E S v ∨ (H v ∨ P v)) ≤
      pop L (BareAt E S) + pop L (fun v => H v ∨ P v) := subadd L (fun _ a => a)
  have split3 : pop L (fun v => H v ∨ P v) ≤ pop L H + pop L P := subadd L (fun _ a => a)
  have split4 : pop L P ≤ pop L F + pop L (fun v => J v ∨ R v) := by
    apply subadd
    intro v pv
    by_cases f : F v
    · exact .inl f
    by_cases j : J v
    · exact .inr (.inl j)
    exact .inr (.inr ⟨pv,f,j⟩)
  have split5 : pop L (fun v => J v ∨ R v) ≤ pop L J + pop L R := subadd L (fun _ a => a)
  change M (p+2) + 1 ≤ M p + pop L (BareAt E S) + pop L A + pop L B + pop L H
  change pop L S = 2 at two
  omega

#check return_record
#print axioms return_record
#check saved_edges
#print axioms saved_edges
#check save
#print axioms save
#check pair_bound
#print axioms pair_bound
end Erdos151.RamseyRelative.Tips79
