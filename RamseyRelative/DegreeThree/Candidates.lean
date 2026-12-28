import Std

/-!
Standalone proof draft, separate from the numerical endpoints.
Use a common ambient vertex type. Restrict to a subset by the
hypothesis Inside, so marking remains ambient after restriction.
-/

namespace Erdos151.RamseyRelative.DegreeThree

variable {V : Type}

def Inside (S T : V → Prop) : Prop := ∀ u, S u → T u

def Independent (H : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ u w, S u → S w → ¬ H u w

def TriangleFreeOn (G : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ u w t, S u → S w → S t → G u w → G w t → G t u → False

def Marked (G : V → V → Prop) (u w : V) : Prop :=
  G u w ∧ ∃ t, G u t ∧ G w t

def Safe (G : V → V → Prop) (S : V → Prop) : Prop :=
  (∀ u w, S u → S w → G u w → Marked G u w) ∧ TriangleFreeOn G S

abbrev Insert (x : V) (S : V → Prop) : V → Prop := fun u => u = x ∨ S u

def Counts (m : (V → Prop) → Nat) : Prop :=
  ∀ (x : V) (S : V → Prop), ¬ S x → m (Insert x S) = m S + 1

def Hits (H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (T A : V → Prop) : Prop :=
  ∀ S, Inside S T → Independent H S → m S = b → ∃ u, S u ∧ A u

def Candidate (H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (T A : V → Prop) : Prop :=
  Inside A T ∧ Independent H A ∧ Hits H m b T A

structure Host (G : V → V → Prop) : Prop where
  symm : ∀ u w, G u w → G w u
  irr : ∀ u, ¬ G u u

structure Side (G H : V → V → Prop) (F : V → Prop) : Prop where
  symm : ∀ u w, H u w → H w u
  sub : ∀ u w, F u → F w → H u w → G u w
  bare : ∀ u w, F u → F w → G u w → ¬ Marked G u w → H u w
  tf : TriangleFreeOn H F
  split : ∀ u w t, F u → F w → F t → G u w → G w t → G t u →
    H u w ∨ H w t ∨ H t u

variable {G H : V → V → Prop} {F T S : V → Prop}
  {m : (V → Prop) → Nat} {b : Nat}

theorem side_safe (side : Side G H F) (sub : Inside S F)
    (ind : Independent H S) : Safe G S := by
  constructor
  · intro u w hu hw e
    apply Classical.byContradiction
    intro unmarked
    exact ind u w hu hw (side.bare u w (sub u hu) (sub w hw) e unmarked)
  · intro u w t hu hw ht uw wt tu
    cases side.split u w t (sub u hu) (sub w hw) (sub t ht) uw wt tu with
    | inl e => exact ind u w hu hw e
    | inr rest =>
      cases rest with
      | inl e => exact ind w t hw ht e
      | inr e => exact ind t u ht hu e

theorem safe_insert (g : Host G) (x : V) (safe : Safe G S)
    (bare : ∀ u, S u → G x u → Marked G x u)
    (link : ∀ u w, S u → S w → G x u → G x w → ¬ G u w) :
    Safe G (Insert x S) := by
  constructor
  · intro u w hu hw uw
    cases hu with
    | inl eq =>
      subst u
      cases hw with
      | inl eq =>
        subst w
        exact False.elim (g.irr x uw)
      | inr sw => exact bare w sw uw
    | inr su =>
      cases hw with
      | inl eq =>
        subst w
        obtain ⟨t, xt, ut⟩ := (bare u su (g.symm u x uw)).2
        exact ⟨uw, t, ut, xt⟩
      | inr sw => exact safe.1 u w su sw uw
  · have other (u : V) (hu : Insert x S u) (xu : G x u) : S u := by
      cases hu with
      | inl eq =>
        subst u
        exact False.elim (g.irr x xu)
      | inr su => exact su
    intro u w t hu hw ht uw wt tu
    cases hu with
    | inl eq =>
      subst u
      have xt := g.symm t x tu
      exact link w t (other w hw uw) (other t ht xt) uw xt wt
    | inr su =>
      cases hw with
      | inl eq =>
        subst w
        exact link t u (other t ht wt) su wt (g.symm u x uw) tu
      | inr sw =>
        cases ht with
        | inl eq =>
          subst t
          exact link u w su sw tu (g.symm w x wt) uw
        | inr st => exact safe.2 u w t su sw st uw wt tu

/-- If x,y are compatible with each vertex of S and no remaining triangle
    uses one or both of them, a safe set can be extended by the pair. -/
theorem safe_pair (g : Host G) (x y : V) (safe : Safe G S)
    (xy : G x y → Marked G x y)
    (bx : ∀ u, S u → G x u → Marked G x u)
    (by' : ∀ u, S u → G y u → Marked G y u)
    (lx : ∀ u w, S u → S w → G x u → G x w → ¬ G u w)
    (ly : ∀ u w, S u → S w → G y u → G y w → ¬ G u w)
    (common : ∀ u, S u → G x y → G x u → G y u → False) :
    Safe G (Insert x (Insert y S)) := by
  apply safe_insert g x (safe_insert g y safe by' ly)
  · intro u hu xu
    cases hu with
    | inl e =>
      subst u
      exact xy xu
    | inr su => exact bx u su xu
  · intro u w hu hw xu xw uw
    cases hu with
    | inl e =>
      subst u
      cases hw with
      | inl e =>
        subst w
        exact g.irr y uw
      | inr sw => exact common w sw xu xw uw
    | inr su =>
      cases hw with
      | inl e =>
        subst w
        exact common u su xw xu (g.symm u y uw)
      | inr sw => exact lx u w su sw xu xw uw

theorem pair_impossible (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (x y : V) (ne : x ≠ y) (sx : ¬ S x) (sy : ¬ S y)
    (eq : m S = b) (safe : Safe G (Insert x (Insert y S))) : False := by
  have no : ¬ Insert y S x := fun h => Or.elim h ne sx
  have ub := cap _ safe
  rw [count x _ no, count y _ sy, eq] at ub
  omega

/-- A marked edge of the original host needs no third vertex in F. -/
theorem pair_hits (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (x y : V) (fx : F x) (fy : F y)
    (tx : ¬ T x) (ty : ¬ T y) (ne : x ≠ y)
    (xy : G x y → Marked G x y) (A : V → Prop)
    (left : ∀ u, T u → H x u → A u) (right : ∀ u, T u → H y u → A u)
    (both : ∀ u, T u → G x y → G x u → G y u → A u) :
    Hits H m b T A := by
  intro S st ind eq
  apply Classical.byContradiction
  intro avoid
  have sf : Inside S F := fun u su => sub u (st u su)
  have openAt (z : V) (fz : F z) (part : ∀ u, T u → H z u → A u) :
      Safe G (Insert z S) := by
    apply side_safe side
    · intro u hu
      cases hu with
      | inl e =>
        subst u
        exact fz
      | inr su => exact sf u su
    · intro u w hu hw uw
      cases hu with
      | inl e =>
        subst u
        cases hw with
        | inl e =>
          subst w
          exact g.irr z (side.sub z z fz fz uw)
        | inr sw => exact avoid ⟨w, sw, part w (st w sw) uw⟩
      | inr su =>
        cases hw with
        | inl e =>
          subst w
          exact avoid ⟨u, su, part u (st u su) (side.symm u z uw)⟩
        | inr sw => exact ind u w su sw uw
  have sx := openAt x fx left
  have sy := openAt y fy right
  apply pair_impossible count cap x y ne (fun h => tx (st x h))
    (fun h => ty (st y h)) eq
  refine safe_pair g x y (side_safe side sf ind) xy ?_ ?_ ?_ ?_ ?_
  · exact fun u su => sx.1 x u (Or.inl rfl) (Or.inr su)
  · exact fun u su => sy.1 y u (Or.inl rfl) (Or.inr su)
  · intro u w su sw xu xw uw
    exact sx.2 x u w (Or.inl rfl) (Or.inr su) (Or.inr sw) xu uw (g.symm x w xw)
  · intro u w su sw yu yw uw
    exact sy.2 y u w (Or.inl rfl) (Or.inr su) (Or.inr sw) yu uw (g.symm y w yw)
  · exact fun u su e xu yu => avoid ⟨u, su, both u (st u su) e xu yu⟩

/-- A root v with no red neighbours left in T, and marked spoke vx.
    The second disjunct uses the whole host for the common neighbourhood. -/
def SpokeSet (G H : V → V → Prop) (T : V → Prop) (v x : V) (u : V) : Prop :=
  T u ∧ (H x u ∨ (G v u ∧ G x u))

theorem spoke_hits (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (v x : V) (fv : F v) (fx : F x)
    (tv : ¬ T v) (tx : ¬ T x) (vx : Marked G v x)
    (away : ∀ u, T u → ¬ H v u) :
    Hits H m b T (SpokeSet G H T v x) := by
  have ne : v ≠ x := by
    intro e
    subst x
    exact g.irr v vx.1
  refine pair_hits g side count cap sub v x fv fx tv tx ne (fun _ => vx)
    (SpokeSet G H T v x) ?_ ?_ ?_
  · exact fun u tu vu => False.elim (away u tu vu)
  · exact fun _ tu xu => ⟨tu, Or.inl xu⟩
  · exact fun _ tu _ vu xu => ⟨tu, Or.inr ⟨vu, xu⟩⟩

/-- The union of the two old side neighbourhoods, restricted to T. -/
def PairSet (H : V → V → Prop) (T : V → Prop) (x y : V) (u : V) : Prop :=
  T u ∧ (H x u ∨ H y u)

theorem neighbours_hits (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (v x y : V) (fv : F v) (fx : F x) (fy : F y)
    (tx : ¬ T x) (ty : ¬ T y) (ne : x ≠ y) (vx : H v x) (vy : H v y) :
    Hits H m b T (PairSet H T x y) := by
  have xy : G x y → Marked G x y := fun e =>
    ⟨e, v, g.symm v x (side.sub v x fv fx vx), g.symm v y (side.sub v y fv fy vy)⟩
  refine pair_hits g side count cap sub x y fx fy tx ty ne xy
    (PairSet H T x y) ?_ ?_ ?_
  · exact fun _ tu xu => ⟨tu, Or.inl xu⟩
  · exact fun _ tu yu => ⟨tu, Or.inr yu⟩
  · intro u tu e xu yu
    cases side.split x y u fx fy (sub u tu) e yu (g.symm x u xu) with
    | inl red => exact False.elim (side.tf v x y fv fx fy vx red (side.symm v y vy))
    | inr rest =>
      cases rest with
      | inl red => exact ⟨tu, Or.inr red⟩
      | inr red => exact ⟨tu, Or.inl (side.symm u x red)⟩

def Capped (H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (T : V → Prop) : Prop :=
  ∀ U, Inside U T → Independent H U → m U ≤ b

theorem ind_insert (sym : ∀ x y, H x y → H y x)
    (x : V) (irr : ¬ H x x) (ind : Independent H S)
    (away : ∀ u, S u → ¬ H x u) : Independent H (Insert x S) := by
  intro u w hu hw e
  cases hu with
  | inl eq =>
    subst u
    cases hw with
    | inl eq =>
      subst w
      exact irr e
    | inr sw => exact away w sw e
  | inr su =>
    cases hw with
    | inl eq =>
      subst w
      exact away u su (sym u x e)
    | inr sw => exact ind u w su sw e

theorem residual_cap (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (v : V) (fv : F v) (tv : ¬ T v)
    (away : ∀ u, T u → ¬ H v u) : Capped H m b T := by
  intro S st ind
  have sf : Inside (Insert v S) F := by
    intro u hu
    cases hu with
    | inl e =>
      subst u
      exact fv
    | inr su => exact sub u (st u su)
  have irr : ¬ H v v := fun e => g.irr v (side.sub v v fv fv e)
  have h := ind_insert side.symm v irr ind (fun u su => away u (st u su))
  have ub := cap _ (side_safe side sf h)
  rw [count v S (fun e => tv (st v e))] at ub
  omega


/-!
The following direct five-vertex certificate is the two-completion
repair in coordinates. Add p,q,r,s,z. Their only internal edges are
pr,ps,qr,qs,rz. P,Q,R,D,Z are the corresponding old neighbourhoods.
A mixed triangle is impossible precisely when each neighbourhood is
independent and the neighbourhoods on each new edge are disjoint.
-/

def Apart (A B : V → Prop) : Prop := ∀ u, A u → B u → False

structure Repair (H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (T P Q R D Z : V → Prop) : Prop where
  old : Capped H m b T
  mem : Inside P T ∧ Inside Q T ∧ Inside R T ∧ Inside D T ∧ Inside Z T
  ind : Independent H P ∧ Independent H Q ∧ Independent H R ∧
        Independent H D ∧ Independent H Z
  sep : Apart P R ∧ Apart P D ∧ Apart Q R ∧ Apart Q D ∧ Apart R Z
  hitZ : Hits H m b T Z
  hitPQ : Hits H m b T (fun u => P u ∨ Q u)
  hitRD : Hits H m b T (fun u => R u ∨ D u)
  triple : ∀ S, Inside S T → Independent H S →
    Apart S P → Apart S Q → Apart S Z → m S + 2 ≤ b

variable {P Q R D Z : V → Prop}

theorem hit_loss {A : V → Prop} (cap : Capped H m b T) (hit : Hits H m b T A)
    (st : Inside S T) (ind : Independent H S) (away : Apart S A) : m S + 1 ≤ b := by
  have ub := cap S st ind
  by_cases eq : m S = b
  · obtain ⟨u, su, au⟩ := hit S st ind eq
    exact False.elim (away u su au)
  · omega

/-- With indicators for the five new vertices, the five inequalities
    encode their internal edges. The remaining clauses rule out an
    occupied old neighbour at each occupied new vertex. -/
theorem repair_cap (h : Repair H m b T P Q R D Z)
    (st : Inside S T) (ind : Independent H S) (p q r s z : Nat)
    (pr : p + r ≤ 1) (ps : p + s ≤ 1) (qr : q + r ≤ 1)
    (qs : q + s ≤ 1) (rz : r + z ≤ 1)
    (hp : p = 1 → Apart S P) (hq : q = 1 → Apart S Q)
    (hr : r = 1 → Apart S R) (hs : s = 1 → Apart S D)
    (hz : z = 1 → Apart S Z) :
    m S + p + q + r + s + z ≤ b + 1 := by
  have ub := h.old S st ind
  have pq (ep : p = 1) (eq : q = 1) : m S + 1 ≤ b := by
    apply hit_loss h.old h.hitPQ st ind
    intro u su either
    exact Or.elim either (hp ep u su) (hq eq u su)
  have rd (er : r = 1) (es : s = 1) : m S + 1 ≤ b := by
    apply hit_loss h.old h.hitRD st ind
    intro u su either
    exact Or.elim either (hr er u su) (hs es u su)
  by_cases ez : z = 1
  · have one := hit_loss h.old h.hitZ st ind (hz ez)
    by_cases ep : p = 1
    · by_cases eq : q = 1
      · have two := h.triple S st ind (hp ep) (hq eq) (hz ez)
        omega
      · omega
    · omega
  · by_cases ep : p = 1
    · by_cases eq : q = 1
      · have one := pq ep eq
        omega
      · omega
    · by_cases er : r = 1
      · by_cases es : s = 1
        · have one := rd er es
          omega
        · omega
      · omega

theorem oriented_repair (g : Host G) (side : Side G H F) (sub : Inside T F)
    (count : Counts m) (cap : Capped H m b T) (A B : V → Prop)
    (ca : Candidate H m b T A) (cb : Candidate H m b T B)
    (a : V) (aa : A a) (ba : ¬ B a) :
    ∃ P Q R D Z, Repair H m b T P Q R D Z := by
  classical
  let P : V → Prop := fun u => u = a
  let Q : V → Prop := fun u => T u ∧ H a u
  let R : V → Prop := fun u => A u ∧ u ≠ a ∧ ¬ B u
  let D : V → Prop := fun u => B u ∧ ¬ H a u
  have ta := ca.1 a aa
  have fa := sub a ta
  have irr : ¬ H a a := fun e => g.irr a (side.sub a a fa fa e)
  have ip : Independent H P := by
    intro u w hu hw
    change u = a at hu
    change w = a at hw
    subst u
    subst w
    exact irr
  have iq : Independent H Q := by
    intro u w hu hw uw
    exact side.tf a u w fa (sub u hu.1) (sub w hw.1) hu.2 uw (side.symm a w hw.2)
  have ir : Independent H R := fun u w hu hw => ca.2.1 u w hu.1 hw.1
  have id' : Independent H D := fun u w hu hw => cb.2.1 u w hu.1 hw.1
  have sepPR : Apart P R := fun _ hp hr => hr.2.1 hp
  have sepPD : Apart P D := by
    intro u hp hd
    change u = a at hp
    subst u
    exact ba hd.1
  have sepQR : Apart Q R := fun u hq hr => ca.2.1 a u aa hr.1 hq.2
  have sepQD : Apart Q D := fun _ hq hd => hd.2 hq.2
  have sepRZ : Apart R B := fun _ hr hb => hr.2.2 hb
  have add (I : V → Prop) (inside : Inside I T) (ind : Independent H I)
      (ap : Apart I P) (aq : Apart I Q) :
      Inside (Insert a I) T ∧ Independent H (Insert a I) ∧ m (Insert a I) = m I + 1 := by
    have atI : ¬ I a := fun ia => ap a ia rfl
    have miss : ∀ u, I u → ¬ H a u :=
      fun u iu e => aq u iu ⟨inside u iu, e⟩
    refine ⟨?_, ind_insert side.symm a irr ind miss, count a I atI⟩
    intro u hu
    cases hu with
    | inl e =>
      subst u
      exact ta
    | inr iu => exact inside u iu
  have hitPQ : Hits H m b T (fun u => P u ∨ Q u) := by
    intro I inside ind eq
    apply Classical.byContradiction
    intro no
    have ap : Apart I P := fun u iu pu => no ⟨u, iu, Or.inl pu⟩
    have aq : Apart I Q := fun u iu qu => no ⟨u, iu, Or.inr qu⟩
    obtain ⟨ti, hi, size⟩ := add I inside ind ap aq
    have ub := cap _ ti hi
    omega
  have hitRD : Hits H m b T (fun u => R u ∨ D u) := by
    intro I inside ind eq
    obtain ⟨u, iu, au⟩ := ca.2.2 I inside ind eq
    by_cases same : u = a
    · subst u
      obtain ⟨w, iw, bw⟩ := cb.2.2 I inside ind eq
      exact ⟨w, iw, Or.inr ⟨bw, ind a w iu iw⟩⟩
    · by_cases bu : B u
      · exact ⟨u, iu, Or.inr ⟨bu, ca.2.1 a u aa au⟩⟩
      · exact ⟨u, iu, Or.inl ⟨au, same, bu⟩⟩
  have triple (I : V → Prop) (inside : Inside I T) (ind : Independent H I)
      (ap : Apart I P) (aq : Apart I Q) (az : Apart I B) : m I + 2 ≤ b := by
    obtain ⟨ti, hi, size⟩ := add I inside ind ap aq
    have miss : Apart (Insert a I) B := by
      intro u hu bu
      cases hu with
      | inl eq =>
        subst u
        exact ba bu
      | inr iu => exact az u iu bu
    have loss := hit_loss cap cb.2.2 ti hi miss
    omega
  have pin : Inside P T := by
    intro u pu
    change u = a at pu
    subst u
    exact ta
  refine ⟨P, Q, R, D, B, ⟨cap, ?_, ⟨ip, iq, ir, id', cb.2.1⟩,
    ⟨sepPR, sepPD, sepQR, sepQD, sepRZ⟩, cb.2.2, hitPQ, hitRD, triple⟩⟩
  exact ⟨pin, fun _ h => h.1, fun u h => ca.1 u h.1, fun u h => cb.1 u h.1, cb.1⟩

theorem two_completions (g : Host G) (side : Side G H F) (sub : Inside T F)
    (count : Counts m) (cap : Capped H m b T) (A B : V → Prop)
    (ca : Candidate H m b T A) (cb : Candidate H m b T B) (ne : A ≠ B) :
    ∃ P Q R D Z, Repair H m b T P Q R D Z := by
  classical
  by_cases ab : ∃ a, A a ∧ ¬ B a
  · obtain ⟨a, aa, ba⟩ := ab
    exact oriented_repair g side sub count cap A B ca cb a aa ba
  · by_cases ba : ∃ a, B a ∧ ¬ A a
    · obtain ⟨a, bb, aa⟩ := ba
      exact oriented_repair g side sub count cap B A cb ca a bb aa
    · apply False.elim
      apply ne
      funext u
      apply propext
      constructor
      · intro au
        apply Classical.byContradiction
        exact fun bu => ab ⟨u, au, bu⟩
      · intro bu
        apply Classical.byContradiction
        exact fun au => ba ⟨u, bu, au⟩

/-- The two families tested at the same root of the same signed side. -/
def FromRoot (G H : V → V → Prop) (F T : V → Prop) (v : V) (A : V → Prop) : Prop :=
  (∃ x y, F x ∧ F y ∧ H v x ∧ H v y ∧ x ≠ y ∧ A = PairSet H T x y) ∨
  (∃ x, F x ∧ H v x ∧ Marked G v x ∧ A = SpokeSet G H T v x)

theorem candidate_at (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (v : V) (fv : F v) (tv : ¬ T v)
    (away : ∀ u, T u → ¬ H v u) (A : V → Prop)
    (origin : FromRoot G H F T v A) (ind : Independent H A) :
    Candidate H m b T A := by
  cases origin with
  | inl pair =>
    obtain ⟨x, y, fx, fy, vx, vy, ne, eq⟩ := pair
    subst A
    exact ⟨fun _ h => h.1, ind, neighbours_hits g side count cap sub v x y fv fx fy
      (fun h => away x h vx) (fun h => away y h vy) ne vx vy⟩
  | inr spoke =>
    obtain ⟨x, fx, vx, mark, eq⟩ := spoke
    subst A
    exact ⟨fun _ h => h.1, ind, spoke_hits g side count cap sub v x fv fx tv
      (fun h => away x h vx) mark away⟩

theorem root_repair (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (v : V) (fv : F v) (tv : ¬ T v)
    (away : ∀ u, T u → ¬ H v u) (A B : V → Prop)
    (oa : FromRoot G H F T v A) (ob : FromRoot G H F T v B)
    (ia : Independent H A) (ib : Independent H B) (ne : A ≠ B) :
    ∃ P Q R D Z, Repair H m b T P Q R D Z := by
  exact two_completions g side sub count (residual_cap g side count cap sub v fv tv away)
    A B (candidate_at g side count cap sub v fv tv away A oa ia)
    (candidate_at g side count cap sub v fv tv away B ob ib) ne

#print axioms root_repair
#print axioms residual_cap
#print axioms neighbours_hits
#print axioms spoke_hits
#print axioms two_completions
#print axioms repair_cap

end Erdos151.RamseyRelative.DegreeThree
