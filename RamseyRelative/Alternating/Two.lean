import Candidates

/-!
Exact two-vertex extension at a prescribed positive cap b+1.
Both new neighbourhoods are chosen in the same old vertex set T.
The proposition e says the two new vertices are adjacent.
-/

namespace Erdos151.RamseyRelative.Alternating
open Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {H G : V → V → Prop}
  {T A B P L R S : V → Prop} {m : (V → Prop) → Nat} {b : Nat} {e : Prop}

abbrev Merge (A B : V → Prop) (u : V) : Prop := A u ∨ B u

inductive Added (V : Type) where
  | old (u : V)
  | l
  | r

def ground (T : V → Prop) : Added V → Prop
  | .old u => T u
  | .l => True
  | .r => True

def extend (H : V → V → Prop) (A B : V → Prop) (e : Prop) : Added V → Added V → Prop
  | .old u, .old v => H u v
  | .old u, .l => A u
  | .l, .old u => A u
  | .old u, .r => B u
  | .r, .old u => B u
  | .l, .r => e
  | .r, .l => e
  | .l, .l => False
  | .r, .r => False

theorem extend_symm (sym : ∀ u v, H u v → H v u)
    (x y : Added V) : extend H A B e x y → extend H A B e y x := by
  cases x <;> cases y <;> first | exact (fun h => h) | exact sym _ _

theorem extend_irr (irr : ∀ u, ¬ H u u) (x : Added V) : ¬ extend H A B e x x := by
  cases x <;> first | exact (fun h => h) | exact irr _

noncomputable def indicator (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

noncomputable def weight (m : (V → Prop) → Nat) (U : Added V → Prop) : Nat :=
  m (fun u => U (.old u)) + indicator (U .l) + indicator (U .r)

def FitsTwo (H : V → V → Prop) (m : (V → Prop) → Nat) (C : Nat)
    (T A B : V → Prop) (e : Prop) : Prop :=
  TriangleFreeOn (extend H A B e) (ground T) ∧
  Capped (extend H A B e) (weight m) C (ground T)

theorem triangles_iff (at' : Inside A T) (bt : Inside B T) :
    TriangleFreeOn (extend H A B e) (ground T) ↔
    TriangleFreeOn H T ∧ Independent H A ∧ Independent H B ∧ (e → Apart A B) := by
  constructor
  · intro tf
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun u v w => tf (.old u) (.old v) (.old w)
    · intro u v au av uv
      exact tf .l (.old u) (.old v) trivial (at' u au) (at' v av) au uv av
    · intro u v bu bv uv
      exact tf .r (.old u) (.old v) trivial (bt u bu) (bt v bv) bu uv bv
    · intro edge u au bu
      exact tf .l .r (.old u) trivial trivial (at' u au) edge bu au
  · intro h x y z hx hy hz xy yz zx
    obtain ⟨tf, ia, ib, dis⟩ := h
    cases x with
    | old u =>
      cases y with
      | old v =>
        cases z with
        | old w => exact tf u v w hx hy hz xy yz zx
        | l => exact ia u v zx yz xy
        | r => exact ib u v zx yz xy
      | l =>
        cases z with
        | old w => exact ia w u yz xy zx
        | l => exact yz
        | r => exact dis yz u xy zx
      | r =>
        cases z with
        | old w => exact ib w u yz xy zx
        | l => exact dis yz u zx xy
        | r => exact yz
    | l =>
      cases y with
      | old v =>
        cases z with
        | old w => exact ia v w xy zx yz
        | l => exact zx
        | r => exact dis zx v xy yz
      | l => exact xy
      | r =>
        cases z with
        | old w => exact dis xy w zx yz
        | l => exact zx
        | r => exact yz
    | r =>
      cases y with
      | old v =>
        cases z with
        | old w => exact ib v w xy zx yz
        | l => exact dis zx v yz xy
        | r => exact zx
      | l =>
        cases z with
        | old w => exact dis xy w yz zx
        | l => exact yz
        | r => exact zx
      | r => exact xy

def embedSelection (S : V → Prop) (p q : Prop) : Added V → Prop
  | .old u => S u
  | .l => p
  | .r => q

theorem select_cap {C : Nat}
    (cap : Capped (extend H A B e) (weight m) C (ground T))
    (st : Inside S T) (ind : Independent H S) (p q : Prop)
    (ha : p → Apart S A) (hb : q → Apart S B) (ok : p → q → ¬ e) :
    m S + indicator p + indicator q ≤ C := by
  have sub : Inside (embedSelection S p q) (ground T) := by
    intro x hx
    cases x with
    | old u => exact st u hx
    | l => exact trivial
    | r => exact trivial
  have free : Independent (extend H A B e) (embedSelection S p q) := by
    intro x y hx hy edge
    cases x with
    | old u =>
      cases y with
      | old v => exact ind u v hx hy edge
      | l => exact ha hy u hx edge
      | r => exact hb hy u hx edge
    | l =>
      cases y with
      | old u => exact ha hx u hy edge
      | l => exact edge
      | r => exact ok hx hy edge
    | r =>
      cases y with
      | old u => exact hb hx u hy edge
      | l => exact ok hy hx edge
      | r => exact edge
  exact cap _ sub free

theorem traces_iff :
    Capped (extend H A B e) (weight m) (b + 1) (ground T) ↔
    Capped H m (b + 1) T ∧ Hits H m (b + 1) T A ∧ Hits H m (b + 1) T B ∧
    (¬ e → Hits H m b T (Merge A B)) := by
  classical
  constructor
  · intro cap
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro U st ind
      have ub := select_cap cap st ind False False
        (fun h => False.elim h) (fun h => False.elim h) (fun h => False.elim h)
      simpa [indicator] using ub
    · intro U st ind eq
      apply Classical.byContradiction
      intro avoid
      have miss : Apart U A := fun u hu au => avoid ⟨u, hu, au⟩
      have ub := select_cap cap st ind True False (fun _ => miss)
        (fun h => False.elim h) (fun _ h => False.elim h)
      simp [indicator] at ub <;> omega
    · intro U st ind eq
      apply Classical.byContradiction
      intro avoid
      have miss : Apart U B := fun u hu bu => avoid ⟨u, hu, bu⟩
      have ub := select_cap cap st ind False True (fun h => False.elim h)
        (fun _ => miss) (fun h => False.elim h)
      simp [indicator] at ub <;> omega
    · intro ne U st ind eq
      apply Classical.byContradiction
      intro avoid
      have ma : Apart U A := fun u hu au => avoid ⟨u, hu, Or.inl au⟩
      have mb : Apart U B := fun u hu bu => avoid ⟨u, hu, Or.inr bu⟩
      have ub := select_cap cap st ind True True (fun _ => ma)
        (fun _ => mb) (fun _ _ => ne)
      simp [indicator] at ub <;> omega
  · intro h U sub free
    obtain ⟨old, ha, hb, both⟩ := h
    let I : V → Prop := fun u => U (.old u)
    have st : Inside I T := fun u hu => sub (.old u) hu
    have ind : Independent H I := fun u v hu hv => free (.old u) (.old v) hu hv
    have ma (l : U .l) : Apart I A := fun u hu => free (.old u) .l hu l
    have mb (r : U .r) : Apart I B := fun u hu => free (.old u) .r hu r
    change m I + indicator (U .l) + indicator (U .r) ≤ b + 1
    by_cases l : U .l
    · have loss := hit_loss old ha st ind (ma l)
      by_cases r : U .r
      · have near := both (free .l .r l r)
        have lt : m I < b := by
          by_cases eq : m I = b
          · obtain ⟨u, hu, ab⟩ := near I st ind eq
            exact False.elim (Or.elim ab (ma l u hu) (mb r u hu))
          · omega
        simp [indicator, l, r] <;> omega
      · simp [indicator, l, r] <;> omega
    · by_cases r : U .r
      · have loss := hit_loss old hb st ind (mb r)
        simp [indicator, l, r] <;> omega
      · have ub := old I st ind
        simp [indicator, l, r] <;> omega

theorem two_iff (at' : Inside A T) (bt : Inside B T) :
    FitsTwo H m (b + 1) T A B e ↔
    TriangleFreeOn H T ∧ Capped H m (b + 1) T ∧
    Candidate H m (b + 1) T A ∧ Candidate H m (b + 1) T B ∧
    (e → Apart A B) ∧ (¬ e → Hits H m b T (Merge A B)) := by
  unfold FitsTwo
  rw [triangles_iff at' bt, traces_iff]
  constructor
  · intro h
    obtain ⟨⟨tf, ia, ib, dis⟩, old, ha, hb, near⟩ := h
    exact ⟨tf, old, ⟨at', ia, ha⟩, ⟨bt, ib, hb⟩, dis, near⟩
  · intro h
    obtain ⟨tf, old, ca, cb, dis, near⟩ := h
    exact ⟨⟨tf, ca.2.1, cb.2.1, dis⟩, old, ca.2.2, cb.2.2, near⟩

theorem nonadjacent_iff (at' : Inside A T) (bt : Inside B T)
    (tf : TriangleFreeOn H T) (old : Capped H m (b + 1) T) :
    FitsTwo H m (b + 1) T A B False ↔
    Candidate H m (b + 1) T A ∧ Candidate H m (b + 1) T B ∧
    Hits H m b T (Merge A B) := by
  rw [two_iff at' bt]
  constructor
  · intro h
    obtain ⟨_, _, ca, cb, _, near⟩ := h
    exact ⟨ca, cb, near (fun h => h)⟩
  · intro h
    exact ⟨tf, old, h.1, h.2.1, fun f => False.elim f, fun _ => h.2.2⟩

theorem adjacent_iff (at' : Inside A T) (bt : Inside B T)
    (tf : TriangleFreeOn H T) (old : Capped H m (b + 1) T) :
    FitsTwo H m (b + 1) T A B True ↔
    Candidate H m (b + 1) T A ∧ Candidate H m (b + 1) T B ∧ Apart A B := by
  rw [two_iff at' bt]
  constructor
  · intro h
    obtain ⟨_, _, ca, cb, dis, _⟩ := h
    exact ⟨ca, cb, dis trivial⟩
  · intro h
    exact ⟨tf, old, h.1, h.2.1, fun _ => h.2.2, fun f => False.elim (f trivial)⟩

/- The boundary D and exterior P are shared between signs. The trace U
   lies in D, and only exterior sets I avoiding all H-neighbours of U
   are eligible. Keep the same U and I for the size and hitting tests. -/

structure Split (T D P : V → Prop) : Prop where
  left : Inside D T
  right : Inside P T
  cover : Inside T (Merge D P)
  disjoint : Apart D P

def NoEdges (H : V → V → Prop) (A B : V → Prop) : Prop :=
  ∀ u v, A u → B v → ¬ H u v

def TraceHits (H : V → V → Prop) (m : (V → Prop) → Nat)
    (c : Nat) (D P A : V → Prop) : Prop :=
  ∀ U, Inside U D → Independent H U → Apart U A →
    ∀ I, Inside I P → Independent H I → NoEdges H U I →
      m (Merge U I) = c → ∃ u, I u ∧ A u

variable {D : V → Prop}

theorem hits_split_iff (sym : ∀ u v, H u v → H v u) (part : Split T D P) :
    Hits H m b T A ↔ TraceHits H m b D P A := by
  constructor
  · intro hit U ud iu miss I ip ii cross eq
    have ts : Inside (Merge U I) T := by
      intro x hx
      exact Or.elim hx (fun ux => part.left x (ud x ux)) (fun ix => part.right x (ip x ix))
    have ind : Independent H (Merge U I) := by
      intro x y hx hy edge
      cases hx with
      | inl ux =>
        cases hy with
        | inl uy => exact iu x y ux uy edge
        | inr iy => exact cross x y ux iy edge
      | inr ix =>
        cases hy with
        | inl uy => exact cross y x uy ix (sym x y edge)
        | inr iy => exact ii x y ix iy edge
    obtain ⟨x, hx, ax⟩ := hit _ ts ind eq
    cases hx with
    | inl ux => exact False.elim (miss x ux ax)
    | inr ix => exact ⟨x, ix, ax⟩
  · intro hit S st ind eq
    apply Classical.byContradiction
    intro none
    let U : V → Prop := fun x => S x ∧ D x
    let I : V → Prop := fun x => S x ∧ P x
    have allOld : Merge U I = S := by
      funext x
      apply propext
      constructor
      · intro hx
        exact Or.elim hx (fun ux => ux.1) (fun ix => ix.1)
      · intro sx
        cases part.cover x (st x sx) with
        | inl dx => exact Or.inl ⟨sx, dx⟩
        | inr px => exact Or.inr ⟨sx, px⟩
    have du : Inside U D := fun _ hx => hx.2
    have pi : Inside I P := fun _ hx => hx.2
    have iu : Independent H U := fun x y hx hy => ind x y hx.1 hy.1
    have ii : Independent H I := fun x y hx hy => ind x y hx.1 hy.1
    have miss : Apart U A := fun x hx ax => none ⟨x, hx.1, ax⟩
    have cross : NoEdges H U I := fun x y hx hy => ind x y hx.1 hy.1
    have size : m (Merge U I) = b := by rw [allOld, eq]
    obtain ⟨x, ix, ax⟩ := hit U du iu miss I pi ii cross size
    exact none ⟨x, ix.1, ax⟩

/-- For adjacent new points only the two size-(b+1) tests are needed.
    For nonadjacent points a third test at size b uses the union. -/
theorem split_two_iff (sym : ∀ u v, H u v → H v u) (part : Split T D P)
    (at' : Inside A T) (bt : Inside B T) (ia : Independent H A) (ib : Independent H B)
    (tf : TriangleFreeOn H T) (old : Capped H m (b + 1) T) :
    FitsTwo H m (b + 1) T A B e ↔
      TraceHits H m (b + 1) D P A ∧ TraceHits H m (b + 1) D P B ∧
      (e → Apart A B) ∧ (¬ e → TraceHits H m b D P (Merge A B)) := by
  rw [two_iff at' bt]
  constructor
  · intro h
    obtain ⟨_, _, ca, cb, dis, near⟩ := h
    exact ⟨(hits_split_iff sym part).mp ca.2.2, (hits_split_iff sym part).mp cb.2.2,
      dis, fun ne => (hits_split_iff sym part).mp (near ne)⟩
  · intro h
    obtain ⟨ha, hb, dis, near⟩ := h
    exact ⟨tf, old, ⟨at', ia, (hits_split_iff sym part).mpr ha⟩,
      ⟨bt, ib, (hits_split_iff sym part).mpr hb⟩, dis,
      fun ne => (hits_split_iff sym part).mpr (near ne)⟩

/- Reduction on the common exterior for the one-bare construction.
   Here A and B are the two old shores with p included in each.
   L and R are the optional additional neighbourhoods in P. -/

theorem exterior_iff (part : Split T (Merge A B) P)
    (tf : TriangleFreeOn H T) (old : Capped H m (b + 1) T)
    (ha : Hits H m (b + 1) T A) (hb : Hits H m (b + 1) T B)
    (lp : Inside L P) (rp : Inside R P)
    (ia : Independent H (Merge A L)) (ib : Independent H (Merge B R)) :
    FitsTwo H m (b + 1) T (Merge A L) (Merge B R) False ↔
      Hits H m b P (Merge L R) := by
  have at' : Inside (Merge A L) T := by
    intro x hx
    exact Or.elim hx (fun ax => part.left x (Or.inl ax)) (fun lx => part.right x (lp x lx))
  have bt : Inside (Merge B R) T := by
    intro x hx
    exact Or.elim hx (fun bx => part.left x (Or.inr bx)) (fun rx => part.right x (rp x rx))
  rw [nonadjacent_iff at' bt tf old]
  constructor
  · intro h S sp ind eq
    have st : Inside S T := fun x sx => part.right x (sp x sx)
    obtain ⟨x, sx, hx⟩ := h.2.2 S st ind eq
    have outside : ¬ Merge A B x := fun d => part.disjoint x d (sp x sx)
    cases hx with
    | inl al =>
      cases al with
      | inl ax => exact False.elim (outside (Or.inl ax))
      | inr lx => exact ⟨x, sx, Or.inl lx⟩
    | inr br =>
      cases br with
      | inl bx => exact False.elim (outside (Or.inr bx))
      | inr rx => exact ⟨x, sx, Or.inr rx⟩
  · intro hit
    refine ⟨⟨at', ia, ?_⟩, ⟨bt, ib, ?_⟩, ?_⟩
    · intro S st ind eq
      obtain ⟨x, sx, ax⟩ := ha S st ind eq
      exact ⟨x, sx, Or.inl ax⟩
    · intro S st ind eq
      obtain ⟨x, sx, bx⟩ := hb S st ind eq
      exact ⟨x, sx, Or.inl bx⟩
    · intro S st ind eq
      apply Classical.byContradiction
      intro miss
      have sp : Inside S P := by
        intro x sx
        cases part.cover x (st x sx) with
        | inl d =>
          cases d with
          | inl ax => exact False.elim (miss ⟨x, sx, Or.inl (Or.inl ax)⟩)
          | inr bx => exact False.elim (miss ⟨x, sx, Or.inr (Or.inl bx)⟩)
        | inr px => exact px
      obtain ⟨x, sx, hx⟩ := hit S sp ind eq
      cases hx with
      | inl lx => exact miss ⟨x, sx, Or.inl (Or.inr lx)⟩
      | inr rx => exact miss ⟨x, sx, Or.inr (Or.inr rx)⟩

variable {F : V → Prop} {v p w : V}

/-- Avoiding one shore forces all occupied host neighbours of v into
    the other shore. Adding v is then safe at the old cap. -/
theorem shore_hits (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (tf : Inside T F) (tv : ¬ T v) (ib : Independent G B)
    (other : ∀ u, T u → G v u → ¬ A u → Marked G v u ∧ B u) :
    Hits H m (b + 1) T A := by
  intro S st ind eq
  apply Classical.byContradiction
  intro miss
  have sf : Inside S F := fun u su => tf u (st u su)
  have opposite (u : V) (su : S u) (vu : G v u) : Marked G v u ∧ B u :=
    other u (st u su) vu (fun au => miss ⟨u, su, au⟩)
  have safe : Safe G (Insert v S) := by
    apply safe_insert g v (side_safe side sf ind)
    · exact fun u su vu => (opposite u su vu).1
    · exact fun u t su st' vu vt => ib u t (opposite u su vu).2 (opposite t st' vt).2
  have bound := cap _ safe
  rw [count v S (fun sv => tv (st v sv)), eq] at bound
  omega

/-- In the alternating case T is F minus v, and P is the exterior of
    v, p, and both two-element shores. No alternation is needed for
    these implications, only independence of the shores in the host. -/
theorem one_bare_iff (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (tf : Inside T F) (tv : ¬ T v) (part : Split T (Merge A B) P)
    (pa : A p) (pb : B p) (ia : Independent G A) (ib : Independent G B)
    (marked : ∀ u, T u → G v u → u ≠ p → Marked G v u)
    (cover : ∀ u, T u → G v u → A u ∨ B u)
    (lp : Inside L P) (rp : Inside R P)
    (al : Independent H (Merge A L)) (br : Independent H (Merge B R)) :
    FitsTwo H m (b + 1) T (Merge A L) (Merge B R) False ↔
      Hits H m b P (Merge L R) := by
  have old : Capped H m (b + 1) T := by
    intro S st ind
    have sf : Inside S F := fun u su => tf u (st u su)
    exact cap S (side_safe side sf ind)
  have tri : TriangleFreeOn H T :=
    fun x y z hx hy hz => side.tf x y z (tf x hx) (tf y hy) (tf z hz)
  have ha : Hits H m (b + 1) T A := by
    refine shore_hits (v := v) g side count cap tf tv ib ?_
    intro u tu vu na
    have ne : u ≠ p := by
      intro eq
      subst u
      exact na pa
    exact ⟨marked u tu vu ne, Or.elim (cover u tu vu) (fun h => False.elim (na h)) id⟩
  have hb : Hits H m (b + 1) T B := by
    refine shore_hits (v := v) g side count cap tf tv ia ?_
    intro u tu vu nb
    have ne : u ≠ p := by
      intro eq
      subst u
      exact nb pb
    exact ⟨marked u tu vu ne, Or.elim (cover u tu vu) id (fun h => False.elim (nb h))⟩
  exact exterior_iff part tri old ha hb lp rp al br

/-- The side-neighbourhood of any marked spoke endpoint in the
    exterior meets all independent b-sets there. -/
theorem exterior_row (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (pf : Inside P F) (fv : F v) (fw : F w) (pv : ¬ P v)
    (vw : Marked G v w) (away : ∀ u, P u → ¬ G v u) :
    Candidate H m b P (fun u => P u ∧ H w u) := by
  have pw : ¬ P w := fun h => away w h vw.1
  have ne : v ≠ w := by
    intro eq
    subst w
    exact g.irr v vw.1
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro u t hu ht ut
    exact side.tf w u t fw (pf u hu.1) (pf t ht.1) hu.2 ut (side.symm w t ht.2)
  · refine pair_hits g side count cap pf v w fv fw pv pw ne (fun _ => vw)
      (fun u => P u ∧ H w u) ?_ ?_ ?_
    · exact fun u pu vu => False.elim (away u pu (side.sub v u fv (pf u pu) vu))
    · exact fun _ pu wu => ⟨pu, wu⟩
    · exact fun u pu _ vu _ => False.elim (away u pu vu)

/-- On either sign, even if neither spoke has that sign, the two rows
    of a host-independent shore jointly hit the near-maximum trace of P.
    Write the loss without truncated subtraction. -/
theorem same_shore_loss {z : V} (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (pf : Inside P F) (fw : F w) (fz : F z) (pv : ¬ P v)
    (vw : Marked G v w) (vz : Marked G v z) (away : ∀ u, P u → ¬ G v u)
    (ne : w ≠ z) (apart : ¬ G w z)
    (sp : Inside S P) (ind : Independent H S)
    (miss : ∀ u, S u → ¬ H w u ∧ ¬ H z u) : m S + 2 ≤ b := by
  have noW : ¬ S w := fun h => away w (sp w h) vw.1
  have noZ : ¬ S z := fun h => away z (sp z h) vz.1
  have noBoth : ¬ Insert z S w := fun h => Or.elim h ne noW
  have iz : Independent H (Insert z S) :=
    ind_insert side.symm z (fun h => g.irr z (side.sub z z fz fz h)) ind
      (fun u su => (miss u su).2)
  have iw : Independent H (Insert w (Insert z S)) := by
    apply ind_insert side.symm w (fun h => g.irr w (side.sub w w fw fw h)) iz
    intro u hu
    cases hu with
    | inl eq =>
      subst u
      exact fun h => apart (side.sub w z fw fz h)
    | inr su => exact (miss u su).1
  have sf : Inside (Insert w (Insert z S)) F := by
    intro u hu
    rcases hu with e | e | su
    · subst u
      exact fw
    · subst u
      exact fz
    · exact pf u (sp u su)
  have link (u : V) (hu : Insert w (Insert z S) u) (vu : G v u) : u = w ∨ u = z := by
    rcases hu with e | e | su
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (away u (sp u su) vu)
  have safe : Safe G (Insert v (Insert w (Insert z S))) := by
    apply safe_insert g v (side_safe side sf iw)
    · intro u hu vu
      rcases link u hu vu with e | e
      · subst u
        exact vw
      · subst u
        exact vz
    · intro u t hu ht vu vt ut
      rcases link u hu vu with eu | eu <;> rcases link t ht vt with et | et <;>
        subst u <;> subst t
      · exact g.irr w ut
      · exact apart ut
      · exact apart (g.symm z w ut)
      · exact g.irr z ut
  have noV : ¬ Insert w (Insert z S) v := by
    intro h
    rcases h with e | e | sv
    · subst w
      exact g.irr v vw.1
    · subst z
      exact g.irr v vz.1
    · exact pv (sp v sv)
  have bound := cap _ safe
  rw [count v _ noV, count w _ noBoth, count z _ noZ] at bound
  omega

#print axioms same_shore_loss
#print axioms two_iff
#print axioms nonadjacent_iff
#print axioms adjacent_iff
#print axioms split_two_iff
#print axioms exterior_iff
#print axioms one_bare_iff
#print axioms exterior_row

end Erdos151.RamseyRelative.Alternating
