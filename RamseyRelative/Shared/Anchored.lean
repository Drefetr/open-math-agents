import Split

/-!
Research draft, isolated from the endpoint. The new core consists of P
and two nonadjacent sites. H is the original exterior relation.
-/

namespace Erdos151.RamseyRelative.Alternating
open Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {G H : V → V → Prop} {m : (V → Prop) → Nat}
  {F P A B L R : V → Prop} {b : Nat} {v w z : V}

def Outside (H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (P A B L : V → Prop) : Prop :=
  Candidate H m b P L ∧ Apart L A ∧ Apart L B

theorem outside_candidate (h : Outside H m b P A B L) :
    Candidate (extend H A B False) (weight m) b (ground P)
      (embedSelection L True True) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | old u => exact h.1.1 u hx
    | l => exact trivial
    | r => exact trivial
  · intro x y hx hy e
    cases x with
    | old u =>
      cases y with
      | old t => exact h.1.2.1 u t hx hy e
      | l => exact h.2.1 u hx e
      | r => exact h.2.2 u hx e
    | l =>
      cases y with
      | old t => exact h.2.1 t hy e
      | l => exact e
      | r => exact e
    | r =>
      cases y with
      | old t => exact h.2.2 t hy e
      | l => exact e
      | r => exact e
  · intro U sub free eq
    by_cases l : U .l
    · exact ⟨.l, l, trivial⟩
    by_cases r : U .r
    · exact ⟨.r, r, trivial⟩
    let I : V → Prop := fun u => U (.old u)
    have ip : Inside I P := fun u hu => sub (.old u) hu
    have ind : Independent H I := fun u t hu ht => free (.old u) (.old t) hu ht
    have card : m I = b := by simpa [I, weight, indicator, l, r] using eq
    obtain ⟨u, hu, lu⟩ := h.1.2.2 I ip ind card
    exact ⟨.old u, hu, lu⟩

theorem outside_pair_repair (sym : ∀ u t, H u t → H t u) (irr : ∀ u, ¬ H u u)
    (tf : TriangleFreeOn H P) (count : Counts m) (cap : Capped H m (b + 1) P)
    (ca : Candidate H m (b + 1) P A) (cb : Candidate H m (b + 1) P B)
    (near : Hits H m b P (Merge A B))
    (hl : Outside H m (b + 1) P A B L) (hr : Outside H m (b + 1) P A B R)
    (ne : L ≠ R) :
    FitsTwo H m (b + 1) P A B False ∧
      ∃ U V' W D E, Repair (extend H A B False) (weight m) (b + 1)
        (ground P) U V' W D E := by
  have core := (nonadjacent_iff ca.1 cb.1 tf cap).mpr ⟨ca, cb, near⟩
  refine ⟨core, ?_⟩
  have host : Host (extend H A B False) := ⟨extend_symm sym, extend_irr irr⟩
  have side : Side (extend H A B False) (extend H A B False) (ground P) := by
    refine ⟨host.symm, fun _ _ _ _ h => h, fun _ _ _ _ h _ => h, core.1, ?_⟩
    exact fun _ _ _ _ _ _ h _ _ => Or.inl h
  apply two_completions host side (fun _ h => h) (counts_weight count) core.2 _ _
    (outside_candidate hl) (outside_candidate hr)
  intro eq
  exact ne (funext fun u => congrFun eq (.old u))

/-- Only triangles inside tops need coverage. The first clause keeps bare
    contacts. The second tests host edges among exterior neighbours of w. -/
def TopCover (G H : V → V → Prop) (m : (V → Prop) → Nat) (b : Nat)
    (P L : V → Prop) (w : V) : Prop :=
  ∀ I, Inside I P → Independent H I → m I = b →
    (∀ u, I u → G w u → ¬ L u → Marked G w u) ∧
    (∀ u t, I u → I t → G w u → G w t → G u t → L u ∨ L t)

/-- If the competing rows coincide, every top has a second hit.
    This avoids any need to search through all near sets. -/
theorem common_cover_erase (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (pf : Inside P F) (pv : ¬ P v)
    (vw : Marked G v w) (vz : Marked G v z) (away : ∀ u, P u → ¬ G v u)
    (ne : w ≠ z) (apart : ¬ G w z)
    (hl : Outside H m b P A B L) (cw : TopCover G H m b P L w)
    (cz : TopCover G H m b P L z) (x : V) :
    Outside H m b P A B (fun u => L u ∧ u ≠ x) := by
  classical
  refine ⟨⟨fun u hu => hl.1.1 u hu.1,
    fun u t hu ht => hl.1.2.1 u t hu.1 ht.1, ?_⟩,
    fun u hu => hl.2.1 u hu.1, fun u hu => hl.2.2 u hu.1⟩
  intro I ip ind eq
  apply Classical.byContradiction
  intro miss
  obtain ⟨q, iq, lq⟩ := hl.1.2.2 I ip ind eq
  have qx : q = x := Classical.byContradiction (fun h => miss ⟨q, iq, lq, h⟩)
  subst q
  let S : V → Prop := fun u => I u ∧ u ≠ x
  have rest : Insert x S = I := by
    funext u
    apply propext
    constructor
    · intro h
      rcases h with h | h
      · subst u
        exact iq
      · exact h.1
    · intro h
      by_cases ux : u = x
      · exact Or.inl ux
      · exact Or.inr ⟨h, ux⟩
  have card := count x S (fun h => h.2 rfl)
  rw [rest, eq] at card
  have out : Apart S L := fun u hu lu => miss ⟨u, hu.1, lu, hu.2⟩
  have sp : Inside S P := fun u hu => ip u hu.1
  have safeS : Safe G S := side_safe side (fun u hu => pf u (sp u hu))
    (fun u t hu ht => ind u t hu.1 ht.1)
  have hw := cw I ip ind eq
  have hz := cz I ip ind eq
  have safeZ : Safe G (Insert z S) := by
    apply safe_insert g z safeS
    · exact fun u hu e => hz.1 u hu.1 e (out u hu)
    · intro u t hu ht zu zt ut
      exact Or.elim (hz.2 u t hu.1 ht.1 zu zt ut) (out u hu) (out t ht)
  have inTail : ∀ u, Insert z S u → G w u → S u := by
    intro u hu wu
    rcases hu with e | su
    · subst u
      exact False.elim (apart wu)
    · exact su
  have safeW : Safe G (Insert w (Insert z S)) := by
    apply safe_insert g w safeZ
    · intro u hu wu
      have su := inTail u hu wu
      exact hw.1 u su.1 wu (out u su)
    · intro u t hu ht wu wt ut
      have su := inTail u hu wu
      have st := inTail t ht wt
      exact Or.elim (hw.2 u t su.1 st.1 wu wt ut) (out u su) (out t st)
  have link (u : V) (hu : Insert w (Insert z S) u) (vu : G v u) : u = w ∨ u = z := by
    rcases hu with e | e | su
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (away u (sp u su) vu)
  have safe : Safe G (Insert v (Insert w (Insert z S))) := by
    apply safe_insert g v safeW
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
  have noZ : ¬ S z := fun h => away z (sp z h) vz.1
  have noW : ¬ Insert z S w :=
    fun h => Or.elim h ne (fun sw => away w (sp w sw) vw.1)
  have noV : ¬ Insert w (Insert z S) v := by
    intro h
    rcases h with e | e | sv
    · subst w
      exact g.irr v vw.1
    · subst z
      exact g.irr v vz.1
    · exact pv (sp v sv)
  have bound := cap _ safe
  rw [count v _ noV, count w _ noW, count z _ noZ] at bound
  omega

#print axioms outside_candidate
#print axioms outside_pair_repair
#print axioms common_cover_erase

end Erdos151.RamseyRelative.Alternating
