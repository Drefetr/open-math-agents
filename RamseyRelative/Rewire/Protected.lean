import Two

/-!
Isolated draft for Deletion §1. H is the graph after deletions.
The sets E and Y refer to the original labels.
-/

namespace Erdos151.RamseyRelative.Rewire
open Erdos151.RamseyRelative.DegreeThree
open Erdos151.RamseyRelative.Alternating

variable {V : Type} {H G L : V → V → Prop} {m : (V → Prop) → Nat}
    {b : Nat} {K A B E Y : V → Prop} {p : V} {e : Prop}

/-- A replacement forces a one-vertex extension on the smaller graph. -/
theorem smaller (simple : Host H) (counts : Counts m)
    (pk : K p) (py : ¬ Y p) (yk : Inside Y K)
    (away : ∀ y, Y y → ¬ H p y)
    (ek : Inside E K) (ey : Apart E Y) (ep : ¬ E p)
    (free : Independent H E) (size : m E = b)
    (ak : Inside A K) (bk : Inside B K) (fits : FitsTwo H m (b+1) K A B e) :
    Capped H m b Y ∧ ∃ X, Candidate H m b Y X := by
  classical
  obtain ⟨tf, cap, ca, cb, sep, cover⟩ := (two_iff ak bk).mp fits
  have up : ∀ S, Inside S Y → Independent H S →
      Inside (Insert p S) K ∧ Independent H (Insert p S) ∧
      m (Insert p S) = m S + 1 := by
    intro S sy si
    refine ⟨?_, ind_insert simple.symm p (simple.irr p) si
      (fun u su => away u (sy u su)), counts p S (fun sp => py (sy p sp))⟩
    intro u hu
    rcases hu with h | h
    · exact h.symm ▸ pk
    · exact yk u (sy u h)
  constructor
  · intro S sy si
    obtain ⟨sub, ind, wt⟩ := up S sy si
    have bound := cap _ sub ind
    rw [wt] at bound
    exact Nat.le_of_succ_le_succ bound
  have project : ∀ X, Candidate H m (b+1) K X → ¬ X p →
      ∃ Z, Candidate H m b Y Z := by
    intro X cx xp
    refine ⟨fun u => Y u ∧ X u, fun _ h => h.1,
      fun u v hu hv => cx.2.1 u v hu.2 hv.2, ?_⟩
    intro S sy si sz
    obtain ⟨sub, ind, wt⟩ := up S sy si
    rw [sz] at wt
    obtain ⟨u, hu, xu⟩ := cx.2.2 _ sub ind wt
    rcases hu with h | h
    · exact False.elim (xp (h ▸ xu))
    · exact ⟨u, h, sy u h, xu⟩
  by_cases pa : A p
  · by_cases pb : B p
    · have ne : ¬ e := fun he => sep he p pa pb
      obtain ⟨g, eg, hg⟩ := cover ne E ek free size
      have pg : ¬ H p g := by
        rcases hg with ag | bg
        · exact ca.2.1 p g pa ag
        · exact cb.2.1 p g pb bg
      refine ⟨fun u => Y u ∧ H g u, fun _ h => h.1, ?_, ?_⟩
      · intro u v hu hv uv
        exact tf g u v (ek g eg) (yk u hu.1) (yk v hv.1)
          hu.2 uv (simple.symm _ _ hv.2)
      · intro S sy si sz
        apply Classical.byContradiction
        intro miss
        obtain ⟨sub, ind, wt⟩ := up S sy si
        have absent : ¬ Insert p S g := by
          intro hg'
          rcases hg' with h | h
          · exact ep (h ▸ eg)
          · exact ey g eg (sy g h)
        have clean : ∀ u, Insert p S u → ¬ H g u := by
          intro u hu gu
          rcases hu with h | h
          · subst u
            exact pg (simple.symm _ _ gu)
          · exact miss ⟨u, h, sy u h, gu⟩
        have incl : Inside (Insert g (Insert p S)) K := by
          intro u hu
          rcases hu with h | h
          · exact h.symm ▸ ek g eg
          · exact sub u h
        have bound := cap _ incl (ind_insert simple.symm g (simple.irr g) ind clean)
        rw [counts g _ absent, wt, sz] at bound
        exact Nat.not_succ_le_self _ bound
    · exact project B cb pb
  · exact project A ca pa

/-- Original tests in G and relaxed independence in L block every
intermediate graph H. Only adjacency on Y is relevant. -/
theorem no_intermediate
    (lo : ∀ u v, Y u → Y v → L u v → H u v)
    (hi : ∀ u v, Y u → Y v → H u v → G u v)
    (cert : ∀ X, Inside X Y → Independent L X → ¬ Hits G m b Y X) :
    ¬ ∃ X, Candidate H m b Y X := by
  intro h
  obtain ⟨X, sub, ind, hit⟩ := h
  refine cert X sub ?_ ?_
  · exact fun u v xu xv luv => ind u v xu xv (lo u v (sub u xu) (sub v xv) luv)
  · intro S sy si sz
    exact hit S sy (fun u v su sv huv =>
      si u v su sv (hi u v (sy u su) (sy v sv) huv)) sz

#print axioms smaller
#print axioms no_intermediate
end Erdos151.RamseyRelative.Rewire
