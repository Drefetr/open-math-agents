prelude
import Init.RCases
import Init.ByCases
import Init.Classical
import Init.Data.List.Lemmas
import Init.Omega

/-!
# Simultaneous suppression of deletion witnesses

`E` indexes potential additions. `W` indexes the *sets* in the union
of the tested witness families. The application takes `hit e w` to mean
containment of the pair e in w. No computable enumeration is required.
-/

namespace RamseyRelative.Completion80

universe u v

variable {E : Type u} {W : Type v}

def sub {α : Type u} (a b : α → Prop) : Prop := ∀ x, a x → b x

variable (hit : E → W → Prop)

def covered (F : E → Prop) (w : W) : Prop := ∃ e, F e ∧ hit e w

/-- More witnesses covered, then fewer pairs by inclusion. -/
def better (F G : E → Prop) : Prop :=
  sub (covered hit G) (covered hit F) ∧
    (¬ sub (covered hit F) (covered hit G) ∨ (sub F G ∧ ¬ sub G F))

private theorem better_trans {F G H : E → Prop} (fg : better hit F G)
    (gh : better hit G H) : better hit F H := by
  refine ⟨fun w hw => fg.1 w (gh.1 w hw), ?_⟩
  by_cases fh : sub (covered hit F) (covered hit H)
  · right
    have a := fg.2.resolve_left (fun n => n (fun w hw => gh.1 w (fh w hw)))
    have b := gh.2.resolve_left (fun n => n (fun w hw => fh w (fg.1 w hw)))
    exact ⟨fun e he => b.1 e (a.1 e he), fun h => a.2 (fun e he => h e (b.1 e he))⟩
  · exact .inl fh

private theorem best_in_list (xs : List (E → Prop)) (hne : xs ≠ []) :
    ∃ F ∈ xs, ∀ G ∈ xs, ¬ better hit G F := by
  have irr : ∀ F, ¬ better hit F F := by
    intro F h
    rcases h.2 with hn | hn
    · exact hn h.1
    · exact hn.2 hn.1
  induction xs with
  | nil => contradiction
  | cons A xs ih =>
    by_cases nil : xs = []
    · subst xs
      exact ⟨A, by simp, by simpa using irr A⟩
    obtain ⟨F,hF,hmax⟩ := ih nil
    by_cases af : better hit A F
    · refine ⟨A, by simp, ?_⟩
      intro G hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact irr G
      · exact fun ga => hmax G hg (better_trans hit ga af)
    · refine ⟨F, List.mem_cons_of_mem A hF, ?_⟩
      intro G hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact af
      · exact hmax G hg

def Private (F : E → Prop) (e : E) (w : W) : Prop :=
  hit e w ∧ ∀ f, F f → hit f w → f = e

/-- Enumerate the legal families including the empty one. Downward
closure is only used for one-pair removals. The selected family has
private charges and no survivor admits a further legal internal pair. -/
theorem completion (legal : (E → Prop) → Prop)
    (empty : legal (fun _ => False))
    (finite : ∃ xs : List (E → Prop), ∀ F, F ∈ xs ↔ legal F)
    (erase : ∀ F, legal F → ∀ e, legal (fun f => F f ∧ f ≠ e)) :
    ∃ F, legal F ∧
      (∀ e, F e → ∃ w, Private hit F e w) ∧
      (∀ w, ¬ covered hit F w → ∀ e, hit e w → ¬ legal (fun f => F f ∨ f = e)) := by
  obtain ⟨xs,rep⟩ := finite
  have hne : xs ≠ [] := by
    have h := (rep _).mpr empty
    intro he
    simp [he] at h
  obtain ⟨F,hF,hmax⟩ := best_in_list hit xs hne
  have ok := (rep F).mp hF
  refine ⟨F, ok, ?_, ?_⟩
  · intro e he
    apply Classical.byContradiction
    intro hn
    apply hmax _ ((rep _).mpr (erase F ok e))
    refine ⟨?_, .inr ⟨fun _ hf => hf.1, fun h => (h e he).2 rfl⟩⟩
    rintro w ⟨f,hf,hw⟩
    by_cases eq : f = e
    · subst f
      apply Classical.byContradiction
      intro miss
      exact hn ⟨w, hw, fun g hg gw => Classical.byContradiction
        (fun ne => miss ⟨g, ⟨hg,ne⟩, gw⟩)⟩
    · exact ⟨f, ⟨hf,eq⟩, hw⟩
  · intro w miss e he add
    apply hmax _ ((rep _).mpr add)
    refine ⟨?_, .inl (fun back => miss (back w ⟨e, .inr rfl, he⟩))⟩
    rintro v ⟨f,hf,hv⟩
    exact ⟨f, .inl hf, hv⟩

theorem private_injective {F : E → Prop} {e f : E} {w : W}
    (hf : F f) (pe : Private hit F e w) (pf : Private hit F f w) : f = e :=
  pe.2 f hf pf.1

/-! Arithmetic for the protected crossing matching. Here u,v count the
uncovered vertices of the two shores after paying x,y cover vertices.
The row implications are graph inputs, proved in the report. -/

theorem fourteen_cover {a b u v x y : Nat}
    (ha : 11 ≤ a) (hb : 11 ≤ b)
    (ma : 13*a ≤ 3*(u+x)) (mb : 13*b + 3 ≤ 3*(v+y))
    (rowA : 3*b+2 ≤ v → 4*u ≤ 15*a+1)
    (rowB : 3*a+2 ≤ u → 4*v ≤ 15*b+1)
    (rowA' : 4*b+2 ≤ v → 5*u ≤ 15*a+1) :
    15 ≤ x+y := by
  omega

/-- With no protected set the same incidence test gives a larger matching. -/
theorem unprotected_cover {a b u v x y : Nat}
    (ha : 11 ≤ a) (hb : 11 ≤ b)
    (ma : 13*a ≤ 3*(u+x)) (mb : 13*b + 3 ≤ 3*(v+y))
    (rowA : 3*b < v → 4*u ≤ 14*a)
    (rowB : 3*a < u → 4*v ≤ 14*b)
    (rowA' : 4*b < v → 5*u ≤ 14*a)
    (rowB' : 4*a < u → 5*v ≤ 14*b) :
    18 ≤ x+y := by
  by_cases small : a = 11
  · subst a
    omega
  omega

#print axioms unprotected_cover
#print axioms completion
#print axioms private_injective
#print axioms fourteen_cover

end RamseyRelative.Completion80
