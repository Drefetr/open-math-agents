prelude
import Init.Tactics
import Init.NotationExtra
import Init.Core
import Init.RCases

/-!
One component of the simultaneous exchange. S is the deleted shore and T
the retained shore. U is the release and X covers the exposed contact and
support pairs. Witnesses and shores refer to the original labels.
-/

namespace RamseyRelative.Balanced101

variable {V : Type}

def Sub (A B : V → Prop) := ∀ v, A v → B v
def Miss (A B : V → Prop) := ∀ v, A v → B v → False

/-- On a fixed balanced component, one can retain either shore without
changing the record. An independent installation avoids one shore. -/
theorem preserve_record {R W S T I : V → Prop}
    (base : Miss R I)
    (ind : ∀ a b, S a → T b → I a → I b → False)
    (dec : (∃ a, S a ∧ I a) ∨ ¬ ∃ a, S a ∧ I a)
    (realise : ∀ L, L = S ∨ L = T →
      ∃ W' : V → Prop, (∀ v, W' v ↔ R v ∨ L v) ∧
        ∀ v, ¬ S v → ¬ T v → (W' v ↔ W v)) :
    ∃ W' : V → Prop, Miss W' I ∧ ∀ v, ¬ S v → ¬ T v → (W' v ↔ W v) := by
  have keep (L : V → Prop) (h : L = S ∨ L = T) (m : Miss L I) :
      ∃ W' : V → Prop, Miss W' I ∧ ∀ v, ¬ S v → ¬ T v → (W' v ↔ W v) := by
    obtain ⟨w, hw, eq⟩ := realise L h
    refine ⟨w, ?_, eq⟩
    intro v hv i
    rcases (hw v).mp hv with r | l
    · exact base v r i
    · exact m v l i
  rcases dec with ⟨a, s, i⟩ | h
  · exact keep T (.inr rfl) (fun b t j => ind a b s t i j)
  · exact keep S (.inl rfl) (fun a s i => h ⟨a, s, i⟩)

/-- A witness after a mixed exchange forces restoration of the entire
touched shore and deletion of the whole opposite shore. The two matching
directions are existence and surjectivity of supported partners. -/
theorem whole_shores {S T U X W : V → Prop} {partner exposed : V → V → Prop}
    (touch : ∃ a, S a ∧ U a)
    (one : Sub S W ∨ Sub T W)
    (paid : ∀ a, S a → W a → U a)
    (miss : Miss W X)
    (forward : ∀ a, S a → ∃ b, T b ∧ partner a b)
    (back : ∀ b, T b → ∃ a, S a ∧ partner a b)
    (support : ∀ a b, S a → T b → partner a b → U a →
      ∃ q, W q ∧ exposed b q)
    (cover : ∀ b q, exposed b q → X b ∨ X q) :
    Sub S U ∧ Sub T X := by
  have force (a b : V) (s : S a) (t : T b) (p : partner a b) (u : U a) : X b := by
    obtain ⟨q, w, e⟩ := support a b s t p u
    rcases cover b q e with l | r
    · exact l
    · exact False.elim (miss q w r)
  have allS : Sub S U := by
    rcases one with h | h
    · exact fun a s => paid a s (h a s)
    · obtain ⟨a, s, u⟩ := touch
      obtain ⟨b, t, p⟩ := forward a s
      exact False.elim (miss b (h b t) (force a b s t p u))
  refine ⟨allS, ?_⟩
  intro b t
  obtain ⟨a, s, p⟩ := back b t
  exact force a b s t p (allS a s)

#print axioms preserve_record
#print axioms whole_shores

end RamseyRelative.Balanced101
