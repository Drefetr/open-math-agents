import Init

/- A nine-vertex cover cannot meet every edge of the minimal witness.
   We need only one open triangle-free neighbourhood of size at least
   eight at a vertex off the proposed cover. -/
namespace Erdos151.Round111

variable {V : Type} (Q : V → V → Prop)

def Splits (s : V → V → Prop) : Prop :=
  (∀ x y, s x y ↔ s y x) ∧
  ∀ a b c, Q a b → Q b c → Q c a →
    ¬ ((s a b ↔ s b c) ∧ (s b c ↔ s c a))

private theorem constant {a b c : Prop}
    (h : ((a ↔ b) ↔ (b ↔ c)) ∧ ((b ↔ c) ↔ (c ↔ a))) :
    (a ↔ b) ∧ (b ↔ c) := by
  by_cases x : a <;> by_cases y : b <;> by_cases z : c <;> simp_all

theorem nine_cover (d : List V) (len : d.length ≤ 9)
    (cover : ∀ x y, Q x y → x ∈ d ∨ y ∈ d)
    (v : V) (out : v ∉ d)
    (nb : List V) (nodup : nb.Nodup) (deg : 8 ≤ nb.length)
    (adj : ∀ x ∈ nb, Q v x)
    (irr : ∀ x, ¬ Q x x)
    (link : ∀ a b c, Q v a → Q v b → Q v c → Q a b → Q b c → Q c a → False) :
    ∃ s, Splits Q s := by
  have inside : nb ⊆ d := by
    intro x hx
    exact (cover v x (adj x hx)).resolve_left out
  have pair : ∀ a b, Q a b → ¬ Q v a → ¬ Q v b → a ∈ d → b ∈ d → False := by
    intro a b ab ha hb ad bd
    have ne : a ≠ b := by
      intro e
      subst b
      exact irr a ab
    have na : a ∉ nb := fun h => ha (adj a h)
    have nbb : b ∉ nb := fun h => hb (adj b h)
    have nd : (a :: b :: nb).Nodup := by simp [ne, na, nbb, nodup]
    have sub : a :: b :: nb ⊆ d := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ad
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bd
      exact inside hx
    have le := nd.length_le_of_subset sub
    simp only [List.length_cons] at le
    omega
  refine ⟨fun x y => (Q v x ↔ Q v y), fun x y => iff_comm, ?_⟩
  intro a b c ab bc ca eq
  have same := constant eq
  by_cases ha : Q v a
  · exact link a b c ha (same.1.mp ha) (same.2.mp (same.1.mp ha)) ab bc ca
  have hb := mt same.1.mpr ha
  have hc := mt same.2.mpr hb
  by_cases ad : a ∈ d
  · rcases cover b c bc with bd | cd
    · exact pair a b ab ha hb ad bd
    · exact pair c a ca hc ha cd ad
  · exact pair b c bc hb hc ((cover a b ab).resolve_left ad) ((cover c a ca).resolve_right ad)

#print axioms nine_cover
end Erdos151.Round111
