import RootedSpokeExtension

namespace Erdos151.Residual

open Erdos151.RootedColoring (GoodEdgeColoring)

variable {V W : Type*}

/-- An ambient edge is bare when its endpoints have no common neighbor in the ambient graph. -/
def ambientBare (G : SimpleGraph W) (a b : W) : Prop :=
  G.Adj a b ∧ ¬ ∃ w, G.Adj a w ∧ G.Adj b w

private theorem ambientBare_symm {G : SimpleGraph W} {a b : W}
    (hab : ambientBare G a b) : ambientBare G b a := by
  refine ⟨hab.1.symm, ?_⟩
  rintro ⟨w, hbw, haw⟩
  exact hab.2 ⟨w, haw, hbw⟩

/-- The graph on the residual vertices consisting of edges belonging to an ambient triangle. -/
def nonbareGraph (G : SimpleGraph W) (emb : V ↪ W) : SimpleGraph V where
  Adj a b := G.Adj (emb a) (emb b) ∧ ∃ w, G.Adj (emb a) w ∧ G.Adj (emb b) w
  symm.symm := by
    rintro a b ⟨hab, w, haw, hbw⟩
    exact ⟨hab.symm, w, hbw, haw⟩
  loopless.irrefl a hab := G.irrefl hab.1

@[simp] theorem nonbareGraph_adj (G : SimpleGraph W) (emb : V ↪ W) {a b : V} :
    (nonbareGraph G emb).Adj a b ↔
      G.Adj (emb a) (emb b) ∧ ∃ w, G.Adj (emb a) w ∧ G.Adj (emb b) w :=
  Iff.rfl

theorem nonbareGraph_le (G : SimpleGraph W) (emb : V ↪ W) :
    nonbareGraph G emb ≤ G.comap emb := by
  intro a b hab
  exact (nonbareGraph_adj G emb).mp hab |>.1

/-- The comparison graph keeps every ambient bare edge and one color of the other edges. -/
def comparisonGraph (G : SimpleGraph W) (emb : V ↪ W) (color : V → V → Bool)
    (hsymm : ∀ a b, color a b = color b a) (keep : Bool) : SimpleGraph V where
  Adj a b := ambientBare G (emb a) (emb b) ∨
    (nonbareGraph G emb).Adj a b ∧ color a b = keep
  symm.symm := by
    rintro a b (hbare | ⟨hnonbare, hkeep⟩)
    · exact Or.inl (ambientBare_symm hbare)
    · exact Or.inr ⟨hnonbare.symm, (hsymm b a).trans hkeep⟩
  loopless.irrefl := by
    rintro a (hbare | ⟨hnonbare, _⟩)
    · exact G.irrefl hbare.1
    · exact (nonbareGraph G emb).irrefl hnonbare

@[simp] theorem comparisonGraph_adj (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) (keep : Bool)
    {a b : V} :
    (comparisonGraph G emb color hsymm keep).Adj a b ↔
      ambientBare G (emb a) (emb b) ∨ (nonbareGraph G emb).Adj a b ∧ color a b = keep :=
  Iff.rfl

theorem comparisonGraph_le (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hsymm : ∀ a b, color a b = color b a) (keep : Bool) :
    comparisonGraph G emb color hsymm keep ≤ G.comap emb := by
  intro a b hab
  rcases (comparisonGraph_adj G emb color hsymm keep).mp hab with hbare | ⟨hnonbare, _⟩
  · exact hbare.1
  · exact nonbareGraph_le G emb hnonbare

/-- A residual set contains no ambient bare edge and no triangle. -/
def AmbientSafe (G : SimpleGraph W) (emb : V ↪ W) (S : Finset V) : Prop :=
  (∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ ambientBare G (emb x) (emb y)) ∧
    (∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S →
      G.Adj (emb x) (emb y) → G.Adj (emb y) (emb z) → G.Adj (emb z) (emb x) → False)

private theorem nonbareGraph_triangle (G : SimpleGraph W) (emb : V ↪ W) {a b c : V}
    (hab : G.Adj (emb a) (emb b)) (hbc : G.Adj (emb b) (emb c))
    (hca : G.Adj (emb c) (emb a)) :
    (nonbareGraph G emb).Adj a b ∧ (nonbareGraph G emb).Adj b c ∧
      (nonbareGraph G emb).Adj c a :=
  ⟨⟨hab, emb c, hca.symm, hbc⟩, ⟨hbc, emb a, hab.symm, hca⟩,
    ⟨hca, emb b, hbc.symm, hab⟩⟩

/-- Each comparison graph is triangle-free when the nonbare edges have no monochromatic triangle. -/
theorem comparisonGraph_cliqueFree (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hcolor : GoodEdgeColoring (nonbareGraph G emb) color)
    (keep : Bool) : (comparisonGraph G emb color hcolor.1 keep).CliqueFree 3 := by
  classical
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hT
  have hle := comparisonGraph_le G emb color hcolor.1 keep
  obtain ⟨nab, nbc, nca⟩ := nonbareGraph_triangle G emb (hle hab) (hle hbc) (hle hac.symm)
  have color_eq_of_adj {x y : V} (hxy : (comparisonGraph G emb color hcolor.1 keep).Adj x y)
      (hnonbare : (nonbareGraph G emb).Adj x y) : color x y = keep := by
    rcases (comparisonGraph_adj G emb color hcolor.1 keep).mp hxy with hbare | ⟨_, hkeep⟩
    · exact (hbare.2 ((nonbareGraph_adj G emb).mp hnonbare).2).elim
    · exact hkeep
  have cab := color_eq_of_adj hab nab
  have cbc := color_eq_of_adj hbc nbc
  have cca := color_eq_of_adj hac.symm nca
  exact hcolor.2 a b c nab nbc nca ⟨cab.trans cbc.symm, cbc.trans cca.symm⟩

private theorem bool_eq_of_ne_keep (keep a b : Bool) (ha : a ≠ keep) (hb : b ≠ keep) : a = b := by
  cases keep <;> cases a <;> cases b <;> simp_all

/-- An independent set in a comparison graph contains no ambient bare edge and no triangle. -/
theorem ambientSafe_of_comparison_indep (G : SimpleGraph W) (emb : V ↪ W)
    (color : V → V → Bool) (hcolor : GoodEdgeColoring (nonbareGraph G emb) color)
    (keep : Bool) (S : Finset V)
    (hS : (comparisonGraph G emb color hcolor.1 keep).IsIndepSet (S : Set V)) :
    AmbientSafe G emb S := by
  constructor
  · intro a b ha hb hbare
    have hab := (comparisonGraph_adj G emb color hcolor.1 keep).mpr (Or.inl hbare)
    exact hS ha hb hab.ne hab
  · intro a b c ha hb hc hab hbc hca
    obtain ⟨nab, nbc, nca⟩ := nonbareGraph_triangle G emb hab hbc hca
    have color_ne_of_indep {x y : V} (hx : x ∈ S) (hy : y ∈ S)
        (hnonbare : (nonbareGraph G emb).Adj x y) : color x y ≠ keep := by
      intro hkeep
      exact hS hx hy hnonbare.ne <|
        (comparisonGraph_adj G emb color hcolor.1 keep).mpr (Or.inr ⟨hnonbare, hkeep⟩)
    have cab := color_ne_of_indep ha hb nab
    have cbc := color_ne_of_indep hb hc nbc
    have cca := color_ne_of_indep hc ha nca
    exact hcolor.2 a b c nab nbc nca
      ⟨bool_eq_of_ne_keep keep _ _ cab cbc, bool_eq_of_ne_keep keep _ _ cbc cca⟩

end Erdos151.Residual
