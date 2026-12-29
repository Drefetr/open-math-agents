import Ranks

/-! Decide the three internal adjacencies from a single final old graph
    and three indexed rows. Equal row predicates are allowed. -/
namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α : Type} {d : Enumeration α} {K : α → α → Prop}
    {C : Nat} {R : Port → α → Prop} {L : Port → Port → Prop}

def Forced (d : Enumeration α) (K : α → α → Prop) (C : Nat)
    (R : Port → α → Prop) (i j : Port) : Prop :=
  i ≠ j ∧ ¬ Near d K C R i j

theorem forced_iff (i j : Port) :
    Forced d K C R i j ↔ i ≠ j ∧ ∃ I, Independent K I ∧ d.card I = C - 1 ∧
      Apart I (R i) ∧ Apart I (R j) := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro I _ ind sz
    apply Classical.byContradiction
    intro miss
    exact none ⟨I, ind, sz, fun x h r => miss ⟨x,h,.inl r⟩,
      fun x h r => miss ⟨x,h,.inr r⟩⟩
  · rintro ⟨I, ind, sz, a, b⟩ hit
    obtain ⟨x, h, r⟩ := hit I (fun _ _ => trivial) ind sz
    exact r.elim (a x h) (b x h)

theorem forced_host : Host (Forced d K C R) := by
  constructor
  · intro i j h
    obtain ⟨ne, I, ind, sz, a, b⟩ := (forced_iff i j).mp h
    exact (forced_iff j i).mpr ⟨ne.symm, I, ind, sz, b, a⟩
  · exact fun _ h => h.1 rfl

def LegalPair (R : Port → α → Prop) (i j : Port) : Prop :=
  i ≠ j ∧ Apart (R i) (R j)

/-- The last disjunction only needs inspection when the forced graph is empty.
    In particular an empty family of legal pairs activates the lower hit. -/
structure Test (d : Enumeration α) (K : α → α → Prop)
    (C : Nat) (R : Port → α → Prop) : Prop where
  old : Good d C K
  free : ∀ i, Independent K (R i)
  single : ∀ i, Hits K d.card C allV (R i)
  legal : ∀ i j, Forced d K C R i j → Apart (R i) (R j)
  tf : TriangleFreeOn (Forced d K C R) allV
  finish : HasEdge (LegalPair R) ∨ Lower d K C R

theorem forced_required (ok : Good (d.sum ports) C (graph K L R)) :
    ∀ i j, Forced d K C R i j → L i j := by
  obtain ⟨_, _, _, _, _, _, tests⟩ := triple_works_iff.mp ok
  exact fun i j h => Classical.byContradiction fun off => h.2 (tests.pair i j h.1 off)

theorem test_of_good (ok : Good (d.sum ports) C (graph K L R)) : Test d K C R := by
  have req := forced_required ok
  obtain ⟨k, l, tf, tl, free, sep, ranks⟩ := triple_works_iff.mp ok
  refine ⟨⟨k, tf, ranks.old⟩, free, ranks.single, fun i j e => sep i j (req i j e),
    fun i j u x y z a b c => tl i j u x y z (req i j a) (req j u b) (req u i c), ?_⟩
  by_cases h : HasEdge L
  · obtain ⟨i, j, e⟩ := h
    exact .inl ⟨i, j, fun eq => l.irr j (eq ▸ e), sep i j e⟩
  · exact .inr (ranks.triple h)

private theorem install (h : Test d K C R) (l : Host L)
    (tf : TriangleFreeOn L allV) (sep : ∀ i j, L i j → Apart (R i) (R j))
    (req : ∀ i j, Forced d K C R i j → L i j)
    (low : ¬ HasEdge L → Lower d K C R) :
    Good (d.sum ports) C (graph K L R) := by
  refine triple_works_iff.mpr ⟨h.old.1, l, h.old.2.1, tf, h.free, sep,
    h.old.2.2, h.single, ?_, low⟩
  exact fun i j ne off => Classical.byContradiction fun miss => off (req i j ⟨ne, miss⟩)

theorem use_forced (h : Test d K C R)
    (pay : HasEdge (Forced d K C R) ∨ Lower d K C R) :
    Good (d.sum ports) C (graph K (Forced d K C R) R) :=
  install h forced_host h.tf h.legal (fun _ _ e => e) pay.resolve_left

def just (u v i j : Port) : Prop := (i = u ∧ j = v) ∨ (i = v ∧ j = u)

theorem use_any_legal (h : Test d K C R) (none : ¬ HasEdge (Forced d K C R))
    {u v : Port} (pair : LegalPair R u v) :
    Good (d.sum ports) C (graph K (just u v) R) := by
  have ne := pair.1
  refine install h ?_ ?_ ?_ (fun i j e => False.elim (none ⟨i,j,e⟩))
    (fun no => False.elim (no ⟨u, v, .inl ⟨rfl, rfl⟩⟩))
  · constructor <;> unfold just <;> grind
  · unfold TriangleFreeOn just
    grind
  · rintro i j (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact pair.2
    · exact fun x a b => pair.2 x b a

theorem exists_internal_iff :
    (∃ L, Good (d.sum ports) C (graph K L R)) ↔ Test d K C R := by
  constructor
  · exact fun ⟨_, ok⟩ => test_of_good ok
  · intro h
    by_cases edge : HasEdge (Forced d K C R)
    · exact ⟨_, use_forced h (.inl edge)⟩
    · rcases h.finish with ⟨u, v, legal⟩ | low
      · exact ⟨_, use_any_legal h edge legal⟩
      · exact ⟨_, use_forced h (.inr low)⟩

end Erdos151.RamseyRelative.Triple
