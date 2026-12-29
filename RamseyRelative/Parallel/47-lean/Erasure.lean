import Assembly

/-!
A fixed last neighbourhood on a graph B that already contains the chosen pair.
Only old pairs may be erased. All vertices in this file belong to B except
the one extra vertex labelled by Unit.
-/

namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Repair

variable {α : Type} {B K : α → α → Prop} {d : Enumeration α}
  {F T : α → Prop} {C : Nat}

/-- Keep every edge except those whose two endpoints are in T. -/
def prune (B : α → α → Prop) (T : α → Prop) (x y : α) : Prop :=
  B x y ∧ ¬ (T x ∧ T y)

theorem prune_host (b : Host B) : Host (prune B T) where
  symm x y e := ⟨b.symm x y e.1, fun both => e.2 both.symm⟩
  irr x e := b.irr x e.1

theorem prune_removed (x y : α) :
    (B x y ∧ ¬ prune B T x y) ↔ (B x y ∧ T x ∧ T y) :=
  ⟨fun h => ⟨h.1, Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩⟩,
   fun h => ⟨h.1, fun e => e.2 h.2⟩⟩

/-- Every deletion-only result making T independent is a subgraph of prune. -/
theorem prune_largest (sub : ∀ x y, K x y → B x y)
    (free : Independent K T) : ∀ x y, K x y → prune B T x y :=
  fun x y e => ⟨sub x y e, fun h => free x y h.1 h.2 e⟩

/-- Pruning can produce new independent sets, but each new one meets T. -/
theorem prune_hits_iff :
    Hits (prune B T) d.card C allV T ↔ Hits B d.card C allV T := by
  constructor
  · intro hit I sub ind
    exact hit I sub (fun x y hx hy e => ind x y hx hy e.1)
  · intro hit I sub ind sz
    apply Classical.byContradiction
    intro miss
    apply miss
    apply hit I sub _ sz
    intro x y hx hy e
    exact ind x y hx hy ⟨e, fun h => miss ⟨x, hx, h.1⟩⟩

def lastSite : Enumeration Unit where
  labels := [()]
  nodup := by simp
  covers := by intro u; cases u; simp

abbrev attach (K : α → α → Prop) (T : α → Prop) :=
  graph K (fun (_ _ : Unit) => False) (fun _ => T)

def LastWorks (d : Enumeration α) (K : α → α → Prop) (C : Nat)
    (T : α → Prop) : Prop :=
  Good (d.sum lastSite) C (attach K T)

theorem last_iff :
    LastWorks d K C T ↔
      Host K ∧ TriangleFreeOn K allV ∧ Independent K T ∧
      Capped K d.card C allV ∧ Hits K d.card C allV T := by
  constructor
  · rintro ⟨h, tf, cap⟩
    obtain ⟨tk, _, free, _⟩ := triangle_iff.mp tf
    have occ := cap_iff.mp cap
    refine ⟨(graph_host_iff.mp h).1, tk, free (), ?_, hits_iff.mpr ?_⟩
    · intro I _ ind
      have h0 := occ (fun _ => False) I (fun _ _ _ _ e => e) ind
        (fun _ no => no.elim)
      exact Nat.le_trans (Nat.le_add_right _ _) h0
    · intro I _ ind away
      have h1 := occ allV I (fun _ _ _ _ e => e) ind (fun _ _ => away)
      have sz : lastSite.card allV = 1 := by simp [lastSite, Enumeration.card, allV]
      rw [sz] at h1
      exact h1
  · rintro ⟨h, tf, free, cap, hit⟩
    refine ⟨graph_host h ⟨fun _ _ e => e, fun _ e => e⟩, triangle_iff.mpr ?_,
      cap_iff.mpr ?_⟩
    · exact ⟨tf, fun _ _ _ _ _ _ e => e.elim, fun _ => free, fun _ _ e => e.elim⟩
    · intro S I _ ind away
      by_cases hs : S ()
      · have sz : lastSite.card S = 1 := by simp [lastSite, Enumeration.card, hs]
        rw [sz]
        exact hit_loss cap hit (fun _ _ => trivial) ind (away () hs)
      · have sz : lastSite.card S = 0 := by simp [lastSite, Enumeration.card, hs]
        rw [sz, Nat.add_zero]
        exact cap I (fun _ _ => trivial) ind

/-- Given a fixed last row T, the edges of B internal to T are forced erasures.
F marks the old labels. Pay can impose any budget closed under taking subsets
of the erased pairs, including a bound on their unordered count. -/
theorem one_row_erasure_iff (b : Host B) (tf : TriangleFreeOn B allV)
    (Pay : (α → α → Prop) → Prop)
    (down : ∀ U V : α → α → Prop, (∀ x y, U x y → V x y) → Pay V → Pay U) :
    (∃ K, (∀ x y, K x y → B x y) ∧
      (∀ x y, B x y → ¬ K x y → F x ∧ F y) ∧
      Pay (fun x y => B x y ∧ ¬ K x y) ∧ LastWorks d K C T) ↔
    (∀ x y, B x y → T x → T y → F x ∧ F y) ∧
      Pay (fun x y => B x y ∧ T x ∧ T y) ∧
      Capped (prune B T) d.card C allV ∧ Hits B d.card C allV T := by
  constructor
  · rintro ⟨K, sub, loc, pay, works⟩
    obtain ⟨_, _, free, cap, hit⟩ := last_iff.mp works
    have keep := prune_largest sub free
    refine ⟨fun x y e hx hy => loc x y e (free x y hx hy),
      down _ _ (fun x y e => ⟨e.1, free x y e.2.1 e.2.2⟩) pay, ?_, ?_⟩
    · intro I inside ind
      exact cap I inside (fun x y hx hy e => ind x y hx hy (keep x y e))
    · intro I inside ind
      exact hit I inside (fun x y hx hy e => ind x y hx hy (sub x y e))
  · rintro ⟨loc, pay, cap, hit⟩
    refine ⟨prune B T, fun _ _ e => e.1, ?_,
      down _ _ (fun x y => (prune_removed x y).mp) pay, last_iff.mpr ?_⟩
    · intro x y e erased
      obtain ⟨_, hx, hy⟩ := (prune_removed x y).mp ⟨e, erased⟩
      exact loc x y e hx hy
    · exact ⟨prune_host b,
        fun x y z hx hy hz xy yz zx => tf x y z hx hy hz xy.1 yz.1 zx.1,
        fun _ _ hx hy e => e.2 ⟨hx, hy⟩, cap, prune_hits_iff.mpr hit⟩

end Erdos151.RamseyRelative.Triple
