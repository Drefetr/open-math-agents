import order67_lean.witness.Basic
import order67_lean.reduction.Invariants
import order67_lean.reduction.Presentation

/-! Intrinsic minimality is independent of both the host and the retained set. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction

variable {V : Type} {G Q : Graph V} {S T : V → Prop} {v : V}

def Supported (Q : Graph V) (S : V → Prop) : Prop := ∀ x, support Q x → S x

/-- Vertices of the witnesses that still survive on S. -/
def live (G : Graph V) (S : V → Prop) (x : V) : Prop :=
  ∃ Q, Witness G Q ∧ Supported Q S ∧ support Q x

theorem support_nonempty (m : Minimal Q) : ∃ x, support Q x := by
  apply Classical.byContradiction
  intro none
  exact m.1 ⟨fun _ _ => false, fun _ _ => rfl,
    fun x y _ xy _ _ _ => none ⟨x,y,xy⟩⟩

theorem sub_inherited_iff :
    Sub Q (inherited G S) ↔ Sub Q (marked G) ∧ Supported Q S := by
  constructor
  · intro sub
    exact ⟨fun _ _ e => (sub e).1, fun _ ⟨_,e⟩ => (sub e).2.1⟩
  · rintro ⟨sub,inside⟩ x y e
    exact ⟨sub e,inside x ⟨y,e⟩,inside y ⟨x,Q.symm e⟩⟩

theorem surviving_iff :
    Sub Q (inherited G S) ∧ Minimal Q ↔ Witness G Q ∧ Supported Q S := by
  rw [sub_inherited_iff]
  exact ⟨fun ⟨⟨s,t⟩,m⟩ => ⟨⟨s,m⟩,t⟩, fun ⟨⟨s,m⟩,t⟩ => ⟨⟨s,t⟩,m⟩⟩

theorem support_sub_active (w : Witness G Q) (hv : support Q v) : active G v := by
  obtain ⟨u,e⟩ := hv
  exact ⟨u,Q,w,e⟩

theorem active_iff : active G v ↔ ∃ Q, Witness G Q ∧ support Q v :=
  ⟨fun ⟨u,Q,w,e⟩ => ⟨Q,w,u,e⟩, fun ⟨_,w,hv⟩ => support_sub_active w hv⟩

theorem live_subset (h : live G S v) : S v := by
  obtain ⟨_,_,s,hv⟩ := h
  exact s v hv

theorem live_mono (sub : ∀ x, S x → T x) (h : live G S v) : live G T v := by
  obtain ⟨Q,w,s,hv⟩ := h
  exact ⟨Q,w,fun x hx => sub x (s x hx),hv⟩

theorem live_all (G : Graph V) : live G (fun _ => True) = active G := by
  funext x
  apply propext
  rw [active_iff]
  exact ⟨fun ⟨Q,w,_,h⟩ => ⟨Q,w,h⟩, fun ⟨Q,w,h⟩ => ⟨Q,w,fun _ _ => trivial,h⟩⟩

theorem supported_live (w : Witness G Q) (s : Supported Q S) : Supported Q (live G S) :=
  fun _ h => ⟨Q,w,s,h⟩

theorem sub_own_support (w : Witness G Q) : Sub Q (inherited G (support Q)) :=
  sub_inherited_iff.mpr ⟨w.1,fun _ h => h⟩

/-- Spanning with isolates and the subtype pullback have the same colourability. -/
theorem inherited_pull_iff :
    Colourable (inherited G S) ↔ Colourable (pull (marked G) (@Subtype.val V S)) := by
  classical
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun x y => c x.val y.val,fun _ _ => h.1 _ _,
      fun x y z xy yz zx => h.2 _ _ _ ⟨xy,x.property,y.property⟩
        ⟨yz,y.property,z.property⟩ ⟨zx,z.property,x.property⟩⟩
  · rintro ⟨c,h⟩
    let f (x y : V) := if hx : S x then
      if hy : S y then c ⟨x,hx⟩ ⟨y,hy⟩ else false else false
    refine ⟨f,?_,?_⟩
    · intro x y
      by_cases hx : S x <;> by_cases hy : S y <;> simp [f,hx,hy,h.1]
    · rintro x y z ⟨xy,hx,hy⟩ ⟨yz,_,hz⟩ ⟨zx,_,_⟩
      simpa only [f,dif_pos hx,dif_pos hy,dif_pos hz] using
        h.2 ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ xy yz zx

section Finite

variable {n : Nat} {G Q : Graph (Fin n)} {S D : Fin n → Prop}

theorem noncolourable_inherited_iff :
    ¬ Colourable (inherited G S) ↔ ∃ Q, Witness G Q ∧ Supported Q S := by
  constructor
  · intro bad
    obtain ⟨Q,h⟩ := exists_minimal bad
    exact ⟨Q,surviving_iff.mp h⟩
  · rintro ⟨Q,w,s⟩ good
    exact w.2.1 (good.mono (sub_inherited_iff.mpr ⟨w.1,s⟩))

theorem colourable_iff_live_empty :
    Colourable (inherited G S) ↔ ∀ x, ¬ live G S x := by
  constructor
  · rintro good _ ⟨Q,w,s,_⟩
    exact noncolourable_inherited_iff.mpr ⟨Q,w,s⟩ good
  · intro none
    apply Classical.byContradiction
    intro bad
    obtain ⟨Q,w,s⟩ := noncolourable_inherited_iff.mp bad
    obtain ⟨x,h⟩ := support_nonempty w.2
    exact none x ⟨Q,w,s,h⟩

/-- Deleting D from S is terminal exactly when it hits every surviving witness. -/
theorem terminal_iff_hit :
    Colourable (inherited G (fun x => S x ∧ ¬ D x)) ↔
      ∀ Q, Witness G Q → Supported Q S → ∃ x, support Q x ∧ D x := by
  constructor
  · intro good Q w s
    apply Classical.byContradiction
    intro miss
    exact noncolourable_inherited_iff.mpr
      ⟨Q,w,fun x h => ⟨s x h,fun d => miss ⟨x,h,d⟩⟩⟩ good
  · intro hit
    apply Classical.byContradiction
    intro bad
    obtain ⟨Q,w,s⟩ := noncolourable_inherited_iff.mp bad
    obtain ⟨x,h,d⟩ := hit Q w (fun x h => (s x h).1)
    exact (s x h).2 d

theorem colourable_compl_iff_hit :
    Colourable (inherited G (fun x => ¬ D x)) ↔
      ∀ Q, Witness G Q → ∃ x, support Q x ∧ D x := by
  simpa [Supported] using (terminal_iff_hit (G := G) (S := fun _ => True) (D := D))

end Finite
end Erdos151.Order67.WitnessCore
