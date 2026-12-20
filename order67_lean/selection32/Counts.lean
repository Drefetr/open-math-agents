import order67_lean.selection32.Charges

namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

noncomputable def W (G : Host) : Int := total fun v => (degree G v : Int) + bareDegree G v
noncomputable def M (G : Host) : Int := edges (inherited G (outside G))
noncomputable def MHH (G : Host) : Int := edges (inherited G (highs G))

noncomputable def picked (G : Host) (Y : Set67) (c : V → V → Bool) : Int :=
  total fun x => total fun y => keep ((inherited G Y).adj x y ∧ c x y = true ∧ x < y) 1

noncomputable def size3 (G : Host) (Y : Set67) (c : Triple) : Int :=
  picked G Y (c 0) + picked G Y (c 1) + picked G Y (c 2)

def Needed (G : Host) (Y : Set67) (c : Triple) : Prop :=
  ∀ v, ¬ Y v → ∀ x y, (inherited G Y).adj x y →
    (marked G).adj v x → (marked G).adj v y → Covered c x y

def Deletions (G : Host) : Prop :=
  ∀ x, active G x → ∀ Y : Set67, ¬ Y x → Colourable (inherited G Y)

theorem deletions_of_span {G : Host} (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    Deletions G := by
  intro x hx Y no
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have small : order Q < supportSize G := count_lt
    (fun _ e => WitnessCore.support_sub_active w e) hx (fun e => no (s x e))
  exact (Nat.ne_of_lt small) (span Q w)

theorem high_out {G : Host} (k : K4Free G) (cap : Cap G) {v} (hv : highs G v) :
    outside G v := by
  intro h
  obtain ⟨_,w,s⟩ := WitnessCore.active_iff.mp h
  exact outside_high k cap w v hv s

theorem seven_cap {G : Host} (k : K4Free G) (cap : Cap G) {v} (hv : highs G v) :
    degree (marked G) v ≤ 7 := by
  have := degree_split G v
  have := degree_le k cap v
  unfold highs at hv
  omega

theorem ext_cap {G : Host} (k : K4Free G) (cap : Cap G) (v) :
    bareDegree G v + j G v ≤ 13 := by
  have := degree_split G v
  have := degree_le k cap v
  have h : j G v ≤ degree (marked G) v := count_mono fun _ e => e.2
  omega
end Erdos151.Order67.Selection32
