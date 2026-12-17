import Order67G11EightClip
import Order67G11EightAccounting
import Order67G11TenRootBoost
import Order67G11TenRootGlobal

/-! A schedule can be switched on in the indicated ranges of the
deficit sum. All branches are statements about the original graph. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Extended (zTotal zTotal_eq TenAt)
open scoped Classical

def Ready (Z a c : Nat) (u : Bool) :=
  (a = 0 ∨ (a = 4 ∧ Z < 35) ∨ (a = 6 ∧ Z < 29)) ∧
  (c = 0 ∨ (c = 4 ∧ Z < 29) ∨ (c = 5 ∧ Z < 24) ∨ (c = 6 ∧ Z < 20)) ∧
  (u = true → Z < 23)

variable {G : SimpleGraph (Fin 67)} {a c : Nat} {u : Bool}

theorem Ready.bounds (ready : Ready (zTotal G) a c u)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) :
    (0 < a → TenAt G a 126) ∧ (0 < c → TenAt G c 128) := by
  rw [zTotal_eq] at ready
  constructor
  · intro pos
    rcases ready.1 with rfl|⟨rfl,z⟩|⟨rfl,z⟩
    · omega
    · exact (PureAnchor.Ten.menu 4 126 35 (Or.inl ⟨rfl,rfl,rfl⟩)
        G h4 limit hc).resolve_left z.not_ge
    · exact (PureAnchor.Ten.clip_or_short G h4 limit hc).resolve_left z.not_ge
  intro pos
  rcases ready.2.1 with rfl|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · omega
  · exact fun _ pure d t => PureAnchor.Ten.transfer_128 h4 limit hc pure d z t
  · exact (PureAnchor.Ten.boost_five G h4 limit hc).resolve_left z.not_ge
  · exact (PureAnchor.Ten.menu 6 128 20 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
      G h4 limit hc).resolve_left z.not_ge

#print axioms Ready.bounds
end Erdos151.Order67.G11.Eight
