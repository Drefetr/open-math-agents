import order67_lean.selection32.Counts

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

def Ordered (G : Host) (r : V → Nat) : Prop :=
  ∀ x y, highs G x → highs G y → r x = r y → x = y

def past (G : Host) (r : V → Nat) (n : Nat) : Set67 :=
  fun x => inactive G x ∨ (highs G x ∧ r x < n)

def earlier (G : Host) (r : V → Nat) (v : V) := link G (past G r (r v)) v

noncomputable def s (G : Host) (r : V → Nat) (v : V) := count (earlier G r v)
noncomputable def z (G : Host) (r : V → Nat) (c : Triple) (v : V) (i : Fin 3) :=
  count fun y => earlier G r v y ∧ c i v y = true

theorem past_out {G : Host} (k : K4Free G) (cap : Cap G) {r n x} (h : past G r n x) :
    outside G x := h.elim (fun a => a.1) (fun a => high_out k cap a.1)

end Erdos151.Order67.Selection32
