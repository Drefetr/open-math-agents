import Audit69
import Return

namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.DegreeThree (Independent)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Direct (Enumeration)

structure Sites (I S : Type) where
  net : Graph S
  owner : S → Option I
  free : ∀ s t u, ¬ Triangle net s t u
  mates : ∀ s t i, owner s = some i → owner t = some i → ¬ net.adj s t

variable {I S : Type}

def used (F : Sites I S) (B : S → Prop) (i : I) : Prop :=
  ∃ s, B s ∧ F.owner s = some i

structure Profile (F : Sites I S) (e : Enumeration I) (f : Enumeration S)
    (h g : Nat) : Prop where
  size : f.card allV = e.card allV + g
  copies : ∀ i, f.card (fun s => F.owner s = some i) = h + 1
  bound : ∀ B, Independent F.net.adj B → f.card B ≤ e.card (used F B) + h

end Erdos151.Restore109
