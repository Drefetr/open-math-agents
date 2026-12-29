import Negative71
import R6Contracts

/-! The assembly interface uses the order tip, hub, tip. Retain the
stronger standalone properties on exactly the graph passed to 72. -/
namespace Price58.R6.Negative

theorem contract (amp : Contracts.FibreAmplification) :
    ∃ S : Contracts.NegativeSender, Sender S.H S.y S.x S.z := by
  obtain ⟨U,fin,dec,G,v,x,y,h⟩ := of_amplification amp
  let S : Contracts.NegativeSender :=
    { X := U
      fin := fin
      dec := dec
      H := G
      four := h.four
      x := x
      y := v
      z := y
      xy := G.symm h.leftEdge
      yz := h.rightEdge
      tips := h.gap
      start := h.signable
      forces := fun c sym good eq => h.forces c sym good ((sym v x).trans eq) }
  exact ⟨S,h⟩

theorem makeNegative : Contracts.MakeNegative := by
  intro amp
  obtain ⟨S,_⟩ := contract amp
  exact ⟨S⟩

/-- The shared sender and the stronger certificate require no input. -/
theorem realised : ∃ S : Contracts.NegativeSender, Sender S.H S.y S.x S.z :=
  contract amplify

end Price58.R6.Negative
