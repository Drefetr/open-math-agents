import Order67G11DoubleConditions

/-! Pay for missed contacts only at a pure ten root. Such a root is
outside the live set, so its rate is covered by the unflagged maximum. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open Erdos151.Order67.G11.Pure Band
open scoped Classical

variable {K : Nat} {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13) (A : Finset (Fin 67)) (L : Band.System)
    (C : Conditions G X K m) (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
include C hA

theorem at_ten (v : Fin 67) (hit : m v ≠ 0) :
    G.degree v = 10 ∧ bareDegree G v = 10 ∧ (paidRate G A L v).q.raw ≤ credit L := by
  obtain ⟨d,b⟩ := C.pure v hit
  have out : v ∉ A := by
    intro x
    have h := (hA v x).trans (card_le_card inter_subset_left)
    have part := original_partition G v
    omega
  have ht := highBareContacts_le G v
  refine ⟨d,b,?_⟩
  rw [paidRate,show flag A v = false by simp [flag,out],d,b]
  exact raw_le_maxPrice L (i:=highBareContacts G v) (n:=10) (by omega)

theorem correction (v : Fin 67)
    (fee : heavyFee L (bareDegree G v) ≤ (paidRate G A L v).q.raw) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let r := bareInto G (heavySet G) v
    let p := paidRate G A L v
    let ell := (rates K).raw d b t
    L.mu * Band.rawCorrection G X v + Int.ofNat r*(p.upperX-p.q.upperH) ≤
      p.q.raw*((rawSupply G X v : Int)-ell) + coverChange L p b t +
        Int.ofNat (credit L * (4 * m v)) - saving L p d b := by
  intro d b t r p ell
  have use := pay K L p d b t (m v) (rawSupply G X v) fee (C.raw v) (at_ten G X A L C hA v)
  have ch := changeAt_le L p b (heavy_count_le G v)
  have hv : v ∈ heavySet G ↔ 11 ≤ b := by simp [heavySet,b]
  simp only [Band.rawCorrection,changeAt,heavyFee,hv] at ch use ⊢
  by_cases h : 11 ≤ b <;>
    simp only [h,if_true,if_false,Int.ofNat_eq_natCast,Nat.cast_zero] at use ch ⊢ <;>
    dsimp only [ell,d,b,t,r] at use ch ⊢ <;>
    linarith only [use,ch]

#print axioms correction
end Erdos151.Order67.G11.Double
