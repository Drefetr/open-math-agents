import Order67G11FuelSix
import Order67G11TriplePay

/-! A uniform saving for all low degree-thirteen roots. The numerical
schedule may take only a subset of these payments. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

def activeGain (p : Band.Rate) (rho : Nat) :=
  min (p.q.raw + p.q.clipped - rho) (min (6*p.q.raw) (6*rho))

def difference (p : Band.Rate) (rho : Nat) :=
  activeGain p rho - gainAt p.q.raw p.q.clipped rho

theorem low_paid (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (v : Fin 67)
    (b : bareDegree G v ≤ 5) (d : G.degree v = 13)
    (p : Band.Rate) (rho : Nat) (fee : rho ≤ p.q.raw + p.q.clipped) :
    difference p rho ≤ lowReserve G X p rho v := by
  let ell := strongContactFloorAt 67 13 (G.degree v) (bareDegree G v)
  have e : ell = 186 := by
    unfold ell
    rw [d]
    exact (show ∀ i : Fin 6, strongContactFloorAt 67 13 13 i.val = 186 by decide +kernel)
      ⟨bareDegree G v,by omega⟩
  have ok := covers_low G X h4 cap hc v
  have pick : ell + 6 ≤ rawSupply G X v ∨
      (ell+1 ≤ rawSupply G X v ∧ ell + lowSlack G v + debit G v + 1 ≤ clipped G X v) ∨
      6 ≤ outgoing G v := by
    by_cases large : ell + 6 ≤ rawSupply G X v
    · exact .inl large
    by_cases low : ell + 1 ≤ rawSupply G X v
    · by_cases enough : ell + lowSlack G v + debit G v + 1 ≤ clipped G X v
      · exact .inr (.inl ⟨low,enough⟩)
      exact .inr (.inr (Repair.active_six G X h4 cap hc v b d (by omega) (by omega)))
    right; right
    rw [outgoing,if_pos (by omega)]
    exact Repair.reverse_six G X h4 cap v d (by omega)
  have paid := pay_low_k 6 p.q.raw p.q.clipped rho (rawSupply G X v)
    (clipped G X v) ell (debit G v) (lowSlack G v) (incoming G v) (outgoing G v)
    (activeGain p rho) ok.raw ok.clip (fun _ => fee) le_rfl (fun _ => pick)
  have old : gain p rho (G.degree v) (bareDegree G v) = gainAt p.q.raw p.q.clipped rho :=
    if_pos ⟨d,by omega⟩
  unfold lowReserve difference
  dsimp only
  rw [if_neg (by omega : ¬ 9 ≤ bareDegree G v),old]
  simp only [Int.ofNat_eq_natCast,ell] at paid ⊢
  omega

#print axioms low_paid
end Erdos151.Order67.G11.Triple
