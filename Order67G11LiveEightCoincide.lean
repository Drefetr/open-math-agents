import Order67G11LiveEightDense

/-! When the excess is below sixteen, a proper nonempty family of
surviving critical supports cannot remain after losing a live vertex. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R S : Finset (Fin n)}
namespace LiveEight

variable (eight : ∀ Q, Critical G Q →
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card)
include eight

theorem proper (sub : S ⊆ R) (lost : (live G R \ live G S).Nonempty) :
    liveExcess G S + 8 ≤ liveExcess G R := by
  obtain ⟨x,hx⟩ := lost
  obtain ⟨Q,crit,hR,av⟩ := mem_live.mp (mem_sdiff.mp hx).1
  have loss := exact_loss (G:=G) sub
  by_cases all : active Q ⊆ live G R \ live G S
  · have paid : 8 ≤ removed G R S := supports eight crit all sdiff_subset
    omega
  have cross := partial_cut crit hR ⟨x,hx,av⟩ all
  omega

theorem coincide (small : liveExcess G R < 16) {Q} (crit : Critical G Q)
    (sub : active Q ⊆ R) : active Q = live G R := by
  apply Subset.antisymm (crit.live sub)
  intro x hx
  by_contra out
  have low := minimum eight (show (live G (active Q)).Nonempty from by
    obtain ⟨y,hy,_⟩ := crit.large
    exact ⟨y,crit.live Subset.rfl hy⟩)
  have := proper eight sub ⟨x,mem_sdiff.mpr ⟨hx,fun a => out (live_subset _ _ a)⟩⟩
  omega

theorem density (bound : ∀ Q, Critical G Q →
    (∀ v ∈ active Q, Q.degree v ≤ 40) →
    398 * (active Q).card ≤ 48 * (2 * Q.edgeFinset.card)) (R : Finset (Fin n)) :
    14 * (live G R).card ≤ 48 * liveExcess G R ∨ 16 ≤ liveExcess G R := by
  by_cases small : liveExcess G R < 16
  · left
    rcases (live G R).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    obtain ⟨Q,crit,sub,_⟩ := mem_live.mp hx
    have eq := coincide eight small crit sub
    have le := crit.degree_inside (crit.live sub)
    have deg (v) (hv : v ∈ active Q) : Q.degree v ≤ 40 := by
      have up : insideMarked G (live G R) v - 8 ≤ liveExcess G R :=
        single_le_sum (f:=fun y => insideMarked G (live G R) y - 8) (fun _ _ => Nat.zero_le _)
          (crit.live sub hv)
      have := le v
      omega
    have high := bound Q crit deg
    have sum := sum_le_sum (s := active Q) (fun v _ => le v)
    rw [sum_degree_active,eq,←liveExcess_add] at sum
    rw [eq] at high
    omega
  · exact .inr (le_of_not_gt small)

#print axioms coincide
#print axioms density
end LiveEight
end Erdos151.Order67.G11Core
