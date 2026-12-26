import RoutePrices

/-! Price all three losses simultaneously. The actual counts are fixed
before the prices are chosen, and the row supplement is paid only once. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card from Prefix19
noncomputable section

variable {n C q k l : ℕ} {β d p U : ℤ} {G : SimpleGraph (Fin n)}
  {P F : Finset (Fin n)} {R : ℕ → ℤ} {I : Finset (Fin n) → Prop}

/-- A terminal charge can use information about the actual final remainder. -/
def RouteLast (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (d : ℤ) : Prop :=
  ∀ P x, F = P.erase x → Live G P x →
    q ≤ (liveSet G P).card → β ≤ energy G P → StopRule C β G P x →
    16 + 4*d ≤ payAt G P x + 2*(energy G P-β)

theorem Pool.last (h4 : G.CliqueFree 4) (pool : Pool G F k U)
    (reserved : ReservedCut G q k (inactiveAt G) U d) :
    RouteLast C q β G F (min 6 d) := by
  intro P x he hx lo en rule
  subst F
  have r := Route.stop hx lo en rule
  exact reserved.last pool.active pool.size pool.load r.survive (r.outside pool.active) h4 hx en rule

theorem Pool.general_last (pool : Pool G F k U) (floor : LastFloor C q β G d) :
    RouteLast C q β G F d := by
  intro P x he hx lo en rule
  subst F
  exact floor P x ((Route.stop hx lo en rule).outside pool.active) hx lo en rule

def lossPremium (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (β u v w : ℤ) : ℤ :=
  ∑ y ∈ liveSet G P, supplement β (extraAt G univ y) u v w

private theorem premium_step (hx : Live G P x) (β u v w : ℤ) :
    lossPremium G (P.erase x) β u v w + supplement β (extraAt G univ x) u v w ≤
      lossPremium G P β u v w := by
  have mem : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : liveSet G (P.erase x) ⊆ (liveSet G P).erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hy).1).1,
      liveSet_subset (erase_subset x P) hy⟩
  unfold lossPremium
  rw [← sum_erase_add _ _ mem]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)) _

set_option maxHeartbeats 1200000 in
private theorem Route.joint_sum (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (last : RouteLast C q β G F d) (r : Route C q β G F P l p)
    (card : (univ \ P).card + l = k) (start : I P)
    (force : ∀ S i x b, Route C q β G F (S.erase x) i b →
      (univ \ S).card + (i+1) = k → I S → Live G S x →
      (∀ y ∈ liveSet G S, adaptiveScore C G S x ≤ adaptiveScore C G S y) →
      adaptiveScore C G S x ≤ -R (univ \ S).card ∧ I (S.erase x)) :
    ∃ a b t : ℕ, a+b+t ≤ l ∧
      q+l+11*a+12*b+(q-1)*t ≤ (liveSet G P).card ∧
      ∀ u v w : ℤ, 16 + 4*d + 2*((2*(C:ℤ)-8)*l +
        (∑ i ∈ range l, R ((univ \ P).card+i)) - (energy G P - β - 8*(l:ℤ)) -
        (u*a+v*b+w*t+lossPremium G P β u v w)) ≤ p := by
  induction r with
  | @stop P x hx lo en rule =>
    refine ⟨0,0,0,by decide,by simpa,?_⟩
    intro u v w
    have := last P x rfl hx lo en rule
    have : 0 ≤ lossPremium G P β u v w := sum_nonneg fun _ _ => le_max_left ..
    simp only [sum_range_zero,Nat.cast_zero,mul_zero]
    omega
  | @step F P l x p hx least next ih =>
    obtain ⟨hit,post⟩ := force P l x p next card start hx least
    obtain ⟨a,b,t,small,shrink,step⟩ := joint_step h4 sz fl hx
    obtain ⟨A,B,T,tot,sz',tail⟩ :=
      ih last (by rw [erase_card hx.mem]; omega) post force
    refine ⟨a+A,b+B,t+T,by omega,?_,?_⟩
    · rw [Nat.mul_add (q-1)]
      omega
    intro u v w
    specialize tail u v w
    have eq : 2*(2*(C:ℤ)-8+ R (univ \ P).card) ≤ payAt G P x + 4*extraAt G P x := by
      unfold adaptiveScore gapAt shortfall deficit extraAt at hit
      unfold payAt extraAt
      omega
    rw [erase_card hx.mem] at tail
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm 1] at tail
    push_cast
    linarith only [tail,eq,step u v w,premium_step hx β u v w]

/-- Uniform price criterion. A is the number of twelve-vertex losses,
B the larger split losses and T the whole losses charged at the witness floor. -/
def JointCover (G : SimpleGraph (Fin n)) (q : ℕ) (β : ℤ) (k : ℕ) (J : ℤ) : Prop :=
  ∀ A B T : ℕ, A+B+T ≤ k → q+k+11*A+12*B+(q-1)*T ≤ supportSize G →
    ∃ u v w : ℤ, u*A+v*B+w*T+lossPremium G univ β u v w ≤ J

theorem Route.payment (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (r : Route C q β G F univ k p) (scores : RouteScore C q β G F k R)
    (last : RouteLast C q β G F d)
    {discount : ℤ} (cover : JointCover G q β k discount) :
    16 + 4*d + 2*((2*(C:ℤ)-8)*k + (∑ i ∈ range k, R i) -
      (exc (J G)-β-8*(k:ℤ)) - discount) ≤ p := by
  obtain ⟨I,root,force⟩ := scores
  obtain ⟨a,b,t,count,room,price⟩ := r.joint_sum (R := R) h4 sz fl last (by simp) root force
  rw [root_live] at room
  obtain ⟨u,v,w,low⟩ := cover a b t count room
  specialize price u v w
  simp [energy_root] at price
  omega

#print axioms Pool.last
#print axioms Route.payment
end
end Erdos151.Adaptive
