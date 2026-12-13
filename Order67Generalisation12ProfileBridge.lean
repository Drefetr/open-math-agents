import Order67Generalisation12LinkLedger
import Order67Generalisation12CompactCheck

/-! A checked lookup at the same maximum retention size, with the joint edge correction. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph G12
open scoped Classical

theorem physical_link_profile {n : Nat} (G : SimpleGraph (Fin n)) (hn : 2≤n)
    (ht : G.CliqueFree 3) (hm : ∀ F : SimpleGraph (Fin n), G≤F → F.CliqueFree 3 → F≤G)
    (I : Finset (Fin n)) (ind : G.IsIndepSet I)
    (maxI : ∀ A : Finset (Fin n), G.IsIndepSet A → A.card≤I.card) :
    ∃ m₀ w₀, linkProfile n I.card=some (m₀,w₀) ∧ m₀≤G.edgeFinset.card ∧
      (G.induce ((univ \ I : Finset (Fin n)) : Set (Fin n))).edgeFinset.card + m₀ ≤ G.edgeFinset.card+w₀ := by
  classical
  obtain ⟨pos,small,dk,tail,lower⟩ := saturated_link_ledger G hn ht hm I ind maxI
  let k := I.card
  let δ := (n-2)/k+1
  let low := max ((n*δ+1)/2) (max (k*δ) (min ((3*n+1)/2) (n-1+(n-2-k)^2)))
  have eq : (n-1+(k-1))/k=δ := by
    rw [show n-1+(k-1)=n-2+k by dsimp [k]; omega,Nat.add_div_right _ (show 0<k from pos)]
  change (n-1+(k-1))/k≤k at dk
  rw [eq] at dk
  dsimp only [k] at eq
  rw [eq] at tail lower
  have lo : low≤G.edgeFinset.card := lower
  have cap := triangle_free_link_degrees G ht maxI
  have up := sum_le_sum (s:=univ) (f:=fun v => G.degree v) (g:=fun _ => k) (fun v _ => cap v)
  rw [G.sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at up
  have test : 2*low≤n*k := by omega
  refine ⟨low,low-k*δ,?_,lo,?_⟩
  · unfold linkProfile
    rw [if_neg (by omega : n≠0),if_pos ⟨pos,small⟩]
    exact if_pos ⟨dk,test⟩
  · dsimp only [k] at *
    omega

theorem monotone_joint_link_term {m w low tail : Nat} {a c : Int}
    (h : low ≤ m) (hw : w+low ≤ m+tail) (ha : 0≤a) (hac : a ≤ c) :
    a*(w:Int)-c*(m:Int) ≤ a*(tail:Int)-c*(low:Int) := by
  have h1 : (w:Int)+low≤(m:Int)+tail := by exact_mod_cast hw
  have h2 : (low:Int) ≤ m := by exact_mod_cast h
  nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left h1 ha]

#print axioms physical_link_profile
#print axioms monotone_joint_link_term
end Erdos151.Order67.LinkBounds
