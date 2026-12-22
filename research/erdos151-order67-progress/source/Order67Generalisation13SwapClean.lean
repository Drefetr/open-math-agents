import Order67Generalisation13SwapCensus

/-! A single spare unit in the contact bound leaves an anchor with a full exterior row. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}

def Clean (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) (a : Fin 67) : Prop :=
  load G v a=12 ∧ inner G v a=1 ∧ (fibre G v A a).card=1 ∧
  ∀ x∈outside G v, G.Adj a x → score G v A x≤2

theorem clean_anchor (rt : Root G v) (ba : Basis G v A)
    (pos : ∀ x∈outside G v, x∉A → 1≤ score G v A x)
    (ms : (missed G v A).card≤9)
    (small : ∀ a∈A, (fibre G v A a).card≤ inner G v a)
    (one : ∀ a∈A, (missed G v A).card≥8 →
      inner G v a≤(fibre G v A a).card+1 →
      ((missed G v A).card<9 → inner G v a=(fibre G v A a).card) →
      (fibre G v A a).card≤1) :
    (∀ a∈A, (fibre G v A a).card≤1) ∧
    (∃ a∈A, Clean G v A a) ∧
    ((missed G v A).card<9 → ∀ a∈A, Clean G v A a) := by
  classical
  let X := outside G v
  let E := ∑ x∈X,(score G v A x-2)
  let m := (missed G v A).card
  let f (a : Fin 67) := load G v a+(fibre G v A a).card
  have lo : 60+E≤ m+(∑ a∈A,f a) := census rt ba pos
  have bd (a) (ha : a∈A) : f a≤13 := by
    have := small a ha
    have := (rt.anchor_bounds ba ha).2
    unfold f
    omega
  have hi := sum_le_sum bd
  rw [sum_const,smul_eq_mul,ba.size] at hi
  change m≤9 at ms
  have mt : 8≤ m := by omega
  have row (a) (ha : a∈A) : 21+E≤ m+f a := by
    have z := sum_le_sum (s:=A.erase a) (fun x hx => bd x (mem_erase.mp hx).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha,ba.size] at z
    have h := sum_erase_add _ f ha
    omega
  have single (a) (ha : a∈A) : (fibre G v A a).card≤1 := by
    have z := row a ha
    have h := small a ha
    have h' := (rt.anchor_bounds ba ha).2
    unfold f at z
    apply one a ha mt (by omega)
    change m<9 → _
    omega
  have clean (a) (ha : a∈A) (hf : 13≤ f a)
      (hx : ∀ x∈X, G.Adj a x → score G v A x≤2) : Clean G v A a := by
    have h := single a ha
    obtain ⟨b,c⟩ := rt.anchor_bounds ba ha
    unfold f at hf
    exact ⟨by omega,by omega,by omega,hx⟩
  have each (x) (hx : x∈X) : score G v A x-2≤ E :=
    single_le_sum (f:=fun z => score G v A z-2) (fun _ _ => Nat.zero_le _) hx
  refine ⟨single,?_,?_⟩
  · by_cases he : E=0
    · have ex : ∃ a∈A, 13≤ f a := by
        by_contra! bad
        have u := sum_le_sum (s:=A) (fun a ha => Nat.le_of_lt_succ (bad a ha))
        rw [sum_const,smul_eq_mul,ba.size] at u
        omega
      obtain ⟨a,ha,hf⟩ := ex
      exact ⟨a,ha,clean a ha hf (fun x hx _ => by have := each x hx; omega)⟩
    · have ex : ∃ x∈X, 3≤ score G v A x := by
        by_contra! bad
        exact he (sum_eq_zero fun x hx => by have := bad x hx; omega)
      obtain ⟨x,hx,hg⟩ := ex
      have ax := each x hx
      have miss : ∃ a∈A, ¬G.Adj a x := by
        by_contra! all
        have h : hit G A x=4 := by rw [hit,filter_true_of_mem all,ba.size]
        unfold score at ax
        omega
      obtain ⟨a,ha,hax⟩ := miss
      refine ⟨a,ha,clean a ha (by have := row a ha; omega) ?_⟩
      intro y hy hay
      have ne : y≠x := fun e => hax (e ▸ hay)
      have sum := sum_erase_add X (fun z => score G v A z-2) hx
      have z := single_le_sum (s:=X.erase x) (f:=fun t => score G v A t-2)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hy⟩)
      change _ + _ = E at sum
      omega
  · change m<9 → _
    intro lt a ha
    exact clean a ha (by have := row a ha; omega) (fun x hx _ => by have := each x hx; omega)

#print axioms clean_anchor
end
end Erdos151.Order67.G13.Swap
