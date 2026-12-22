import Order67ThirteenHighTenExteriorActualMissTerra
import Order67ThirteenHighTenSevenNarrow

/-! Three thin rows and the grade-seven pivot charge the same actual terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem three_rows_pivot_excess {G : SimpleGraph (Fin 67)} {H P Q K T : Finset (Fin 67)}
    {u w : Fin 67} (hInd : G.IsIndepSet P) (hQP : Q⊆P) (hQ : Q.card=3)
    (hd : ∀ q∈Q,bareContacts G H q=3) (huP : u∈P) (huQ : u∉Q)
    (hOutside : P⊆univ \ T) (hK : K⊆T) (hInsert : H \ P=insert w K)
    (hKeep : 6≤bareContacts G T u) :
    7≤ElevenSlack.excess G T+(∑ q∈Q,if Bare G q w then 1 else 0) := by
  let f := fun q => bareContacts G T q-2
  let b := fun q => if Bare G q w then 1 else 0
  have hEach (q : Fin 67) (hq : q∈Q) : 1≤f q+b q := by
    have hh := eight_exterior_row_actual_miss hInd (hQP hq) hK hInsert
    change bareContacts G H q-2≤f q+b q at hh
    rw [hd q hq] at hh
    omega
  have hSum := sum_le_sum hEach
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at hSum
  rw [hQ] at hSum
  have hSub : Q⊆(univ \ T).erase u := by
    intro q hq
    exact mem_erase.mpr ⟨fun h => huQ (h ▸ hq),hOutside (hQP hq)⟩
  have hBound := sum_le_sum_of_subset_of_nonneg (f:=f) hSub (fun _ _ _ => Nat.zero_le _)
  have hMem : u∈univ \ T := hOutside huP
  have hSplit := sum_erase_add (univ \ T) f hMem
  change (∑ q∈(univ \ T).erase u,f q)+f u=ElevenSlack.excess G T at hSplit
  have hU : 4≤f u := by dsimp [f]; omega
  change 7≤ElevenSlack.excess G T+∑ q∈Q,b q
  omega

#print axioms three_rows_pivot_excess
end Erdos151.Order67.RankTenJoint
