import Order67ThirteenHighTenGrade25ColumnsVerifiedTerra

/-! Arithmetic entry point for the checked four-column certificate. -/
namespace Erdos151.Order67.RankTenJoint.Grade25Columns

theorem four_columns_impossible {n c0 c1 c2 c f0 f1 f2 s : Nat}
    (hn : n=1 ∨ n=2) (hc0 : c0<9) (hc1 : c1<9) (hc2 : c2<9) (hc : c<9)
    (hf0 : f0<2) (hf1 : f1<2) (hf2 : f2<2) (hs : s<4)
    (hTotal : c0+c1+c2+c ≤ 8+n)
    (hEx : (c0-2)+(c1-2)+(c2-2)+(c-2)≤4)
    (hg0 : grade s 0≤7+c0+f0) (hg1 : grade s 1≤7+c1+f1) (hg2 : grade s 2≤7+c2+f2)
    (ho0 : grade s 0=10 → 19≤3*c0+5*f0)
    (ho1 : grade s 1=10 → 19≤3*c1+5*f1)
    (ho2 : grade s 2=10 → 19≤3*c2+5*f2)
    (hn0 : grade s 0=9 → c0≠2 ∨ f0≠0)
    (hn1 : grade s 1=9 → c1≠2 ∨ f1≠0)
    (hn2 : grade s 2=9 → c2≠2 ∨ f2≠0)
    (hCross1 : c+4*tens s+nines s≤c0+c1+c2+c)
    (hCross2 : c+5*tens s+2*nines s+eights s≤c0+c1+c2+c+(f0+f1+f2))
    (hCharge : 28+max (if f0+f1+f2=3 then n else 0) (n-c)≤24+2*tens s+nines s) : False := by
  have hFalse := column_witness_false hn hc0 hc1 hc2 hc hf0 hf1 hf2 hs
  have hTrue : columnWitness n c0 c1 c2 c f0 f1 f2 s=true := by
    simp only [columnWitness,decide_eq_true_eq]
    exact ⟨hTotal,hEx,hg0,hg1,hg2,ho0,ho1,ho2,hn0,hn1,hn2,hCross1,hCross2,hCharge⟩
  rw [hTrue] at hFalse
  contradiction

#print axioms four_columns_impossible
end Erdos151.Order67.RankTenJoint.Grade25Columns
