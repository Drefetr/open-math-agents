import GeneralCap14Endpoint

/-!
Why noncolourability matters for the *scalar* question.

For a colourable host at the literal cap, the comparison graph has
so many edges that the proposed upper bound on inactive degree excess
goes the other way. This implication supplies no example of such a host.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A good colouring can be restricted to any vertex subset.
The host upper bound on every safe set is unchanged. -/
theorem edges_of_good (cap : graphCap G 14) (good : Colourable G)
    {m : Nat} (lo : 80 ≤ m) (hi : m ≤ 89) (mn : m ≤ n) :
    (edgeLine m).1 ≤ G.edgeFinset.card := by
  obtain ⟨P,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show m ≤ (univ : Finset (Fin n)).card by simpa using mn)
  obtain ⟨c,sym,both⟩ := good
  have rest : GoodColouring (restrict (markedGraph G) P) c :=
    ⟨sym,fun x y z xy yz zx => both x y z xy.1 yz.1 zx.1⟩
  have sub : side (untrimmed rest) false ≤ G :=
    fun _ _ e => e.1.elim (fun b => b.1) (fun t => t.1.1)
  have lower := side_lower cap sz lo hi (untrimmed rest) false
  exact (Int.ofNat_le.mp lower).trans (card_le_card (edgeFinset_mono sub))

private theorem starting_line {m : Nat} (lo : 85 ≤ m) (hi : m ≤ 88) :
    551 ≤ (edgeLine m).1 := by
  interval_cases m <;> decide +kernel

theorem colourable_scalar_fails (lo : 85 ≤ n) (hi : n ≤ 97)
    (h4 : G.CliqueFree 4) (cap : graphCap G 14) (good : Colourable G) :
    (((n+1)*(n-27) : Nat) : Int) < 28*X14 G + 18*D14 G := by
  have large : n ≤ 88 := by
    by_contra! bigger
    have many := edges_of_good cap good (m := 89) (by decide) le_rfl bigger
    have value : (edgeLine 89).1 = 890 := by decide +kernel
    rw [value] at many
    have lim := sum_le_sum (s := univ) fun v _ => degree_cap h4 cap v
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at lim
    omega
  have many := (starting_line lo large).trans (edges_of_good cap good (by omega)
    (by omega) le_rfl)
  have off (v) : ¬active G v := by
    rintro ⟨Q,w,_⟩
    obtain ⟨c,sym,col⟩ := good
    exact w.2.1 ⟨c,sym,fun x y z a b d => col x y z (w.1 a) (w.1 b) (w.1 d)⟩
  have none : activeSet G = ∅ := eq_empty_of_forall_notMem fun v h => off v (mem_activeSet.mp h)
  have zero : D14 G = 0 := by
    change 6*((activeSet G).card : Int) - B G = 0
    simp [B,none]
  have row (v : Fin n) :
      (G.degree v : Int) ≤ 10 + if active G v then 0 else max 0 ((G.degree v : Int)-10) := by
    rw [if_neg (off v)]
    omega
  have total := sum_le_sum (s := univ) fun v _ => row v
  rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have target := Nat.mul_le_mul (show n+1 ≤ 89 by omega) (show n-27 ≤ 61 by omega)
  unfold X14
  omega

end Erdos151.GeneralLower.PaidDeletion.DirectBand
