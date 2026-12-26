import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy lost on deleting a small part of the live set

The graph argument works on any K₄-free graph. For the walk, take the ambient
marked graph and the nested sets of live vertices before and after erasure.
The integer degree sum agrees definitionally with PaidDeletion.into.
The expression for energy is the right hand side of PaidDeletion.energy_sum.
-/

namespace Erdos151.Cap18

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B S : Finset (Fin n)} {x : Fin n}

def into (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) : ℤ :=
  ∑ y ∈ S, if G.Adj x y then (1 : ℤ) else 0

def energy (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℤ :=
  ∑ x ∈ S, (into G S x - 8)

def mass (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℤ :=
  ∑ x ∈ S, into G S x

theorem into_card (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    into G S x = ((S.filter (G.Adj x)).card : ℤ) := by
  unfold into
  rw [sum_boole]

private theorem transpose (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, into G B x) = ∑ y ∈ B, into G A y := by
  unfold into
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [G.adj_comm y x]

/-- The loss of ordered edges is twice the old degree sum on the lost
vertices, less the ordered edges internal to those vertices. -/
theorem mass_drop (G : SimpleGraph (Fin n)) (sub : A ⊆ B) :
    mass G B - mass G A =
      2 * (∑ y ∈ B \ A, into G B y) - mass G (B \ A) := by
  have row (y : Fin n) : into G (B \ A) y + into G A y = into G B y :=
    sum_sdiff sub
  have lt := sum_congr (s₁ := B \ A) rfl fun y _ => row y
  have rt := sum_congr (s₁ := A) rfl fun y _ => row y
  rw [sum_add_distrib, transpose G _ A] at lt
  rw [sum_add_distrib] at rt
  have total := sum_sdiff (f := fun x => into G B x) sub
  unfold mass
  rw [← total, ← lt, ← rt]
  ring

private theorem clique_mass (cl : G.IsClique S) :
    mass G S = (S.card : ℤ) * (S.card - (1 : ℤ)) := by
  have row (y : Fin n) (hy : y ∈ S) : into G S y = (S.card : ℤ) - 1 := by
    have eq : S.filter (G.Adj y) = S.erase y := by
      ext z
      rw [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩, fun h => ⟨h.2,cl hy h.2 (Ne.symm h.1)⟩⟩
    rw [into_card, eq, card_erase_of_mem hy]
    have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
    omega
  unfold mass
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]

/-- Every vertex of the ambient subset misses a vertex of a maximum clique,
including itself when it lies in the clique. -/
private theorem choose_clique (G : SimpleGraph (Fin n)) (ne : S.Nonempty) :
    ∃ C ⊆ S, C.Nonempty ∧ G.IsClique C ∧
      (∑ x ∈ C, into G S x) ≤ (S.card : ℤ) * (C.card - (1 : ℤ)) := by
  let F := S.powerset.filter fun (C : Finset (Fin n)) => G.IsClique C
  have good (C : Finset (Fin n)) : C ∈ F ↔ C ⊆ S ∧ G.IsClique C := by
    unfold F
    rw [mem_filter, mem_powerset]
  obtain ⟨y,hy⟩ := ne
  have single : {y} ∈ F := (good _).mpr ⟨singleton_subset_iff.mpr hy, by simp⟩
  obtain ⟨C,ok,best⟩ := exists_max_image F card ⟨_,single⟩
  obtain ⟨sub,cl⟩ := (good C).mp ok
  have pos := best _ single
  rw [card_singleton] at pos
  refine ⟨C,sub,card_pos.mp pos,cl,?_⟩
  have row (v : Fin n) (hv : v ∈ S) : into G C v ≤ (C.card : ℤ) - 1 := by
    have missing : ¬ C ⊆ C.filter (G.Adj v) := by
      intro all
      have links (u : Fin n) (hu : u ∈ C) : G.Adj v u := (mem_filter.mp (all hu)).2
      have off : v ∉ C := fun h => G.irrefl (links v h)
      have larger : insert v C ∈ F := by
        apply (good _).mpr
        refine ⟨insert_subset hv sub,?_⟩
        rw [coe_insert]
        exact cl.insert fun u hu _ => links u hu
      have := best _ larger
      rw [card_insert_of_notMem off] at this
      omega
    have := card_lt_card (show C.filter (G.Adj v) ⊂ C from ⟨filter_subset _ _,missing⟩)
    rw [into_card]
    omega
  rw [transpose]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum row

/-- Turán's K₄-free bound, stated on ordered edge mass. The induction removes
a maximum clique and keeps the full quadratic inequality in integers. -/
theorem turan_mass (free : G.CliqueFree 4) (S : Finset (Fin n)) :
    3 * mass G S ≤ 2 * (S.card : ℤ)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,mass]
    obtain ⟨C,sub,pos,cl,bound⟩ := choose_clique G h
    have sz : C.card ≤ 3 := by
      by_contra hi
      exact (SimpleGraph.CliqueFree.mono (show 4 ≤ C.card by omega) free) C ⟨cl,rfl⟩
    have tail := ih _ (sdiff_ssubset sub pos)
    have le := card_le_card sub
    have count : ((S \ C).card : ℤ) = (S.card : ℤ) - C.card := by
      rw [card_sdiff_of_subset sub]
      omega
    rw [count] at tail
    have delta := mass_drop G (show S \ C ⊆ S from sdiff_subset)
    rw [Finset.sdiff_sdiff_eq_self sub, clique_mass cl] at delta
    have spare := mul_nonneg (show 0 ≤ 3 - (C.card : ℤ) by omega)
      (show 0 ≤ 2 * (S.card : ℤ) - C.card by omega)
    linarith only [delta,tail,bound,spare]

/-- The exact loss formula for the integer excess. -/
theorem energy_drop_identity (G : SimpleGraph (Fin n)) (sub : A ⊆ B) :
    energy G B - energy G A =
      8 * ((B \ A).card : ℤ) + 2 * (∑ y ∈ B \ A, (into G B y - 8)) -
        mass G (B \ A) := by
  have total := mass_drop G sub
  have := card_sdiff_add_card_eq_card sub
  unfold mass at total
  simp only [energy,mass,sum_sub_distrib,sum_const,nsmul_eq_mul]
  omega

/-- If 1 through 11 vertices cease to be live, the drop pays the base eight
and *two* copies of the chosen vertex's excess. Only the old degrees of
vertices that cease to be live need to be bounded below. -/
theorem energy_drop_small (free : G.CliqueFree 4) (sub : A ⊆ B)
    (lost : x ∈ B \ A) (size : (B \ A).card ≤ 11)
    (lo : ∀ y ∈ B \ A, 8 ≤ into G B y) :
    8 + 2 * (into G B x - 8) ≤ energy G B - energy G A := by
  have pos := card_pos.mpr (show (B \ A).Nonempty from ⟨_,lost⟩)
  have spare := mul_nonneg (show 0 ≤ ((B \ A).card : ℤ) - 1 by omega)
    (show 0 ≤ 11 - ((B \ A).card : ℤ) by omega)
  have gap : 3 * mass G (B \ A) ≤ 24 * ((B \ A).card : ℤ) - 22 := by
    linarith only [spare,turan_mass free (B \ A)]
  have keep := single_le_sum (f := fun y => into G B y - 8)
    (fun y hy => sub_nonneg.mpr (lo y hy)) lost
  rw [energy_drop_identity G sub]
  omega

#print axioms turan_mass
#print axioms energy_drop_small

end
end Erdos151.Cap18
