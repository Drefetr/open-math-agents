import NestedLink

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {P T : Finset (Fin n)}

def deficitOn (G : SimpleGraph (Fin n)) (P R : Finset (Fin n)) :=
  40*(R.card:ℤ)-loadOn G P R

theorem all_width (h4 : G.CliqueFree 4) (cap : graphCap G 21) (y) :
    weighted G univ y + into (markedGraph G) univ y ≤ 42 := by
  have deg := graphDegree_le_of_cap h4 cap y
  have parts := degree_partition G y
  unfold weighted
  rw [into_card (bare G) univ,into_card (markedGraph G) univ]
  change 2*(graphDegree (bare G) y : Int) + graphDegree (markedGraph G) y +
    graphDegree (markedGraph G) y ≤ 42
  omega

theorem marked_loss (h4 : G.CliqueFree 4) (cap : graphCap G 21) (y) :
    weighted G P y + into (markedGraph G) (activeSet G) y +
      into (markedGraph G) (activeSet G \ P) y ≤ 42 := by
  have full := all_width h4 cap y
  have sub := into_mono (bare G) (subset_univ P) y
  have d := into_mono (markedGraph G) (subset_univ (activeSet G)) y
  have e := into_mono (markedGraph G)
    (show activeSet G \ P ⊆ univ \ P by exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) y
  have c := partition_in (markedGraph G) (subset_univ P) y
  unfold weighted at *
  omega

theorem charge_active (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    mass (markedGraph G) (activeSet G) - mass (markedGraph G) (activeSet G \ P) ≤
      deficitOn G P (P ∩ activeSet G) + 2*((P ∩ activeSet G).card:ℤ) := by
  let U := activeSet G \ P
  let K := P ∩ activeSet G
  let F := markedGraph G
  have sub : U ⊆ activeSet G := sdiff_subset
  have eq : activeSet G \ U = K := by ext; simp [K,U]; tauto
  have p := sum_sdiff sub (f:=into F (activeSet G))
  rw [eq] at p
  have q : (∑ x ∈ U, into F (activeSet G) x) =
      mass F U + (∑ x ∈ K, into F U x) := by
    rw [transfer F K U]
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h := partition_in F sub x
    rwa [eq] at h
  rw [q] at p
  have a := sum_le_sum (s:=K) (fun y _ => marked_loss (P:=P) h4 cap y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at a
  change (∑ y ∈ activeSet G, into F (activeSet G) y) - mass F U ≤
    40*(K.card:ℤ) - (∑ y ∈ K, weighted G P y) + 2*K.card
  dsimp only [F,U] at *
  omega

theorem active_cost (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (xa : x ∈ activeSet G) (sub : T ⊆ link G x) :
    let j := ((cutRow G x).q:ℤ)-T.card
    6*(supportSize G:ℤ)+exc (J G)+2+2*(cutRow G x).a - 2*(j*j/4) ≤
      deficitOn G (kept G x T) (kept G x T ∩ activeSet G) := by
  have total : exc (J G) = mass (markedGraph G) (activeSet G) - 8*(supportSize G:ℤ) := by
    rw [← energy_root,energy_sum,root_live,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold mass
    rw [mul_comm (8:ℤ)]
    rfl
  have p := removed_link h4 xa sub
  have h := charge_active (P:=kept G x T) h4 cap
  rw [restrict_edge_mass _ (activeSet G \ kept G x T)] at h p
  have len := active_size sub xa
  dsimp only at *
  rw [mul_assoc 2] at p
  omega

#print axioms active_cost
end
end Erdos151.Cap21.Nested
