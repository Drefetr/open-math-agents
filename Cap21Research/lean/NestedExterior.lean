import NestedActive

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {T P I : Finset (Fin n)}

theorem exterior_degree (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (out : I ⊆ (activeSet G)ᶜ) {y} (hy : y ∈ activeSet G) :
    weighted G I y ≤ 26 := by
  have a := (validRow179 h4 cap y).2.2.2.2 ((row_live179 G y).mpr (by rwa [root_live]))
  change 8 ≤ degTo (markedGraph G) (activeSet G) y at a
  have b := degTo_compl G (activeSet G) y
  have c := degree_cap h4 cap y
  rw [degTo_univ,degTo_partition G (activeSet G)] at b
  have d : degTo G I y ≤ degTo G (activeSet G)ᶜ y :=
    card_le_card (filter_subset_filter _ out)
  rw [degTo_partition] at d
  rw [weighted,into_card,into_card]
  change 2*((bareInto G I y):ℤ) + degTo (markedGraph G) I y ≤ 26
  omega

theorem load_symm (G : SimpleGraph (Fin n)) (P I : Finset (Fin n)) :
    loadOn G P I = loadOn G I P := by
  simp only [loadOn,weighted,sum_add_distrib,← mul_sum]
  rw [transfer (bare G) I P,transfer (markedGraph G) I P]

theorem pay_paths {F H : SimpleGraph (Fin n)} (incl : F ≤ G) :
    ((∑ y ∈ I, paths F H x y):ℤ) ≤ ∑ z ∈ G.neighborFinset x, into H I z := by
  rw [← Nat.cast_sum, paths_from, Nat.cast_sum]
  have sub : F.neighborFinset x ⊆ G.neighborFinset x :=
    fun z hz => (mem_neighborFinset _ _ _).mpr (incl ((mem_neighborFinset _ _ _).mp hz))
  simp only [into_card,degTo]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem path_cost (h4 : G.CliqueFree 4) (cap : graphCap G 21) (sub : T ⊆ link G x)
    (outside : I ⊆ (activeSet G)ᶜ) :
    ((∑ y ∈ I, budget G x y) : ℤ) ≤ loadOn G (univ \ kept G x T) I + 26*T.card := by
  have inside := pay_paths (I:=I) (x:=x) (H:=bare G) (le_refl G)
  have mark := pay_paths (I:=I) (x:=x) (G:=G) (F:=markedGraph G)
    (H:=markedGraph G) (fun _ _ h => h.1)
  have low : ((∑ y ∈ I, budget G x y) : ℤ) ≤ ∑ z ∈ G.neighborFinset x, weighted G I z := by
    simp only [budget,weighted,sum_add_distrib,← mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have incl : T ⊆ G.neighborFinset x := fun _ h => (mem_neighborFinset _ _ _).mpr (link_near _ (sub h))
  have other : G.neighborFinset x \ T ⊆ univ \ kept G x T := by
    intro z hz
    obtain ⟨h,nt⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_outer.mp ((mem_union.mp e).resolve_right nt)).2.2
      ((mem_neighborFinset _ _ _).mp h)⟩
  rw [← sum_sdiff incl] at low
  have first := sum_le_sum (s:=T) (fun z hz => exterior_degree h4 cap outside (mem_filter.mp (sub hz)).1)
  rw [sum_const,nsmul_eq_mul] at first
  have rest := Finset.sum_le_sum_of_subset_of_nonneg (f:=weighted G I) other (fun z _ _ => by
    have := into_nonneg (bare G) I z
    have := into_nonneg (markedGraph G) I z
    unfold weighted
    omega)
  rw [load_symm,loadOn]
  omega

def exterior (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) := P \ activeSet G

theorem outside_cost (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (sub : T ⊆ link G x) :
    let I := exterior G (kept G x T)
    ((2:ℤ)*I.card-26*T.card-bill21 (cutRow G x).d (cutRow G x).b) ≤
      deficitOn G (kept G x T) I := by
  let P := kept G x T
  let I := exterior G P
  have out : I ⊆ (activeSet G)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have yi (y) (hy : y ∈ I) : y ∈ coverOutsiders G x := by
    have ht : y ∉ T := fun h => (mem_sdiff.mp hy).2 (mem_filter.mp (sub h)).1
    have z := mem_outer.mp ((mem_union.mp (mem_sdiff.mp hy).1).resolve_right ht)
    exact mem_coverOutsiders.mpr ⟨z.2.1.symm,z.2.2⟩
  have repair := directional_repair_of covers21 h4 cap I x
  rw [inter_eq_right.mpr (show I ⊆ coverOutsiders G x from fun _ h => yi _ h)] at repair
  have path := path_cost h4 cap sub out
  have pay := inactive_outgoing G x I
  have b (y) (_ : y ∈ I) : weighted G P y + weighted G (univ \ P) y ≤ 42 := by
    have h := all_width h4 cap y
    have w := into_nonneg (markedGraph G) univ y
    have u := partition_in (markedGraph G) (subset_univ P) y
    have v := partition_in (bare G) (subset_univ P) y
    unfold weighted at *
    omega
  have bound := sum_le_sum b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at bound
  change loadOn G P I + loadOn G (univ \ P) I ≤ _ at bound
  rw [row_degree,show (cutRow G x).b = bareDegree G x from rfl]
  change 2*(I.card:ℤ)-26*T.card-bill21 (G.degree x) (bareDegree G x) ≤ 40*(I.card:ℤ)-loadOn G P I
  change _ ≤ loadOn G (univ \ P) I + _ at path
  rw [← Nat.cast_sum] at path
  omega

#print axioms outside_cost
end
end Erdos151.Cap21.Nested
