import ComponentLayers

namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Telescope any potential along the deletion series, including the
    final deletion. The potential need not be monotone. -/
theorem telescope (s : Series C q β G T z D P k p) (f : Finset (Fin n) → ℤ) :
    (∑ x ∈ P \ T.erase z, (f (D x) - f ((D x).erase x))) = f P - f (T.erase z) := by
  induction s with
  | stop hz _ _ eq =>
    rw [show T \ T.erase z = {z} by ext y; by_cases h : y = z <;> simp [h,hz.mem],
      sum_singleton,eq]
  | @step R l x b hx _ eq next ih =>
    have chosen : x ∈ R \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ chosen,show (R \ T.erase z).erase x = R.erase x \ T.erase z by
      ext; simp; tauto,ih,eq]
    omega

def stock (G : SimpleGraph (Fin n)) (U P : Finset (Fin n)) :=
  ∑ i ∈ U ∩ liveSet G P, extraAt G P i

def initialExcess (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  ∑ i ∈ U, (into (markedGraph G) (activeSet G) i - 8)

theorem layer_sub : layer G U P x ⊆ U :=
  fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1

theorem layer_on : layer G U P x ⊆ liveSet G P :=
  fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2

theorem layer_partition (Q : SimpleGraph (Fin n)) (U P : Finset (Fin n)) (x : Fin n)
    (f : Fin n → ℤ) :
    (∑ i ∈ layer Q U P x, f i) + (∑ i ∈ U ∩ liveSet Q (P.erase x), f i) =
      ∑ i ∈ U ∩ liveSet Q P, f i :=
  sum_sdiff (inter_subset_inter Subset.rfl (liveSet_subset (erase_subset ..)))

/-- Each surviving live row loses the trigger and the entire layer.
    Thus the drop covers the layer's remaining excess, delayed paid
    contacts and edges to later layers. -/
theorem stock_drop (sel : Live G P x) (off : x ∉ U) :
    let H := markedGraph G
    let K := layer G U P x
    let A := U ∩ liveSet G (P.erase x)
    (∑ i ∈ K, extraAt G P i) + into H A x + cutMass H K A ≤
      stock G U P - stock G U (P.erase x) := by
  intro H K A
  let J := liveSet G P \ liveSet G (P.erase x)
  have xj : x ∈ J := mem_sdiff.mpr ⟨mem_filter.mpr ⟨sel.mem,sel⟩,fun h =>
    (mem_erase.mp (mem_filter.mp h).1).1 rfl⟩
  have sub : K ⊆ J.erase x := by
    intro i hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    obtain ⟨iu,on⟩ := mem_inter.mp mem
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ iu),
      mem_sdiff.mpr ⟨on,fun live => out (mem_inter.mpr ⟨iu,live⟩)⟩⟩
  have row (i) : into H J i = extraAt G P i - extraAt G (P.erase x) i := by
    have h : into H J i + into H (liveSet G (P.erase x)) i = into H (liveSet G P) i :=
      sum_sdiff (liveSet_subset (erase_subset ..))
    unfold extraAt
    change into H J i = into H (liveSet G P) i - 8 - (into H (liveSet G (P.erase x)) i - 8)
    omega
  have le : cutMass H K A ≤ cutMass H (J.erase x) A :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => into_nonneg ..)
  have eq : cutMass H (J.erase x) A + into H A x = cutMass H A J := by
    rw [cross_comm H A J]
    exact sum_erase_add J (into H A) xj
  have paid : cutMass H A J = (∑ i ∈ A, extraAt G P i) - stock G U (P.erase x) := by
    simp only [cutMass,row,sum_sub_distrib]
    rfl
  have split : (∑ i ∈ K, extraAt G P i) + (∑ i ∈ A, extraAt G P i) = stock G U P :=
    layer_partition G U P x _
  omega

theorem earlier_loss (s : Series C q β G T z D univ k p) (u : Survivors G T z U) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let K x := layer G U (D x) x
    let A x := U ∩ liveSet G ((D x).erase x)
    (∑ x ∈ R, ∑ i ∈ K x, extraAt G (D x) i) +
      (∑ x ∈ R, into H (A x) x) + (∑ x ∈ R, cutMass H (K x) (A x)) ≤
      initialExcess G U := by
  intro H R K A
  have step (x) (hx : x ∈ R) := stock_drop (s.chosen hx).2
    (show x ∉ U from fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1)
  have total := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,telescope s] at total
  have top : stock G U univ = initialExcess G U := by
    simp only [stock,extraAt,root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]
    rfl
  have bot : stock G U (T.erase z) = 0 := by
    rw [stock,disjoint_iff_inter_eq_empty.mp
      (u.off.mono_right (liveSet_subset (erase_subset ..))),sum_empty]
  rw [top,bot,sub_zero] at total
  exact total

#print axioms telescope
#print axioms stock_drop
#print axioms earlier_loss
end
end Erdos151.Adaptive.Component
