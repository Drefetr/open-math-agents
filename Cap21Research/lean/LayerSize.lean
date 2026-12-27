import LayerTrial

/-! A diagnostic beyond the projected prices. Every additional
    nonempty layer needs a distinct additional surviving vertex. -/
namespace Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)} {z : Fin n}
  {T U V : Finset (Fin n)} {D : Fin n → Finset (Fin n)}

theorem layer_size (s : Series C q β G T z D univ k p) (u : Survivors G T z U) :
    let L := layerCount G U (univ \ T.erase z) D
    L ≤ U.card ∧ (L = 0 ↔ U.card = 0) := by
  intro L
  let R := univ \ T.erase z
  let K x := layer G U (D x) x
  have total : (∑ x ∈ R, ((K x).card:ℤ)) = (U.card:ℤ) := by
    have h := layer_sum_general s u (fun _ => 1)
    rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)] at h
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  have count : (∑ x ∈ R, if (K x).Nonempty then (1:ℤ) else 0) = L := by
    rw [sum_boole]
    rfl
  have le : (L:ℤ) ≤ U.card := by
    rw [← count,← total]
    refine sum_le_sum fun x _ => ?_
    split
    · exact_mod_cast (card_pos.mpr (by assumption : (K x).Nonempty))
    · exact Int.natCast_nonneg _
  refine ⟨by omega,?_,fun _ => by omega⟩
  intro zero
  have empty : (R.filter fun x => (K x).Nonempty) = ∅ := card_eq_zero.mp zero
  have kill (x) (hx : x ∈ R) : K x = ∅ :=
    not_nonempty_iff_eq_empty.mp fun hit =>
      notMem_empty x (empty ▸ mem_filter.mpr ⟨hx,hit⟩)
  have : (U.card:ℤ) = 0 := by
    rw [← total]
    exact sum_eq_zero fun x hx => by rw [kill x hx,card_empty,Nat.cast_zero]
  omega

theorem layer_difference (s : Series C q β G T z D univ k p) (v : Survivors G T z V)
    (sub : U ⊆ V) :
    let R := univ \ T.erase z
    layerCount G V R D + U.card ≤ layerCount G U R D + V.card := by
  intro R
  let on (A : Finset (Fin n)) := R.filter fun x => (layer G A (D x) x).Nonempty
  have small : Survivors G T z (V \ U) :=
    ⟨sdiff_subset.trans v.sub,v.off.mono_left sdiff_subset⟩
  have cover : on V ⊆ on U ∪ on (V \ U) := by
    intro x hx
    obtain ⟨inside,y,hy⟩ := mem_filter.mp hx
    obtain ⟨present,gone⟩ := mem_sdiff.mp hy
    obtain ⟨yv,live⟩ := mem_inter.mp present
    have step (A : Finset (Fin n)) (ya : y ∈ A) : x ∈ on A :=
      mem_filter.mpr ⟨inside,y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨ya,live⟩,
        fun h => gone (mem_inter.mpr ⟨yv,(mem_inter.mp h).2⟩)⟩⟩
    by_cases h : y ∈ U
    · exact mem_union_left _ (step U h)
    · exact mem_union_right _ (step _ (mem_sdiff.mpr ⟨yv,h⟩))
  have le : (on V).card ≤ (on U).card + (on (V \ U)).card :=
    (card_le_card cover).trans (card_union_le ..)
  have bound : (on (V \ U)).card ≤ (V \ U).card := (layer_size s small).1
  rw [card_sdiff_of_subset sub] at bound
  have := card_le_card sub
  change (on V).card + U.card ≤ (on U).card + V.card
  omega

#print axioms layer_size
#print axioms layer_difference
end
end Erdos151.Adaptive.Component

namespace Erdos151.PriceCheck.Paired.Live.Layers
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

/-- Separate from the three projected inequalities. The two sizes
    are numerator masses, while the counts are integers. -/
def sizes (b : Branch) (D light broad : ℤ) : Prop :=
  (b.light:ℤ)*D ≤ light ∧ (b.broad:ℤ)*D ≤ broad ∧
  (b.light = 0 ↔ light = 0) ∧ (b.broad = 0 ↔ broad = 0) ∧
  (b.broad:ℤ)*D + light ≤ (b.light:ℤ)*D + broad

theorem size_record {M : Model} {G : SimpleGraph (Fin M.n)} {z : Fin M.n}
    {T : Finset (Fin M.n)} {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}
    (s : Series M.C M.q M.beta G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let mass := fun wide => ∑ y ∈ T.erase z ∩ activeSet G,
      Nine.selectedSize (pickRows wide) (cutRow G y) (degrees v y) (label G T z y)
    sizes (actual G T z D v) 1 (mass false) (mass true) := by
  intro v mass
  let W := chosen G T z v
  have rows (wide) : Survivors G T z (W wide) ∧ mass wide = ((W wide).card:ℤ) := by
    obtain ⟨u,eq,_⟩ := Nine.selected_rows (M:=M) (pickRows wide) (off wide) s good
    exact ⟨u,eq⟩
  have lo := layer_size s (rows false).1
  have hi := layer_size s (rows true).1
  have diff := layer_difference s (rows true).1 (nested (M:=M) s good)
  rw [(rows false).2,(rows true).2]
  simp only [sizes,actual,mul_one]
  dsimp only [W,v] at lo hi diff ⊢
  omega

#print axioms size_record
end Erdos151.PriceCheck.Paired.Live.Layers
