import LayerCount

/-! Projection of the extinction ledger, retaining an integer layer
    count. The delayed term is chosen once, before all thresholds. -/
namespace Erdos151.Adaptive.Component
open Finset
open scoped Classical

/-- L may already include the denominator of a weighted assignment. -/
def projected (L F B S δ P : ℤ) (O : ℕ → ℤ) : Prop :=
  5*L ≤ B+S+δ+P ∧
  ∀ M : ℕ, F ≤ (M:ℤ)*L + O M + S + δ ∧
    F ≤ ((M:ℤ)-5)*L + O M + B + S + P + 2*δ

theorem projection_iff {L F B S δ P : ℤ} {O : ℕ → ℤ} (pos : 0 ≤ S) :
    projected L F B S δ P O ↔
      ∃ d : ℤ, 0 ≤ d ∧ d ≤ S ∧ 5*L + d ≤ B+S+δ+P ∧
        ∀ M : ℕ, F ≤ (M:ℤ)*L + O M + d + δ := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨min S (B+S+δ+P-5*L),by omega,by omega,by omega,?_⟩
    intro M
    obtain ⟨lo,joint⟩ := h M
    rw [sub_mul] at joint
    omega
  · rintro ⟨d,nn,le,hi,h⟩
    refine ⟨by omega,fun M => ?_⟩
    have := h M
    rw [sub_mul]
    omega

theorem layerCount_mono {n : ℕ} {G : SimpleGraph (Fin n)}
    {U V R : Finset (Fin n)} {D : Fin n → Finset (Fin n)} (sub : U ⊆ V) :
    layerCount G U R D ≤ layerCount G V R D := by
  apply card_le_card
  intro x hx
  obtain ⟨inside,y,on⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_sdiff.mp on
  obtain ⟨u,l⟩ := mem_inter.mp a
  exact mem_filter.mpr ⟨inside,y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub u,l⟩,
    fun h => b (mem_inter.mpr ⟨u,(mem_inter.mp h).2⟩)⟩⟩

#print axioms projection_iff
#print axioms layerCount_mono
end Erdos151.Adaptive.Component
