import Order67ThirteenHighTenPureNineRow

/-! Private replacements of a bare (9,6) row preserve all its old high anchors. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {I T H : Finset (Fin 67)} {a x : Fin 67}

theorem independent_two_vertices {u v : Fin 67} (hNo : ¬ G.Adj u v) :
    G.IsIndepSet (↑({u,v} : Finset (Fin 67)) : Set (Fin 67)) := by
  intro y hy z hz hne hAdj
  change y ∈ ({u,v} : Finset (Fin 67)) at hy
  change z ∈ ({u,v} : Finset (Fin 67)) at hz
  simp only [mem_insert,mem_singleton] at hy hz
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact hne rfl
  · exact hNo hAdj
  · exact hNo hAdj.symm
  · exact hne rfl

theorem independent_private_replacement (hI : G.IsIndepSet I) (hT : G.IsIndepSet T)
    (hPriv : ∀ y ∈ T, OrdinaryPrivateAt G I a y) :
    G.IsIndepSet (↑(I.erase a ∪ T : Finset (Fin 67)) : Set (Fin 67)) ∧ Disjoint (I.erase a) T := by
  have hd : Disjoint (I.erase a) T := Finset.disjoint_left.mpr (fun y hy hz =>
    (hPriv y hz).1 (mem_erase.mp hy).2)
  refine ⟨?_,hd⟩
  intro u hu v hv hne huv
  change u ∈ (I.erase a ∪ T : Finset (Fin 67)) at hu
  change v ∈ (I.erase a ∪ T : Finset (Fin 67)) at hv
  rcases mem_union.mp hu with huI | huT <;> rcases mem_union.mp hv with hvI | hvT
  · exact hI (mem_erase.mp huI).2 (mem_erase.mp hvI).2 hne huv
  · exact (hPriv v hvT).2.2 u (mem_erase.mp huI).2 (mem_erase.mp huI).1 huv.symm
  · exact (hPriv u huT).2.2 v (mem_erase.mp hvI).2 (mem_erase.mp hvI).1 huv
  · exact hT huT hvT hne huv

theorem private_pair_step (ha : a ∈ I) (hT2 : T.card = 2) (hPriv : ∀ y ∈ T, OrdinaryPrivateAt G I a y) :
    OrdinaryEnlargementStep G I (I.erase a ∪ T) := by
  have hd : Disjoint (I.erase a) T := Finset.disjoint_left.mpr (fun y hy hz =>
    (hPriv y hz).1 (mem_erase.mp hy).2)
  have hlost : I \ (I.erase a ∪ T) ⊆ {a} := by
    intro y hy
    obtain ⟨hyI,hyNot⟩ := mem_sdiff.mp hy
    exact mem_singleton.mpr (by
      by_contra hne
      exact hyNot (mem_union_left _ (mem_erase.mpr ⟨hne,hyI⟩)))
  refine ⟨?_, (card_le_card hlost).trans (by rw [card_singleton]),?_⟩
  · rw [card_union_of_disjoint hd,card_erase_of_mem ha,hT2]
    have hn := card_pos.mpr ⟨a,ha⟩
    omega
  · intro v hv y hy
    have he := mem_singleton.mp (hlost hv)
    obtain ⟨hyNew,hyI⟩ := mem_sdiff.mp hy
    have hyT := (mem_union.mp hyNew).resolve_left (fun h => hyI (mem_erase.mp h).2)
    exact he.symm ▸ (hPriv y hyT).2.1

theorem no_private_independent_triple (hAlpha : G.indepNum = 10) (hI : G.IsIndepSet I)
    (hI9 : I.card = 9) (ha : a ∈ I) (hT3 : T.card = 3)
    (hPriv : ∀ y ∈ T, OrdinaryPrivateAt G I a y) : ¬ G.IsIndepSet T := by
  intro hT
  obtain ⟨hJ,hDis⟩ := independent_private_replacement hI hT hPriv
  have hn := hJ.card_le_indepNum.trans_eq hAlpha
  rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hI9,hT3] at hn
  omega

theorem nine_six_private_pair_geometry (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6)
    (ha : a ∈ bareRow G x) {u v : Fin 67}
    (hu : OrdinaryPrivateAt G (bareRow G x) a u) (hv : OrdinaryPrivateAt G (bareRow G x) a v)
    (huv : u ≠ v) (hNo : ¬ G.Adj u v) :
    a ∉ H ∧ u ∈ H ∧ v ∈ H ∧
      44 ≤ (∑ y ∈ bareRow G x ∩ H, bareDegree G y) + bareDegree G u + bareDegree G v := by
  let A := bareRow G x
  let T : Finset (Fin 67) := {u,v}
  let J := A.erase a ∪ T
  have hT2 : T.card = 2 := by simp [T,huv]
  have hT : G.IsIndepSet T := independent_two_vertices hNo
  have hPriv (y : Fin 67) (hy : y ∈ T) : OrdinaryPrivateAt G A a y := by
    rcases mem_insert.mp hy with rfl | h
    · exact hu
    · exact (mem_singleton.mp h).symm ▸ hv
  have hJ := (independent_private_replacement (bare_row_independent x) hT hPriv).1
  obtain ⟨_,hOld,hNew,hRaw⟩ := nine_six_enlargement_shape ctx hAlpha hTop hx9 hx6 hJ
    (private_pair_step ha hT2 hPriv)
  have hTJ : T ⊆ J \ A := fun y hy => mem_sdiff.mpr ⟨mem_union_right _ hy,(hPriv y hy).1⟩
  have hTH : T ⊆ H := hTJ.trans hNew
  have haNot : a ∉ H := by
    intro haH
    have haJ := hOld (mem_inter.mpr ⟨ha,haH⟩)
    rcases mem_union.mp haJ with haE | haT
    · exact (mem_erase.mp haE).1 rfl
    · exact (hPriv a haT).1 ha
  have hEq : J ∩ H = (A ∩ H) ∪ T := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      exact (mem_union.mp hyJ).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp h).2,hyH⟩))
        (fun h => mem_union_right _ h)
    · intro hy
      rcases mem_union.mp hy with h | h
      · exact mem_inter.mpr ⟨hOld h,(mem_inter.mp h).2⟩
      · exact mem_inter.mpr ⟨(mem_sdiff.mp (hTJ h)).1,hTH h⟩
  have hd : Disjoint (A ∩ H) T := Finset.disjoint_left.mpr (fun y hy h => (hPriv y h).1 (mem_inter.mp hy).1)
  rw [hEq,sum_union hd,show T = {u,v} from rfl,sum_insert (by simpa),sum_singleton] at hRaw
  change 44 ≤ (∑ y ∈ bareRow G x ∩ H, bareDegree G y) + (bareDegree G u + bareDegree G v) at hRaw
  exact ⟨haNot,hTH (mem_insert_self _ _),hTH (mem_insert_of_mem (mem_singleton_self _)),by omega⟩

#print axioms independent_private_replacement
#print axioms no_private_independent_triple
#print axioms nine_six_private_pair_geometry
end Erdos151.Order67.RankTenJoint
