import Order67G11ThirdCount
import Order67G11PairLoss

namespace Erdos151.Order67.G11.Frontier.Transfer.Third
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {c : R → R → Bool}

def IncludesThree (G : SimpleGraph (Fin 67)) :=
  ∀ v, G.degree v - bareDegree G v = 3 → v ∈ stars G

theorem degree_bonus (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c)
    (b : Bool) (sym : ∀ x y, c x y = c y x) (v : R)
    (h3 : IncludesThree G) (h : G.degree v.val - bareDegree G v.val = 2 ∨
      G.degree v.val - bareDegree G v.val = 3)
    (kept : markedNbrs G v.val ⊆ R) (paid : v ∉ lost P b) :
    bareContacts G R v.val + 1 ≤ (P.comparison b sym).degree v := by
  let e : R ↪ Fin 67 := Function.Embedding.subtype _
  let M := nonbareGraph G e
  let J := P.comparison b sym
  have bridge (y : R) : M.Adj v y ↔ y.val ∈ markedNbrs G v.val := by
    change (nonbareGraph G (Function.Embedding.refl _) ).Adj v.val y.val ↔ _
    rw [← marked_original_eq_nonbare]
    simp only [markedNbrs,mem_filter,mem_univ,true_and]
    rfl
  obtain ⟨y,vy,col⟩ : ∃ y, M.Adj v y ∧ P.dye b v y = b := by
    rcases h with two|three
    · have born : v ∈ surviving G e := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,mem_leaves.mpr two,?_⟩
        have le : markedNbrs G v.val ⊆ (M.neighborFinset v).map e := by
          intro y hy
          exact mem_map.mpr ⟨⟨y,kept hy⟩,(M.mem_neighborFinset _ _).mpr ((bridge _).mpr hy),rfl⟩
        rw [← two,degree_sub_bare]
        exact (card_le_card le).trans_eq (card_map _)
      by_contra bad
      exact paid (mem_filter.mpr ⟨born,fun y a r => bad ⟨y,a,r⟩⟩)
    have star := h3 v.val three
    obtain ⟨_,z,eq,cover⟩ := mem_stars.mp star
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (markedNbrs G v.val).card by
      rw [← degree_sub_bare,three]; decide)
    obtain ⟨adj,no⟩ := (mem_filter.mp hu).2
    obtain ⟨w,wv,wu⟩ : ∃ w, G.Adj w v.val ∧ G.Adj w u :=
      Classical.byContradiction fun hh => no ⟨adj,hh⟩
    have hz : z ∈ markedNbrs G v.val := by
      rcases cover u w adj wv.symm wu.symm with rfl|rfl
      · exact hu
      exact mem_filter.mpr ⟨mem_univ _,wv.symm,fun a => a.2 ⟨u,adj.symm,wu.symm⟩⟩
    let y : R := ⟨z,kept hz⟩
    refine ⟨y,(bridge y).mpr hz,?_⟩
    have cut : ¬P.dropPair v y := by
      rintro (a|a)
      · exact (P.source a).2.1 star
      exact (P.source a).2.2.1 star
    have thickV := (eq z (mem_filter.mp hz).2.1).mpr rfl
    rw [LeafPlan.dye,if_neg cut,paint]
    split
    · exact if_pos thickV
    next no => exact (no (Or.inl star)).elim
  have extra : y.val ∉ R.filter (Bare G v.val) :=
    fun hy => (mem_filter.mp ((bridge y).mp vy)).2.2 (mem_filter.mp hy).2
  have sub : insert y.val (R.filter (Bare G v.val)) ⊆ (J.neighborFinset v).map e := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_map.mpr ⟨y,(J.mem_neighborFinset _ _).mpr (Or.inr ⟨vy,col⟩),rfl⟩
    obtain ⟨ur,a⟩ := mem_filter.mp hu
    exact mem_map.mpr ⟨⟨u,ur⟩,(J.mem_neighborFinset _ _).mpr
      (Or.inl ⟨a.1,fun ⟨z,vz,uz⟩ => a.2 ⟨z,vz.symm,uz.symm⟩⟩),rfl⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem extra,card_map,card_neighborFinset_eq_degree] at le
  exact le

theorem included (X : ∀ v, SharedRoot G v 13)
    (ex : ∀ v, 3 ≤ G.degree v - bareDegree G v →
      (X v).I.card + 1 = G.degree v - bareDegree G v → v ∈ stars G) :
    IncludesThree G := by
  intro v h3
  have cnt : (X v).I.card ≤ 3 := by
    have sub : (X v).I ⊆ markedNbrs G v :=
      fun y hy => mem_filter.mpr ⟨mem_univ _,(X v).selected y hy⟩
    rw [← h3,degree_sub_bare]
    exact card_le_card sub
  have k : ∀ i : Fin 4, (linkProfile 3 i.val).isSome = true → i.val = 2 := by decide +kernel
  have q := (X v).lookup
  rw [h3] at q
  have eq : (X v).I.card = 2 := k ⟨_,Nat.lt_succ_of_le cnt⟩ (by simp [q])
  exact ex v h3.ge (by omega)

#print axioms degree_bonus
end Erdos151.Order67.G11.Frontier.Transfer.Third
