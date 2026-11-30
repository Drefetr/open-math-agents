import Order67Reduction

/-!
# Private groups one vertex short of saturation

Removing an anchor and adding a private group of size `13 - I.card` leaves room for
two more vertices in a safe fourteen-set. The lemmas use ambient bare edges throughout.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem safe_insert {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B, ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) :
    Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · exact hbare a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

private theorem safe_union_of_independent {A P : Finset (Fin n)}
    (hA : G.IsIndepSet (A : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

private theorem near_saturated_pair_absurd {I P : Finset (Fin n)} {i x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hxout : x ∉ I ∪ P) (hyout : y ∉ I ∪ P) (hne : x ≠ y)
    (hxP : ∀ p ∈ P, ¬ G.Adj x p) (hyP : ∀ p ∈ P, ¬ G.Adj y p)
    (hxI : ∀ j ∈ I.erase i, ¬ Bare G x j) (hyI : ∀ j ∈ I.erase i, ¬ Bare G y j)
    (hxy : ¬ Bare G x y) (hguard : G.Adj x y → ∀ j ∈ I.erase i, ¬ G.Adj x j) : False := by
  let B := I.erase i ∪ P
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have hbare {v : Fin n} (hvI : ∀ j ∈ I.erase i, ¬ Bare G v j)
      (hvP : ∀ p ∈ P, ¬ G.Adj v p) : ∀ z ∈ B, ¬ Bare G v z := by
    intro z hz hbz
    rcases mem_union.mp hz with hz | hz
    · exact hvI z hz hbz
    · exact hvP z hz hbz.1
  have hanchor {v z : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p)
      (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ I.erase i :=
    (mem_union.mp hz).resolve_right (fun hzP => hvP z hzP hadj)
  have htriangle {v : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p) :
      ∀ a ∈ B, ∀ b ∈ B, ¬ (G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) := by
    rintro a ha b hb ⟨hva, hvb, hab⟩
    exact hA (hanchor hvP ha hva) (hanchor hvP hb hvb) hab.ne hab
  have hsafe : Safe G (insert x (insert y B)) := by
    apply safe_insert (safe_insert hB (hbare hyI hyP) (htriangle hyP))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hbare hxI hxP z hz
    · rintro a ha b hb ⟨hxa, hxb, hab⟩
      rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
      · exact G.irrefl hab
      · exact hguard hxa b (hanchor hxP hbB hxb) hxb
      · exact hguard hxb a (hanchor hxP haB hxa) hxa
      · exact htriangle hxP a haB b hbB ⟨hxa, hxb, hab⟩
  have hsub : B ⊆ I ∪ P := union_subset_union_left (erase_subset i I)
  have hxB : x ∉ B := fun hx => hxout (hsub hx)
  have hyB : y ∉ B := fun hy => hyout (hsub hy)
  have hxnew : x ∉ insert y B := by simp [hne, hxB]
  have hlen := hNo14 _ hsafe
  have hBsize : B.card = I.card - 1 + P.card := by
    dsimp [B]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hxnew, card_insert_of_notMem hyB, hBsize] at hlen
  omega

/-- In the compatible residue, consider vertices anticomplete to a near-saturated private
group. If one of them misses every retained anchor, there are at most two such vertices. -/
theorem near_saturated_untouched_card_le_two {I P T : Finset (Fin n)} {i x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hTout : Disjoint T (I ∪ P)) (hTP : ∀ u ∈ T, ∀ p ∈ P, ¬ G.Adj u p)
    (hTI : ∀ u ∈ T, ∀ j ∈ I.erase i, ¬ Bare G u j)
    (hx : x ∈ T) (hxmiss : ∀ j ∈ I.erase i, ¬ G.Adj x j) : T.card ≤ 2 := by
  have hout {u} (hu : u ∈ T) : u ∉ I ∪ P := disjoint_left.mp hTout hu
  have hclique : G.IsClique (T : Set (Fin n)) := by
    intro u hu v hv hne
    by_contra huv
    exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
      (hout hu) (hout hv) hne (hTP u hu) (hTP v hv) (hTI u hu) (hTI v hv)
      (fun hb => huv hb.1) (fun hadj => (huv hadj).elim)
  by_contra! hlarge
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (T.erase x).card by
    rw [card_erase_of_mem hx]
    omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((T.erase x).erase y).card by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
    omega)
  have hyT := mem_of_mem_erase hy
  have hzT := mem_of_mem_erase (mem_of_mem_erase hz)
  have hxy := (mem_erase.mp hy).1.symm
  have hzx := (mem_erase.mp (mem_of_mem_erase hz)).1
  have hzy := (mem_erase.mp hz).1
  have hnotBare : ¬ Bare G x y := fun hb => hb.2 ⟨z, hclique hzT hx hzx, hclique hzT hyT hzy⟩
  exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
    (hout hx) (hout hyT) hxy (hTP x hx) (hTP y hyT) (hTI x hx) (hTI y hyT)
    hnotBare (fun _ => hxmiss)

/-- A near-saturated group admits at most one ordinarily unique residual vertex. If a pair
has an edge, the deleted anchor witnesses that it is nonbare. -/
theorem near_saturated_unique_card_le_one {I P U : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hspoke : ∀ p ∈ P, Bare G i p) (hUout : Disjoint U (I ∪ P))
    (hunique : ∀ u ∈ U, G.Adj i u ∧ ∀ j ∈ I.erase i, ¬ G.Adj u j) : U.card ≤ 1 := by
  by_contra! hlarge
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hlarge
  have hmiss {u} (hu : u ∈ U) : ∀ p ∈ P, ¬ G.Adj u p := by
    intro p hp hadj
    exact (hspoke p hp).2 ⟨u, (hunique u hu).1.symm, hadj⟩
  have hnotBare : ¬ Bare G x y := fun hb => hb.2 ⟨i, (hunique x hx).1, (hunique y hy).1⟩
  have hnonbare {u} (hu : u ∈ U) : ∀ j ∈ I.erase i, ¬ Bare G u j :=
    fun j hj hb => (hunique u hu).2 j hj hb.1
  exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
    (disjoint_left.mp hUout hx) (disjoint_left.mp hUout hy) hne
    (hmiss hx) (hmiss hy) (hnonbare hx) (hnonbare hy) hnotBare (fun _ => (hunique x hx).2)

end Erdos151.Order67
