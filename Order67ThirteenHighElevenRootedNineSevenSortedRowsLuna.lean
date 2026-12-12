import Order67ThirteenHighElevenRootedNineSevenNormalizedProfileLuna

/-! Sort the six nonroot omitted-high rows after fixing the root pair to bits 0,1. -/
namespace Erdos151.Order67

open Finset
open RankTwelveSupport
open scoped Classical

def rootedRowMask (r : Finset (Fin 6)) : Nat :=
  encodeRow (fun j => decide (j ∈ r))

def sortedNonrootMasks (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) : List Nat :=
  ((((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))).mergeSort (· ≤ ·)

theorem sortedNonrootMasks_length (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) :
    (sortedNonrootMasks rows i₀).length = 6 := by
  unfold sortedNonrootMasks
  calc
    _ = (((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i)).length :=
      (List.mergeSort_perm _ _).length_eq
    _ = ((Finset.univ.erase i₀).sort (· ≤ ·)).length := by simp
    _ = (Finset.univ.erase i₀).toList.length := (Finset.sort_perm_toList _ _).length_eq
    _ = (Finset.univ.erase i₀).card := by simp
    _ = 6 := by simp

theorem sortedNonrootMasks_pairwise (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) :
    List.Pairwise (· ≤ ·) (sortedNonrootMasks rows i₀) := by
  unfold sortedNonrootMasks
  exact List.pairwise_mergeSort' (r := (· ≤ ·)) _

theorem sortedNonrootMasks_lt_64 (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (m : Nat) (hm : m ∈ sortedNonrootMasks rows i₀) : m < 2^6 := by
  unfold sortedNonrootMasks at hm
  have hp : List.Perm
      (((((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))).mergeSort (· ≤ ·))
      ((((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))) :=
    List.mergeSort_perm _ _
  have hm' := hp.mem_iff.mp hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm'
  exact encodeRow_lt _

theorem sortedNonrootMasks_rowsize (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (hOther : ∀ i, i ≠ i₀ → (rows i).card ≤ 2) (m : Nat)
    (hm : m ∈ sortedNonrootMasks rows i₀) :
    ∃ i, i ≠ i₀ ∧ rootedRowMask (rows i) = m ∧ (rows i).card ≤ 2 := by
  unfold sortedNonrootMasks at hm
  have hp : List.Perm
      (((((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))).mergeSort (· ≤ ·))
      ((((Finset.univ.erase i₀).sort (· ≤ ·)).map fun i => rootedRowMask (rows i))) :=
    List.mergeSort_perm _ _
  have hm' := hp.mem_iff.mp hm
  obtain ⟨i, hi, hcode⟩ := List.mem_map.mp hm'
  have hiList : i ∈ (Finset.univ.erase i₀).toList :=
    (Finset.sort_perm_toList _ _).mem_iff.mp hi
  have hiErase : i ∈ Finset.univ.erase i₀ := Finset.mem_toList.mp hiList
  have hne : i ≠ i₀ := (Finset.mem_erase.mp hiErase).1
  exact ⟨i,hne,hcode,hOther i hne⟩

theorem rootedRowMask_pair :
    rootedRowMask ({0, 1} : Finset (Fin 6)) = 3 := by
  decide

def fixesRootPair (σ : Equiv.Perm (Fin 6)) : Prop :=
  σ 0 ∈ ({0, 1} : Finset (Fin 6)) ∧ σ 1 ∈ ({0, 1} : Finset (Fin 6))

noncomputable def rootPairPermutations : Finset (Equiv.Perm (Fin 6)) :=
  Finset.univ.filter fixesRootPair

def relabelRootedRows (rows : Fin 7 → Finset (Fin 6)) (σ : Equiv.Perm (Fin 6)) :
    Fin 7 → Finset (Fin 6) := fun i => (rows i).map σ.toEmbedding

def rootedMaskListCode (l : List Nat) : Nat :=
  l.foldl (fun acc m => 64 * acc + m) 0

def rootedOrbitCode (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (σ : Equiv.Perm (Fin 6)) : Nat :=
  rootedMaskListCode (sortedNonrootMasks (relabelRootedRows rows σ) i₀)

theorem rootPairPermutations_nonempty : rootPairPermutations.Nonempty := by
  refine ⟨Equiv.refl (Fin 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [fixesRootPair]

theorem exists_rooted_sorted_orbit_minimum (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) :
    ∃ σ ∈ rootPairPermutations,
      ∀ τ ∈ rootPairPermutations, rootedOrbitCode rows i₀ σ ≤ rootedOrbitCode rows i₀ τ := by
  exact Finset.exists_min_image rootPairPermutations (rootedOrbitCode rows i₀)
    rootPairPermutations_nonempty

theorem relabel_preserves_root_pair (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7)
    (hroot : rows i₀ = ({0, 1} : Finset (Fin 6))) (σ : Equiv.Perm (Fin 6))
    (hσ : σ ∈ rootPairPermutations) :
    relabelRootedRows rows σ i₀ = ({0, 1} : Finset (Fin 6)) := by
  have h01 : σ 0 ≠ σ 1 := by
    intro h
    have hEq : (0 : Fin 6) = 1 := σ.injective h
    exact (by decide : (0 : Fin 6) ≠ 1) hEq
  have hpres := (Finset.mem_filter.mp hσ).2
  have hpres0 : σ 0 = 0 ∨ σ 0 = 1 := by simpa using hpres.1
  have hpres1 : σ 1 = 0 ∨ σ 1 = 1 := by simpa using hpres.2
  have hsub : ({σ 0, σ 1} : Finset (Fin 6)) ⊆ ({0, 1} : Finset (Fin 6)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h
    · subst x
      exact hpres0
    · subst x
      exact hpres1
  have heq : ({σ 0, σ 1} : Finset (Fin 6)) = ({0, 1} : Finset (Fin 6)) :=
    Finset.eq_of_subset_of_card_le hsub (by simp [h01])
  simpa [relabelRootedRows, hroot] using heq

theorem rooted_nine_seven_orbit_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, ElevenHighThirteen.spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9)
    (hp7 : ElevenHighThirteen.spokes G H p = 7) :
    ∃ (e : LocalEndpoint.Endpoint G H (ManyHigh.bareRow G p))
      (o : Fin 7 ↪ Fin 67) (q : Fin 6 ↪ Fin 67) (i₀ : Fin 7)
      (rows : Fin 7 → Finset (Fin 6)) (σ : Equiv.Perm (Fin 6)),
      e.J.card = 11 ∧ G.IsIndepSet e.J ∧ OrdinaryLocal G e.J ∧ e.width = 6 ∧
      univ.map o = H \ e.J ∧ univ.map q = e.J ∩ H ∧ o i₀ = p ∧
      rows i₀ = ({0, 1} : Finset (Fin 6)) ∧
      (∀ i, rows i = univ.filter (fun j => Bare G (o i) (q j))) ∧
      (∀ i, i ≠ i₀ → (rows i).card ≤ 2) ∧
      (∀ j, 2 ≤ bareContacts G (H \ e.J) (q j) ∧ bareContacts G (H \ e.J) (q j) ≤ 4) ∧
      rootedRowMask ((relabelRootedRows rows σ) i₀) = 3 ∧
      σ ∈ rootPairPermutations ∧
      (sortedNonrootMasks (relabelRootedRows rows σ) i₀).length = 6 ∧
      List.Pairwise (· ≤ ·) (sortedNonrootMasks (relabelRootedRows rows σ) i₀) ∧
      (∀ m ∈ sortedNonrootMasks (relabelRootedRows rows σ) i₀,
        ∃ i, i ≠ i₀ ∧ rootedRowMask (relabelRootedRows rows σ i) = m ∧
          (relabelRootedRows rows σ i).card ≤ 2) ∧
      (∀ τ ∈ rootPairPermutations, rootedOrbitCode rows i₀ σ ≤ rootedOrbitCode rows i₀ τ) := by
  classical
  obtain ⟨e,o,q,i₀,rows,hSize,hInd,hLocal,hWidth,hScard,hGrades,hOld,hpNot,
    hRootContact,hOm,hq,hi₀,hroot,hRows,hOther,hCols,hMaskBound,hMaskBit⟩ :=
      rooted_nine_seven_normalized_profile ctx hH hAlpha hGrade hSpokes hpH hp9 hp7
  obtain ⟨σ,hσ,hmin⟩ := exists_rooted_sorted_orbit_minimum rows i₀
  have hroot' := relabel_preserves_root_pair rows i₀ hroot σ hσ
  have hOther' : ∀ i, i ≠ i₀ → (relabelRootedRows rows σ i).card ≤ 2 := by
    intro i hi
    simpa [relabelRootedRows] using hOther i hi
  refine ⟨e,o,q,i₀,rows,σ,hSize,hInd,hLocal,hWidth,hOm,hq,hi₀,hroot,hRows,hOther,hCols,?_,hσ,?_,?_,?_,hmin⟩
  · rw [hroot']
    exact rootedRowMask_pair
  · exact sortedNonrootMasks_length _ _
  · exact sortedNonrootMasks_pairwise _ _
  · intro m hm
    exact sortedNonrootMasks_rowsize _ _ hOther' m hm

#print axioms rootPairPermutations_nonempty
#print axioms exists_rooted_sorted_orbit_minimum
#print axioms relabel_preserves_root_pair
#print axioms rooted_nine_seven_orbit_profile
#print axioms relabel_preserves_root_pair

#print axioms sortedNonrootMasks_length
#print axioms sortedNonrootMasks_pairwise
#print axioms sortedNonrootMasks_lt_64
#print axioms sortedNonrootMasks_rowsize
#print axioms rootedRowMask_pair

end Erdos151.Order67
