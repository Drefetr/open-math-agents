import ChainReduction

namespace Erdos151.Adaptive.Component.Five
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q G : SimpleGraph (Fin n)} {x a b c d e i j v w : Fin n}
  {L R K : Finset (Fin n)}

/-- If every crossing on the left used the same vertex, two-exit
    gluing on the right would leave that vertex with at most five
    neighbours, contradicting minimum degree eight. -/
theorem multiple (free : Q.CliqueFree 4) (m : Minimal Q)
    (apart : ∀ ⦃u⦄, u ∈ L → u ∈ R → False)
    (cover : ∀ u, u = x ∨ u ∈ L ∨ u ∈ R)
    (few : (edges Q L R).card ≤ 4) (hl : ∃ i ∈ L, i ∈ sites Q)
    (hr : ∃ j ∈ R, j ∈ sites Q) (off : x ∉ L) (v : Fin n) :
    ∃ i j, (i,j) ∈ edges Q L R ∧ i ≠ v := by
  by_contra! only
  obtain ⟨i,il,si⟩ := hl
  obtain ⟨j,jr,sj⟩ := hr
  have conf := two_exit (x:=x) (z:=v) m jr (mem_sites.mp sj) (by
    intro u ur t ut
    rcases cover t with eq|tl|tr
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (only t u (edge.mpr ⟨tl,ur,ut.symm⟩))))
    · exact mem_insert_of_mem (mem_insert_of_mem tr))
  have same (u) (ul : u ∈ L) (su : u ∈ sites Q) : u = v := by
    rcases mem_insert.mp (conf su) with rfl|h
    · exact (off ul).elim
    exact (mem_insert.mp h).resolve_right (apart ul)
  have sub : Q.neighborFinset i ⊆ insert x (R.filter (Q.Adj i)) := by
    intro u hu
    have iu := (mem_neighborFinset _ _ _).mp hu
    rcases cover u with eq|ul|ur
    · exact mem_insert.mpr (.inl eq)
    · exact (iu.ne ((same i il si).trans (same u ul (mem_sites.mpr ⟨i,iu.symm⟩)).symm)).elim
    · exact mem_insert_of_mem (mem_filter.mpr ⟨ur,iu⟩)
  have count : (R.filter (Q.Adj i)).card ≤ (edges Q L R).card :=
    card_le_card_of_injOn (fun u => (i,u))
      (fun u h => edge.mpr ⟨il,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
  have size := (card_le_card sub).trans (card_insert_le ..)
  rw [card_neighborFinset_eq_degree] at size
  have deg := Order27.minimum free m si
  omega

/-- For any choice of trigger, removing it leaves at least five
    crossings between any two nonempty sides of a critical witness. -/
theorem witness_five (free : Q.CliqueFree 4) (m : Minimal Q)
    (off : x ∉ L) (off' : x ∉ R)
    (apart : ∀ ⦃u⦄, u ∈ L → u ∈ R → False)
    (cover : ∀ u, u = x ∨ u ∈ L ∨ u ∈ R)
    (hl : ∃ i ∈ L, i ∈ sites Q) (hr : ∃ j ∈ R, j ∈ sites Q) :
    5 ≤ (edges Q L R).card := by
  by_contra! small
  have few : (edges Q L R).card ≤ 4 := by omega
  have rev : (edges Q R L).card ≤ 4 := by
    apply le_trans _ few
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj,ij⟩ := edge.mp h
    exact edge.mpr ⟨hj,hi,ij.symm⟩
  apply impossible (Q:=Q) (x:=x) (L:=L) (R:=R)
  refine ⟨free,m,off,off',apart,cover,few,multiple free m apart cover few hl hr off,?_⟩
  intro v
  obtain ⟨j,i,h,ne⟩ := multiple free m (fun _ a b => apart b a)
    (fun u => (cover u).imp_right Or.symm) rev hr hl off' v
  obtain ⟨jr,il,ji⟩ := edge.mp h
  exact ⟨i,j,edge.mpr ⟨il,jr,ji.symm⟩,ne⟩

theorem five_exits (h4 : G.CliqueFree 4) (bound : graphDegree G x ≤ 23) (off : x ∉ K)
    (sub : K ⊆ activeSet G) (eight : ∀ i ∈ K, into (markedGraph G) (activeSet G) i = 8)
    (hit : K.Nonempty) : 5 ≤ (extras G K x).card := by
  obtain ⟨i,ik⟩ := hit
  obtain ⟨Q,w,j,ij⟩ := (mem_filter.mp (sub ik)).2
  let R := (insert x K)ᶜ
  have far : ∃ u ∈ R, u ∈ sites Q := by
    by_contra! empty
    exact no_confined h4 bound eight w (fun u hu => by
      by_contra h
      exact empty u (mem_compl.mpr h) hu)
  have disj : ∀ ⦃u⦄, u ∈ K → u ∈ R → False :=
    fun _ uk ur => mem_compl.mp ur (mem_insert_of_mem uk)
  have cover (u) : u = x ∨ u ∈ K ∨ u ∈ R := by simp [R]; tauto
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  have card := witness_five free w.2 off (by simp [R]) disj cover
    ⟨i,ik,mem_sites.mpr ⟨j,ij⟩⟩ far
  apply card.trans (card_le_card ?_)
  rintro ⟨a,b⟩ h
  obtain ⟨ak,br,ab⟩ := edge.mp h
  obtain ⟨bx,bk⟩ := not_or.mp (mt mem_insert.mpr (mem_compl.mp br))
  exact mem_extras.mpr ⟨ak,bx,mem_filter.mpr ⟨mem_univ _,Q,w,a,ab.symm⟩,bk,w.1 ab⟩

#print axioms witness_five
#print axioms five_exits
end
end Erdos151.Adaptive.Component.Five
