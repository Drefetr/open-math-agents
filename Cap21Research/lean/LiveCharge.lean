import EarlierLoss
import FiveExits

namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- A witness chosen at the time of deletion sees only live neighbours.
    If it stays inside K and the trigger, the intrinsic excess is paid
    by the current live excess of these vertices. -/
theorem confined_charge (h4 : G.CliqueFree 4) (w : Witness G Q)
    (inside : sites Q ⊆ insert x K) (on : insert x K ⊆ liveSet G P) (off : x ∉ K) :
    16 ≤ extraAt G P x + ∑ i ∈ K, extraAt G P i := by
  have free : Q.CliqueFree 4 := h4.anti fun _ _ e => (w.1 e).1
  have le (i) (hi : i ∈ sites Q) : (wt Q i : ℤ) ≤ extraAt G P i := by
    have sub : Q.neighborFinset i ⊆ (liveSet G P).filter ((markedGraph G).Adj i) := by
      intro j hj
      have e := (mem_neighborFinset _ _ _).mp hj
      exact mem_filter.mpr ⟨on (inside (mem_sites.mpr ⟨i,e.symm⟩)),w.1 e⟩
    have d := card_le_card sub
    rw [card_neighborFinset_eq_degree] at d
    have := Order27.minimum free w.2 hi
    rw [extraAt,into_card,wt]
    omega
  have energy : (load Q (sites Q):ℤ) ≤ ∑ i ∈ insert x K, extraAt G P i := by
    rw [load,Nat.cast_sum]
    exact (sum_le_sum le).trans (sum_le_sum_of_subset_of_nonneg inside
      (fun i hi _ => live_weight_nonneg h4 (on hi)))
  rw [sum_insert off] at energy
  have mass := (intrinsic20 h4 w).2
  rw [exc,Relabel.mass_size] at mass
  have := total_load free w.2
  omega

/-- Either five crossings to other live vertices, or enough remaining
    excess. No bound on the ambient degree or the peak is used. -/
theorem live_charge (h4 : G.CliqueFree 4) (sel : Live G P x)
    (on : K ⊆ liveSet G P) (off : x ∉ K) (hit : K.Nonempty) :
    5 ≤ cutMass (markedGraph G) K ((liveSet G P \ K).erase x) +
      (∑ i ∈ K, extraAt G P i) + max 0 (extraAt G P x - 11) := by
  obtain ⟨i,ik⟩ := hit
  obtain ⟨Q,w,sp,si⟩ := (mem_filter.mp (on ik)).2
  have live : sites Q ⊆ liveSet G P := fun j hj =>
    mem_filter.mpr ⟨sp j (mem_sites.mp hj),Q,w,sp,mem_sites.mp hj⟩
  by_cases inside : sites Q ⊆ insert x K
  · have pack : insert x K ⊆ liveSet G P := insert_subset (mem_filter.mpr ⟨sel.mem,sel⟩) on
    have := confined_charge h4 w inside pack off
    have nn : 0 ≤ cutMass (markedGraph G) K ((liveSet G P \ K).erase x) :=
      sum_nonneg fun i _ => into_nonneg ..
    omega
  let R := (insert x K)ᶜ
  have far : ∃ j ∈ R, j ∈ sites Q := by
    obtain ⟨j,hj,out⟩ := not_subset.mp inside
    exact ⟨j,mem_compl.mpr out,hj⟩
  have free : Q.CliqueFree 4 := h4.anti fun _ _ e => (w.1 e).1
  have card := Five.witness_five free w.2 off (show x ∉ R by simp [R])
    (fun _ a b => mem_compl.mp b (mem_insert_of_mem a))
    (by intro j; simp [R]; tauto) ⟨i,ik,mem_sites.mpr si⟩ far
  have sub : Five.edges Q K R ⊆
      (K ×ˢ ((liveSet G P \ K).erase x)).filter fun e => (markedGraph G).Adj e.1 e.2 := by
    rintro ⟨a,b⟩ h
    obtain ⟨ak,br,ab⟩ := Five.edge.mp h
    obtain ⟨bx,bk⟩ := not_or.mp (mt mem_insert.mpr (mem_compl.mp br))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ak,mem_erase.mpr ⟨bx,mem_sdiff.mpr
      ⟨live (mem_sites.mpr ⟨a,ab.symm⟩),bk⟩⟩⟩,w.1 ab⟩
  have enough := card.trans (card_le_card sub)
  have nn : 0 ≤ ∑ i ∈ K, extraAt G P i := sum_nonneg fun i hi => live_weight_nonneg h4 (on hi)
  rw [cutMass_card]
  omega

theorem live_crossings (G : SimpleGraph (Fin n)) (U P F : Finset (Fin n)) (x : Fin n) :
    let H := markedGraph G
    let K := layer G U P x
    let V := (F ∩ activeSet G) \ U
    let A := U ∩ liveSet G (P.erase x)
    let B := (P \ F).erase x
    cutMass H K ((liveSet G P \ K).erase x) ≤
      cutMass H K V + cutMass H K A + cutMass H K B := by
  intro H K V A B
  let E (S : Finset (Fin n)) := (K ×ˢ S).filter fun e => H.Adj e.1 e.2
  have sub : E ((liveSet G P \ K).erase x) ⊆ E V ∪ E A ∪ E B := by
    rintro ⟨i,j⟩ h
    obtain ⟨pair,adj⟩ := mem_filter.mp h
    obtain ⟨ik,hj⟩ := mem_product.mp pair
    obtain ⟨jx,jm⟩ := mem_erase.mp hj
    obtain ⟨live,out⟩ := mem_sdiff.mp jm
    obtain ⟨jp,ja⟩ := mem_inter.mp (live_in_active live)
    by_cases jf : j ∈ F
    · apply mem_union_left
      by_cases ju : j ∈ U
      · have next : j ∈ A := by
          by_contra no
          exact out (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ju,live⟩,no⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ik,next⟩,adj⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨ik,mem_sdiff.mpr ⟨mem_inter.mpr ⟨jf,ja⟩,ju⟩⟩,adj⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨ik,mem_erase.mpr ⟨jx,mem_sdiff.mpr ⟨jp,jf⟩⟩⟩,adj⟩)
  have total := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le (E V) (E A)) _)
  simp only [cutMass_card]
  exact_mod_cast total

#print axioms confined_charge
#print axioms live_charge
#print axioms live_crossings
end
end Erdos151.Adaptive.Component
