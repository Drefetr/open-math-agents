import Order67GraphTerminalOverlap
import Lean.Elab.Tactic.Omega

/-! Exact ambient terminal bounds for the two-isolate all-`T` high graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Two ordinary enlargements of an old bare ten retain at least eight
bare contacts to the center. -/
theorem all_t_chain_center_contacts {I R : Finset (Fin n)} {center : Fin n}
    (hChain : OrdinaryEnlargementChain G I R 2) (hOldCard : 10 ≤ I.card)
    (hOld : ∀ z ∈ I, Bare G center z) :
    8 ≤ bareContacts G R center := by
  classical
  have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
  have hPartition := card_sdiff_add_card_inter I R
  have hRetained : I ∩ R ⊆ R.filter (Bare G center) := by
    intro z hz
    obtain ⟨hzI, hzR⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzR, hOld z hzI⟩
  have hContacts : (I ∩ R).card ≤ bareContacts G R center := card_le_card hRetained
  omega

/-- At a raw-exact `T` XII, the capped floor and eight center contacts
spend the entire degree budget on the floor and the centered excess. -/
theorem all_t_terminal_exact_excess {R : Finset (Fin n)} {center : Fin n}
    (hInd : G.IsIndepSet R) (hOut : center ∉ R)
    (hFloor : 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hCenter : 8 ≤ bareContacts G R center)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 90) :
    (∑ z ∈ univ \ R, (bareContacts G R z - 2)) = bareContacts G R center - 2 := by
  classical
  have hSplit := bareDegree_sum_eq_effective_add_excess hInd
  have hCenterLe : bareContacts G R center - 2 ≤
      ∑ z ∈ univ \ R, (bareContacts G R z - 2) :=
    single_le_sum (f := fun z => bareContacts G R z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ center, hOut⟩)
  omega

open Classical in
/-- Exactness leaves no third chosen bare contact at another `T`.
The support in this inequality is the chosen `T` subset of the ambient row. -/
theorem all_t_terminal_exact_contacts {R T : Finset (Fin n)} {center : Fin n}
    (hInd : G.IsIndepSet R) (hOut : center ∉ R)
    (hFloor : 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hCenter : 8 ≤ bareContacts G R center)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 90) :
    ∀ y ∈ T, y ≠ center → ((T.filter (Bare G y)) ∩ R).card ≤ 2 := by
  intro y _ hy
  apply card_le_two_of_bare_to_concentrated_excess_support hInd hOut hy inter_subset_right
  · intro z hz
    exact (mem_filter.mp (mem_inter.mp hz).1).2
  · exact all_t_terminal_exact_excess hInd hOut hFloor hCenter hRaw

/-- If an exact `T` receiver chooses another `T` center, the two source
swaps can supply at most two shared marked choices. -/
theorem all_t_terminal_exact_shared_marks {I K H R J V : Finset (Fin n)}
    {source receiver : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ z ∈ I, Bare G source z)
    (hInd : G.IsIndepSet R) (hSourceIn : source ∈ R) (hSourceOut : source ∉ K)
    (hReceiverHigh : receiver ∈ H) (hReceiverOut : receiver ∉ R)
    (hFloor : 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hCenter : 8 ≤ bareContacts G R receiver)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 90)
    (hGood : ∀ z ∈ J ∪ V, ∀ l ∉ H, G.Adj z l → Bare G z l) :
    ((R ∩ K) ∩ (J ∪ V)).card ≤ 2 := by
  let shared := (R ∩ K) ∩ (J ∪ V)
  have hSharedK : shared ⊆ K := fun _ hz => (mem_inter.mp (mem_inter.mp hz).1).2
  have hSharedR : shared ⊆ R := fun _ hz => (mem_inter.mp (mem_inter.mp hz).1).1
  have hSharedGood : ∀ z ∈ shared, ∀ l ∉ H, G.Adj z l → Bare G z l :=
    fun z hz => hGood z (mem_inter.mp hz).2
  have hBound := ordinary_terminal_directed_raw_bound
    (shared := shared) (floor := 84) (gradeCost := 0) (rawCap := 90)
    hChain (by omega : (K ∩ H).card = (I ∩ H).card + 2 * 2)
    hOld hInd hSourceIn hSourceOut hSharedK hSharedR hSharedGood
    hReceiverHigh hReceiverOut hFloor (by simpa using hRaw)
  change shared.card ≤ 2
  omega

open Classical in
/-- The two exact terminal obligations of the all-`T` high-graph argument,
expressed using the ambient bare relation. The source chains may use any
old sets of bare neighbors with the stated full high gain. -/
theorem two_isolate_all_t_terminal_projection
    (H J V T : Finset (Fin n)) (row old : Fin n → Finset (Fin n))
    (hTH : T ⊆ H)
    (hInd : ∀ x ∈ T, G.IsIndepSet (row x))
    (hOut : ∀ x ∈ T, x ∉ row x)
    (hFloor : ∀ x ∈ T, 84 ≤ ∑ z ∈ univ \ row x, min (bareContacts G (row x) z) 2)
    (hCenter : ∀ x ∈ T, 8 ≤ bareContacts G (row x) x)
    (hRaw : ∀ x ∈ T, (∑ z ∈ row x, bareDegree G z) ≤ 90)
    (hChain : ∀ x ∈ T, OrdinaryEnlargementChain G (old x) (row x) 2)
    (hGain : ∀ x ∈ T, (row x ∩ H).card = (old x ∩ H).card + 4)
    (hOld : ∀ x ∈ T, ∀ z ∈ old x, Bare G x z)
    (hGood : ∀ z ∈ J ∪ V, ∀ l ∉ H, G.Adj z l → Bare G z l) :
    (∀ x ∈ T, ∀ y ∈ row x ∩ T, ((row x ∩ row y) ∩ (J ∪ V)).card ≤ 2) ∧
    (∀ x ∈ T, ∀ y ∈ T, y ≠ x → ((T.filter (Bare G y)) ∩ row x).card ≤ 2) := by
  constructor
  · intro x hx y hy
    obtain ⟨hyRow, hyT⟩ := mem_inter.mp hy
    exact all_t_terminal_exact_shared_marks (H := H)
      (hChain y hyT) (hGain y hyT) (hOld y hyT)
      (hInd x hx) hyRow (hOut y hyT) (hTH hx) (hOut x hx)
      (hFloor x hx) (hCenter x hx) (hRaw x hx) hGood
  · intro x hx
    exact all_t_terminal_exact_contacts (T := T) (hInd x hx) (hOut x hx)
      (hFloor x hx) (hCenter x hx) (hRaw x hx)

end Erdos151.Order67
