import EffectiveClients

/-! At a live eight every live marked edge at the centre belongs to
    the chosen witness. Neighbour eights lift to witness eights, while
    witness tens descend to live tens, even if the support is smaller. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C : ℕ} {G Q : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z y : Fin n} {m : ℤ}

def liveTens (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :=
  (liveSet G T).filter fun x => extraAt G T x = 2

def eights (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) :=
  (liveSet G T).filter fun x => (markedGraph G).Adj z x ∧ extraAt G T x = 0

theorem witness_transfer (h4 : G.CliqueFree 4) (w : Witness G Q)
    (sub : ∀ v ∈ Q.support, v ∈ T) (e : Q.Adj z y)
    (peak : LowPeak C G T m) (zero : extraAt G T z = 0) (small : Q.edgeFinset.card ≤ 107) :
    ∃ (R : SimpleGraph (Fin 67)) (a : Fin 67), R.CliqueFree 4 ∧ Minimal R ∧
      (∀ i ∈ sites R, R.degree i ≤ 10) ∧ Thin R ∧ R.edgeFinset.card ≤ 107 ∧ R.degree a = 8 ∧
      (eights G T z).card ≤ (lights R (R.neighborFinset a)).card ∧
      (allTens R).card ≤ (liveTens G T).card := by
  obtain ⟨lo,en⟩ := intrinsic20 h4 w
  rw [exc,Relabel.mass_size] at en
  have size : order Q ≤ 24 := by omega
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t:=67) Q (by omega) (by omega)
  have inc := supported w sub
  have top : ∀ i ∈ sites R, R.degree i ≤ 10 := by
    apply copy_top l
    intro i hi
    have := (degree_le w sub i).trans (peak.top (inc hi))
    omega
  have edges : R.edgeFinset.card ≤ 107 := by
    have eq := l.exc_eq
    rw [exc,exc,Relabel.mass_size,Relabel.mass_size,l.order_eq] at eq
    omega
  have thin : Thin R := by rw [l.order_eq] at lo; unfold Thin; omega
  have eight : Q.degree z = 8 := by
    have le := degree_le w sub z
    have low := witnessDegree h4 w e
    rw [degree_eq] at low
    unfold extraAt at zero
    omega
  have copy : R.degree (l.f z) = 8 := by
    have := l.degrees e
    rwa [degree_eq,degree_eq,eight,eq_comm] at this
  have full : Q.neighborFinset z = (liveSet G T).filter ((markedGraph G).Adj z) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have adj := (mem_neighborFinset _ _ _).mp hx
      exact mem_filter.mpr ⟨inc (member adj.symm),w.1 adj⟩
    · rw [card_neighborFinset_eq_degree,eight]
      rw [extraAt,into_card] at zero
      omega
  have edge (x) (hx : x ∈ eights G T z) : Q.Adj z x := by
    obtain ⟨mem,adj,_⟩ := mem_filter.mp hx
    exact (mem_neighborFinset _ _ _).mp (full.symm ▸ mem_filter.mpr ⟨mem,adj⟩)
  have up : (eights G T z).card ≤ (lights R (R.neighborFinset (l.f z))).card := by
    refine card_le_card_of_injOn l.f ?_ ?_
    · intro x hx
      have a := edge _ hx
      have eq := l.degrees a.symm
      have le := degree_le w sub x
      have low := witnessDegree h4 w a.symm
      have ex := (mem_filter.mp hx).2.2
      rw [degree_eq,degree_eq] at eq
      rw [degree_eq] at low
      unfold extraAt at ex
      exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (l.up a),by omega⟩
    · intro i hi j hj eq
      exact (l.left (edge _ hi).symm).symm.trans
        ((congrArg l.b eq).trans (l.left (edge _ hj).symm))
  have down : (allTens R).card ≤ (liveTens G T).card := by
    refine card_le_card_of_injOn l.b ?_ ?_
    · intro i hi
      obtain ⟨mem,d⟩ := mem_filter.mp hi
      obtain ⟨j,a⟩ := mem_sites.mp mem
      have live := inc (member (l.down a))
      have eq := l.degrees (l.down a)
      rw [l.right a,degree_eq,degree_eq] at eq
      have le := degree_le w sub (l.b i)
      have := peak.top live
      exact mem_filter.mpr ⟨live,by unfold extraAt; omega⟩
    · intro i hi j hj eq
      obtain ⟨_,a⟩ := mem_sites.mp (mem_filter.mp hi).1
      obtain ⟨_,b⟩ := mem_sites.mp (mem_filter.mp hj).1
      exact (l.right a).symm.trans ((congrArg l.f eq).trans (l.right b))
  exact ⟨R,l.f z,from_four (l.free (h4.anti (fun _ _ h => (w.1 h).1))),
    l.minimal w.2,top,thin,edges,copy,up,down⟩

theorem witness_clients (h4 : G.CliqueFree 4) (w : Witness G Q)
    (sub : ∀ v ∈ Q.support, v ∈ T) (e : Q.Adj z y)
    (peak : LowPeak C G T m) (zero : extraAt G T z = 0) (small : Q.edgeFinset.card ≤ 107) :
    (eights G T z).card + 3 ≤ (liveTens G T).card := by
  obtain ⟨R,a,k,m,top,thin,edges,eight,up,down⟩ := witness_transfer h4 w sub e peak zero small
  have := client_bound k m top thin edges eight
  omega

theorem small_edges (w : Witness G Q) (sub : ∀ v ∈ Q.support, v ∈ T)
    (peak : LowPeak C G T m) (size : (liveSet G T).card ≤ 21) : Q.edgeFinset.card ≤ 107 := by
  have inc := supported w sub
  have top (x) (hx : x ∈ sites Q) : Q.degree x ≤ 10 := by
    have := (degree_le w sub x).trans (peak.top (inc hx))
    omega
  have bound := sum_le_sum top
  have := card_le_card inc
  rw [sum_sites,sum_const,smul_eq_mul] at bound
  omega

theorem small_clients (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 21) (zero : extraAt G T z = 0) :
    (eights G T z).card + 3 ≤ (liveTens G T).card := by
  obtain ⟨Q,w,sub,y,e⟩ := hz
  exact witness_clients h4 w sub e peak zero (small_edges w sub peak size)

def liveEights (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :=
  (liveSet G T).filter fun x => extraAt G T x = 0

theorem histogram (h4 : G.CliqueFree 4) (peak : LowPeak C G T m) :
    ((liveTens G T).card:ℤ) =
      energy G T - (liveSet G T).card + (liveEights G T).card := by
  have point (x) (hx : x ∈ liveSet G T) :
      (if extraAt G T x = 2 then (1:ℤ) else 0) =
        (into (markedGraph G) (liveSet G T) x - 8) - 1 +
          (if extraAt G T x = 0 then 1 else 0) := by
    have nn := live_weight_nonneg h4 hx
    have hi := peak.top hx
    change 0 ≤ extraAt G T x at nn
    unfold extraAt at nn ⊢
    split_ifs <;> omega
  have eq := sum_congr rfl point
  rw [energy_sum]
  simpa only [liveTens,liveEights,sum_add_distrib,sum_sub_distrib,sum_boole,sum_const,
    nsmul_eq_mul,mul_one] using eq

/-- Effective clients give the small case. Elsewhere the histogram and
    the density floors give the coefficient two on the live count. -/
theorem clients_cut (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    (eights G T z).card + (3:ℤ) ≤
      (liveTens G T).card + 2*((liveSet G T).card - 20:ℤ) + 3*extraAt G T z := by
  have lo : 20 ≤ (liveSet G T).card := by
    obtain ⟨Q,w,sub,_⟩ := hz
    have base := (intrinsic20 h4 w).1
    rw [← sites_card] at base
    exact base.trans (card_le_card (supported w sub))
  have mem : z ∈ liveSet G T := mem_filter.mpr ⟨hz.mem,hz⟩
  have nn := live_weight_nonneg h4 mem
  change 0 ≤ extraAt G T z at nn
  have sub : eights G T z ⊆ liveEights G T :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have inc := card_le_card sub
  have hist := histogram h4 peak
  obtain ⟨small,medium,large⟩ := density h4 hz peak
  by_cases zero : extraAt G T z = 0
  · have off : z ∉ eights G T z := fun h => (markedGraph G).irrefl (mem_filter.mp h).2.1
    have here : z ∈ liveEights G T := mem_filter.mpr ⟨mem,zero⟩
    have strict := card_le_card (insert_subset here sub)
    rw [card_insert_of_notMem off] at strict
    have localBound := fun size => small_clients h4 hz peak size zero
    omega
  · omega

#print axioms witness_transfer
#print axioms witness_clients
#print axioms small_clients
#print axioms histogram
#print axioms clients_cut
end
end Erdos151.Adaptive.Intrinsic
