import GeneralCap14Intrinsic
import GeneralCap14Prices
import Order67G11CoreCharge

/-!
Ambient degree partition, safety and the marked-degree dichotomy.
Only the optional reduced-host incidence estimate uses the dichotomy.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G : SimpleGraph (Fin n)} {v x y : Fin n}

def pures (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => graphMarkedDegree G v = 0)

@[simp] theorem mem_pures : v ∈ pures G ↔ graphMarkedDegree G v = 0 := by
  simp [pures]

theorem bare_flip (h : Bare G v x) : Bare G x v := graphBare_symm G h

theorem pure_bare (hv : v ∈ pures G) (e : G.Adj v x) : Bare G v x := by
  refine ⟨e,fun h => ?_⟩
  have pos : 0 < graphMarkedDegree G v := by
    unfold graphMarkedDegree gcount graphSupport
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e,h⟩⟩
  exact pos.ne' (mem_pures.mp hv)

theorem split (G : SimpleGraph (Fin n)) (v : Fin n) :
    graphMarkedDegree G v + bareDegree G v = G.degree v := by
  rw [← degree_eq]
  exact graphDegree_split G v

theorem cap_finset {C : Nat} (cap : graphCap G C) (T : Finset (Fin n))
    (hs : Safe G T) : T.card ≤ C := by
  have safe : graphSafe G (· ∈ T) :=
    ⟨fun a ha b hb c hc e => hs.1 a ha b hb c hc ⟨e.1,e.2.2.symm,e.2.1⟩,hs.2⟩
  have h := cap _ safe
  simpa [gcount,graphSupport] using h

theorem degree_cap {C : Nat} (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin n) :
    G.degree v ≤ C := by
  rw [← degree_eq]
  exact graphDegree_le_of_cap h4 cap v

/-- Four or fewer marked neighbours have a bipartite link. A row of
degree at least two gives one colour class, leaving at most one vertex
besides its centre. Otherwise the link is a matching. -/
theorem marked_or_five (h4 : G.CliqueFree 4) (stop : NoSigning G) (v : Fin n) :
    graphMarkedDegree G v = 0 ∨ 5 ≤ graphMarkedDegree G v := by
  let L := univ.filter ((markedGraph G).Adj v)
  have size : L.card = graphMarkedDegree G v := rfl
  have mem (i) : i ∈ L ↔ (markedGraph G).Adj v i := by simp [L]
  by_contra! bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
  have live := (mem x).mp hx
  by_cases high : ∃ i ∈ L, 2 ≤ (L.filter (G.Adj i)).card
  · obtain ⟨i,hi,deg⟩ := high
    let R := L.filter (G.Adj i)
    have left : (L \ R).card ≤ 2 := by
      rw [card_sdiff_of_subset (filter_subset _ _)]
      omega
    have hit : i ∈ L \ R := mem_sdiff.mpr ⟨hi,fun h => G.irrefl (mem_filter.mp h).2⟩
    apply sign_link stop ⟨x,live⟩ (fun z => decide (G.Adj i z))
    intro a b va vb ab eq
    have no : ¬ (G.Adj i a ∧ G.Adj i b) := by
      rintro ⟨ia,ib⟩
      apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨ia,ib,ab⟩).insert (a := v) ?_)
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact ((mem _).mp hi).1
      · exact va.1
      · exact vb.1
    have same : G.Adj i a ↔ G.Adj i b := by simpa using eq
    have out (z) (vz : (markedGraph G).Adj v z) (miss : ¬ G.Adj i z) :
        z ∈ L \ R := mem_sdiff.mpr ⟨(mem z).mpr vz,fun h => miss (mem_filter.mp h).2⟩
    have na : ¬ G.Adj i a := fun ia => no ⟨ia,same.mp ia⟩
    have nb : ¬ G.Adj i b := fun ib => na (same.mpr ib)
    have three : 2 < (L \ R).card := two_lt_card.mpr ⟨i,hit,a,out _ va na,b,out _ vb nb,
      (fun h => nb (h.symm ▸ ab)),(fun h => na (h.symm ▸ ab.symm)),ab.ne⟩
    omega
  · push Not at high
    let c := fun i => ∃ y ∈ L, G.Adj i y ∧ i < y
    have key {i j} (hi : i ∈ L) (hj : j ∈ L) (ij : G.Adj i j) : c i ↔ i < j := by
      refine ⟨?_,fun h => ⟨j,hj,ij,h⟩⟩
      rintro ⟨w,hw,iw,lt⟩
      have eq := card_le_one.mp (show (L.filter (G.Adj i)).card ≤ 1 by
        have := high i hi
        omega) w (mem_filter.mpr ⟨hw,iw⟩) j (mem_filter.mpr ⟨hj,ij⟩)
      exact eq ▸ lt
    apply sign_link stop ⟨x,live⟩ (fun z => decide (c z))
    intro i j vi vj ij eq
    have hi := (mem i).mpr vi
    have hj := (mem j).mpr vj
    have same : c i ↔ c j := by simpa using eq
    rw [key hi hj ij,key hj hi ij.symm] at same
    exact (lt_or_gt_of_ne ij.ne).elim (fun h => not_lt_of_ge h.le (same.mp h))
      (fun h => not_lt_of_ge h.le (same.mpr h))

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
