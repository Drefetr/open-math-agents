import Order67G11TriangleCoverage

/-! Two local improvements to the elementary triangle-free bounds. -/
namespace Erdos151.Order67.TriangleFloor
open Finset SimpleGraph Generalisation10.RootLuna
open scoped Classical

private theorem pair_deletion {s n : Nat} (hs : s ≤ 13)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s+2)
    (hd : ∀ v, 2 ≤ G.degree v) (v x y : Fin n) (hne : x ≠ y)
    (hx : G.Adj v x) (hy : G.Adj v y) (hdeg : G.degree x + G.degree y ≤ 4) :
    ∃ r f, r ≤ 5 ∧ (G11.triangleRow s)[n-r]? = some f ∧ r + f ≤ G.edgeFinset.card := by
  let A : Finset (Fin n) := {x,y}
  let N := G.neighborFinset x ∪ G.neighborFinset y
  let R := A ∪ N
  let S := Rᶜ
  let J := G.induce (S : Set (Fin n))
  have hA : A.card = 2 := card_eq_two.mpr ⟨x,y,hne,rfl⟩
  have ha (z) (hz : z ∈ A) : G.Adj v z := by
    rcases mem_insert.mp hz with rfl | h
    · exact hx
    · exact mem_singleton.mp h ▸ hy
  have hN : N.card ≤ 3 := by
    have hv : v ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx.symm,(G.mem_neighborFinset _ _).mpr hy.symm⟩
    have hp := card_pos.mpr ⟨v,hv⟩
    have h := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at h
    unfold N
    omega
  have hR : R.card ≤ 5 := (card_union_le A N).trans (by omega)
  have hJ : J.CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  have hcap (T : Finset S) (hi : J.IsIndepSet T) : T.card ≤ s := by
    let e : S ↪ Fin n := Function.Embedding.subtype _
    let U := T.map e
    have hu (z) (hz : z ∈ U) : z ∉ R := by
      obtain ⟨a,_,rfl⟩ := mem_map.mp hz
      exact mem_compl.mp a.property
    have miss {a z} (ha : a ∈ A) (hz : z ∈ U) (h : G.Adj a z) : False := by
      apply hu z hz
      apply mem_union_right
      rcases mem_insert.mp ha with rfl | h'
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)
      · have : a = y := mem_singleton.mp h'
        subst a
        exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr h)
    have hind : G.IsIndepSet (↑(A ∪ U) : Set (Fin n)) := by
      intro a ha' b hb hab h
      rcases mem_union.mp ha' with h1 | h1 <;> rcases mem_union.mp hb with h2 | h2
      · exact G.isIndepSet_neighborSet_of_triangleFree ht v (ha a h1) (ha b h2) hab h
      · exact miss h1 h2 h
      · exact miss h2 h1 h.symm
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp h1
        obtain ⟨b,hb',rfl⟩ := mem_map.mp h2
        exact hi ha hb' (fun he => hab (congrArg e he)) h
    have dis : Disjoint A U := disjoint_left.mpr fun z ha hz => hu z hz (mem_union_left _ ha)
    have h := hc _ hind
    rw [card_union_of_disjoint dis,hA,show U.card = T.card from card_map _] at h
    omega
  obtain ⟨f,hf,he⟩ := G11.triangle_finite_bound hs J hJ hcap
  rw [show Fintype.card (S : Set (Fin n)) = n-R.card by
    change Fintype.card S = _
    rw [Fintype.card_coe,show S = Rᶜ from rfl,card_compl,Fintype.card_fin]] at hf
  have hin : 2 * J.edgeFinset.card ≤ ∑ z ∈ S, G.degree z := by
    rw [← J.sum_degrees_eq_twice_card_edges,sum_subtype S (p := fun z => z ∈ S) (fun _ => Iff.rfl)]
    apply sum_le_sum
    intro z _
    rw [show J.degree z = _ from induced_degree_eq_card_filter G S z,
      ← G.card_neighborFinset_eq_degree]
    exact card_le_card fun a h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have hout := sum_le_sum (s := R) (f := fun _ => 2) (g := fun z => G.degree z) fun z _ => hd z
  rw [sum_const,smul_eq_mul] at hout
  have hsum := sum_add_sum_compl R (fun z => G.degree z)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  unfold S at hin
  exact ⟨_,_,hR,hf,by omega⟩

private theorem lift_pair {s n E t : Nat} (hs : s ≤ 13) (avg : 2*E < 3*n)
    (hf : Feasible (s+2) n E)
    (small : ∀ {d m}, d ≤ 1 → Feasible (s+1) (n-1-d) m → E < m)
    (two : ∀ {m}, Feasible (s+1) (n-1-2) m → t ≤ m)
    (last : ∀ {r f}, r ≤ 5 → (G11.triangleRow s)[n-r]? = some f → E < r + f)
    (upper : E ≤ t+4) : False := by
  obtain ⟨G,ht,hc,rfl⟩ := hf
  have hd (v : Fin n) : 2 ≤ G.degree v := by
    by_contra! h
    obtain ⟨m,hm,he⟩ := physical_degree_deletion G ht hc v
    have := small (by omega : G.degree v ≤ 1) hm
    omega
  have hv : ∃ v, G.degree v = 2 := by
    by_contra! h
    have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (f := fun _ => 3) (g := fun z => G.degree z)
      fun z _ => (show 3 ≤ G.degree z from by have := hd z; have := h z; omega)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  obtain ⟨v,hv⟩ := hv
  obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree v).trans hv)
  have hx : G.Adj v x := (G.mem_neighborFinset _ _).mp (by simp [hxy])
  have hy : G.Adj v y := (G.mem_neighborFinset _ _).mp (by simp [hxy])
  obtain ⟨m,hm,he⟩ := physical_degree_deletion G ht hc v
  rw [hv] at hm
  have hlow := two hm
  rw [hxy,sum_pair hne] at he
  obtain ⟨r,f,hr,hf,hE⟩ := pair_deletion hs G ht hc hd v x y hne hx hy (by omega)
  exact (last hr hf).not_ge hE

theorem lift5 {E : Nat} (hf : Feasible 5 14 E) : 20 ≤ E := by
  by_contra! h
  apply lift_pair (s:=3) (t:=15) (by decide) (by omega) hf _ _ _ (by omega)
  · intro d m hd hm
    obtain ⟨f,hf,hg⟩ := G11.triangle_covered (by decide : 4 ≤ 13) hm
    interval_cases d
    · change some 26 = some f at hf
      have := Option.some.inj hf
      omega
    · change some 20 = some f at hf
      have := Option.some.inj hf
      omega
  · intro m hm
    obtain ⟨f,hf,hg⟩ := G11.triangle_covered (by decide : 4 ≤ 13) hm
    change some 15 = some f at hf
    have := Option.some.inj hf
    omega
  · intro r f hr hf
    interval_cases r <;> change none = some f at hf <;> contradiction

theorem lift6 {E : Nat} (hf : Feasible 6 17 E) : 25 ≤ E := by
  by_contra! h
  apply lift_pair (s:=4) (t:=20) (by decide) (by omega) hf _ _ _ (by omega)
  · intro d m hd hm
    obtain ⟨f,hf,hg⟩ := G11.triangle_covered (by decide : 5 ≤ 13) hm
    interval_cases d
    · change some 31 = some f at hf
      have := Option.some.inj hf
      omega
    · change some 25 = some f at hf
      have := Option.some.inj hf
      omega
  · exact fun hm => lift5 hm
  · intro r f hr hf
    interval_cases r
    · change none = some f at hf
      contradiction
    · change none = some f at hf
      contradiction
    · change none = some f at hf
      contradiction
    · change none = some f at hf
      contradiction
    · change some 26 = some f at hf
      have := Option.some.inj hf
      omega
    · change some 20 = some f at hf
      have := Option.some.inj hf
      omega

#print axioms lift5
#print axioms lift6

end Erdos151.Order67.TriangleFloor
