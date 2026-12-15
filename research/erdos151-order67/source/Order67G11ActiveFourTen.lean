import Order67G11ActiveFourTwo

/-! An eight-vertex triangle-free link of minimum degree two which
has no cut leaving at most one edge must have at least ten edges. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

variable {V : Type} [Fintype V] {L : SimpleGraph V}

private theorem four_expensive (bad : ¬ DegreeEight.NearBipartite L)
    (lo : ∀ v, 2 ≤ L.degree v) (A : Finset V) (ind : L.IsIndepSet A) (size : 4 ≤ A.card) :
    10 ≤ L.edgeFinset.card := by
  let hits (e : Sym2 V) := A.filter (fun x => x ∈ e)
  let out := L.edgeFinset.filter fun e => (hits e).card = 0
  have count : (∑ x ∈ A, L.degree x) = ∑ e ∈ L.edgeFinset, (hits e).card := by
    simp only [hits,← L.card_incidenceFinset_eq_degree,L.incidenceFinset_eq_filter,card_filter]
    exact sum_comm
  have one (e : Sym2 V) (he : e ∈ L.edgeFinset) : (hits e).card ≤ 1 := by
    rcases e with ⟨v,w⟩
    have vw : L.Adj v w := mem_edgeFinset.mp he
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨am,ae⟩ := mem_filter.mp ha
    obtain ⟨bm,be⟩ := mem_filter.mp hb
    simp only [Sym2.mem_iff] at ae be
    rcases ae with rfl|rfl <;> rcases be with rfl|rfl
    · rfl
    · exact (ind am bm vw.ne vw).elim
    · exact (ind bm am vw.ne vw).elim
    · rfl
  have tally : (∑ x ∈ A, L.degree x) + out.card = L.edgeFinset.card := by
    rw [count,show out.card = ∑ e ∈ L.edgeFinset, if (hits e).card = 0 then 1 else 0 from card_filter _ _,
      ← sum_add_distrib]
    calc
      _ = ∑ _e ∈ L.edgeFinset, 1 := by
        refine sum_congr rfl fun e he => ?_
        have := one e he
        split <;> omega
      _ = _ := by simp
  have outside : 2 ≤ out.card := by
    by_contra! few
    have ae (a b) (ab : L.Adj a b) (same : decide (a ∈ A) = decide (b ∈ A)) :
        s(a,b) ∈ out := by
      rw [decide_eq_decide] at same
      have ha : a ∉ A := fun h => ind h (same.mp h) ab.ne ab
      have hb : b ∉ A := fun h => ha (same.mpr h)
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr ab,by simp [hits,filter_eq_empty_iff];grind⟩
    apply bad
    obtain ⟨a,_⟩ := card_pos.mp (show 0 < A.card by omega)
    by_cases ex : out.Nonempty
    · obtain ⟨⟨x,y⟩,hxy⟩ := ex
      refine ⟨fun u => decide (u ∈ A),x,y,fun u v uv h => ?_⟩
      exact Sym2.eq_iff.mp (card_le_one.mp (by omega : out.card ≤ 1) _ (ae u v uv h) _ hxy)
    exact ⟨fun u => decide (u ∈ A),a,a,fun u v uv h => (ex ⟨_,ae u v uv h⟩).elim⟩
  have low := sum_le_sum (s:=A) (fun v _ => lo v)
  rw [sum_const,smul_eq_mul] at low
  omega

omit [Fintype V] in
private theorem two_free (tri : L.CliqueFree 3) (A : Finset V) (sz : 3 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ¬L.Adj a b := by
  by_contra! h
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq sz
  exact tri B ⟨fun _ a _ b ne => h _ (sub a) _ (sub b) ne,card⟩

theorem ten_link_edges (order : Fintype.card V = 8) (tri : L.CliqueFree 3)
    (bad : ¬DegreeEight.NearBipartite L) (lo : ∀ v, 2 ≤ L.degree v) : 10 ≤ L.edgeFinset.card := by
  by_contra! small
  have alpha (T : Finset V) (ht : L.IsIndepSet T) : T.card ≤ 3 :=
    le_of_not_gt fun c => small.not_ge (four_expensive bad lo T ht c)
  have indep (x) : L.IsIndepSet (L.neighborFinset x) := by
    intro u hu v hv _ uv
    exact tri _ (is3Clique_triple_iff.mpr ⟨(L.mem_neighborFinset _ _).mp hu,
      (L.mem_neighborFinset _ _).mp hv,uv⟩)
  have hi (x) : L.degree x ≤ 3 := by
    simpa using alpha _ (indep x)
  let H := univ.filter fun x => 3 ≤ L.degree x
  have hm (x) : x ∈ H ↔ 3 ≤ L.degree x := by simp [H]
  have cnt : H.card ≤ 2 := by
    have step (v) (_ : v ∈ univ) : 2 + (if 3 ≤ L.degree v then 1 else 0) ≤ L.degree v := by
      have := lo v
      split <;> omega
    have h := sum_le_sum step
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,order,← card_filter,
      L.sum_degrees_eq_twice_card_edges] at h
    unfold H; omega
  have needed (v) (nv : v ∉ H) : ∃ y ∈ H, L.Adj v y := by
    by_contra! none
    have dv : (L.neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree];rw [hm] at nv;have := lo v;omega
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp dv
    have va := (L.mem_neighborFinset _ _).mp (show a ∈ L.neighborFinset v by simp [eq])
    have vb := (L.mem_neighborFinset _ _).mp (show b ∈ L.neighborFinset v by simp [eq])
    have nab : ¬ L.Adj a b := fun e => tri _ (is3Clique_triple_iff.mpr ⟨va,vb,e⟩)
    let W := L.neighborFinset a ∪ L.neighborFinset b
    have wc : W.card ≤ 3 := by
      have ca : L.degree a < 3 := lt_of_not_ge (fun h => none a ((hm a).mpr h) va)
      have cb : L.degree b < 3 := lt_of_not_ge (fun h => none b ((hm b).mpr h) vb)
      have h := card_union_add_card_inter (L.neighborFinset a) (L.neighborFinset b)
      rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
      have h' : 0 < (L.neighborFinset a ∩ L.neighborFinset b).card :=
        card_pos.mpr ⟨v,by simp [va.symm,vb.symm]⟩
      unfold W; omega
    let U := univ \ (W ∪ {a,b})
    have uc : 3 ≤ U.card := by
      have h := card_union_le W {a,b}
      rw [show ({a,b} : Finset V).card = 2 by simp [ab]] at h
      unfold U; rw [card_sdiff_of_subset (subset_univ _),card_univ,order];omega
    obtain ⟨c,hc,d,hd,cd,ncd⟩ := two_free tri U uc
    simp [U,W] at hc hd
    have free : L.IsIndepSet ({a,b,c,d} : Finset V) := by
      intro u hu w hw ne e
      simp at hu hw
      have f := e.symm
      grind
    have z := alpha _ free
    simp [ab,cd,show a ≠ c by grind,show a ≠ d by grind,show b ≠ c by grind,show b ≠ d by grind] at z
  have hp : H.Nonempty := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ,order]; decide)
    by_cases hx : x ∈ H
    · exact ⟨x,hx⟩
    obtain ⟨y,m,_⟩ := needed x hx
    exact ⟨y,m⟩
  obtain ⟨x,hx⟩ := hp
  have sub : Hᶜ ⊆ H.biUnion (fun v => L.neighborFinset v) := by
    intro v hv
    obtain ⟨y,hy,vy⟩ := needed v (mem_compl.mp hv)
    exact mem_biUnion.mpr ⟨y,hy,(L.mem_neighborFinset _ _).mpr vy.symm⟩
  have unc := card_biUnion_le (s:=H) (t:=fun v => L.neighborFinset v)
  have cap := unc.trans (sum_le_sum (s:=H) (fun y _ => (L.card_neighborFinset_eq_degree y).trans_le (hi y)))
  rw [sum_const,smul_eq_mul] at cap
  have size : Hᶜ.card = 8-H.card := by rw [card_compl,order]
  have cc := (card_le_card sub).trans cap
  have exact' := eq_of_subset_of_card_le sub (by omega)
  have two : H.card = 2 := by omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
  rw [eq] at exact'
  have split : ({a,b} : Finset V)ᶜ = L.neighborFinset a ∪ L.neighborFinset b := by
    simpa using exact'
  have dis : Disjoint (L.neighborFinset a) (L.neighborFinset b) := by
    rw [← card_union_eq_card_add_card,← split,card_compl,order,card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
    have da := (hm a).mp (by simp [eq])
    have db := (hm b).mp (by simp [eq])
    have ha := hi a
    have hb := hi b
    simp [ab];omega
  have bn : b ∉ L.neighborFinset a := by
    intro hb
    have z := mem_union_left (L.neighborFinset b) hb
    simp [← split] at z
  have free : L.IsIndepSet (insert b (L.neighborFinset a) : Finset V) := by
    intro u hu v hv ne uv
    simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hu hv
    rcases hu with rfl|mu <;> rcases hv with rfl|mv
    · exact ne rfl
    · exact disjoint_left.mp dis mv ((L.mem_neighborFinset _ _).mpr uv)
    · exact disjoint_left.mp dis mu ((L.mem_neighborFinset _ _).mpr uv.symm)
    · exact indep _ mu mv ne uv
  have z := alpha _ free
  rw [card_insert_of_notMem bn,card_neighborFinset_eq_degree] at z
  have da := (hm a).mp (by simp [eq])
  omega

#print axioms ten_link_edges
end Erdos151.Order67.G11Core
