import Order67G11CoreFacts

/-! A Ramsey core has at least six vertices outside each closed neighbourhood.
The argument uses a two-colouring of the edges built from a partition into
two triangle-free classes after omitting a single vertex. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring G14
open scoped Classical

variable {n : Nat} {Q G : SimpleGraph (Fin n)}

private theorem no_common (h4 : Q.CliqueFree 4) {x a b c : Fin n}
    (ab : Q.Adj a b) (bc : Q.Adj b c) (ca : Q.Adj c a)
    (xa : Q.Adj x a) (xb : Q.Adj x b) (xc : Q.Adj x c) : False :=
  no_adj_on_common_pair h4 ab xa.symm xb.symm ca.symm bc xc

/-- Colour edges at x red, edges within either class blue, and crossing
edges red except those inside the neighbourhood of x. -/
theorem good_after_one (h4 : Q.CliqueFree 4) (x : Fin n) (side : Fin n → Bool)
    (split : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → Q.Adj a b → Q.Adj b c → Q.Adj c a →
      side a = side b → side b = side c → False) :
    ∃ co, GoodEdgeColoring Q co := by
  let co (a b : Fin n) := decide
    (a = x ∨ b = x ∨ (side a ≠ side b ∧ ¬ (Q.Adj x a ∧ Q.Adj x b)))
  have root {a b} (xa : Q.Adj x a) (xb : Q.Adj x b) :
      co x a = true ∧ co b x = true ∧ co a b = false := by
    simp [co,xa.ne.symm,xb.ne.symm,xa,xb]
  have cross {a b} (ax : a ≠ x) (bx : b ≠ x) (red : co a b = true) :
      side a ≠ side b := by
    simp only [co,decide_eq_true_eq,ax,bx,false_or] at red
    exact red.1
  have blue {a b} (c : co a b = false) (ne : side a ≠ side b) :
      Q.Adj x a ∧ Q.Adj x b := by
    by_contra h
    exact Bool.noConfusion (c.symm.trans (decide_eq_true (Or.inr (Or.inr ⟨ne,h⟩))))
  refine ⟨co,?_,?_⟩
  · intro a b
    simp only [co]
    congr 1
    exact propext (by rw [ne_comm (a:=side a),and_comm (a:=Q.Adj x a)]; tauto)
  · rintro a b c ab bc ca ⟨e,f⟩
    by_cases ax : a=x
    · subst a
      obtain ⟨p,_,q⟩ := root ab ca.symm
      simp [p,q] at e
    by_cases bx : b=x
    · subst b
      obtain ⟨p,_,q⟩ := root bc ab.symm
      simp [p,q] at f
    by_cases cx : c=x
    · subst c
      obtain ⟨p,_,q⟩ := root ca bc.symm
      exact Bool.noConfusion (q.symm.trans ((e.trans f).trans p))
    cases h : co a b with
    | true =>
      have p := cross ax bx h
      have q := cross bx cx (e.symm.trans h)
      have r := cross cx ax ((e.trans f).symm.trans h)
      have impossible : ∀ x y z : Bool, x ≠ y → y ≠ z → z ≠ x → False := by decide
      exact impossible _ _ _ p q r
    | false =>
      have p := blue h
      have q := blue (e.symm.trans h)
      have r := blue ((e.trans f).symm.trans h)
      apply no_common h4 ab bc ca (x:=x)
      · by_contra ha
        exact split a b c ax bx cx ab bc ca
          (Classical.byContradiction fun ne => ha (p ne).1)
          ((Classical.byContradiction fun ne => ha (p ne).1 : side a = side b).symm.trans
            (Classical.byContradiction fun ne => ha (r (Ne.symm ne)).2))
      · by_contra hb
        exact split a b c ax bx cx ab bc ca
          (Classical.byContradiction fun ne => hb (p ne).2) (Classical.byContradiction fun ne => hb (q ne).1)
      · by_contra hc
        apply split a b c ax bx cx ab bc ca
        · exact (show side c = side a from Classical.byContradiction fun ne => hc (r ne).1).symm.trans
            (Classical.byContradiction fun ne => hc (q (Ne.symm ne)).2)
        · exact Classical.byContradiction fun ne => hc (q ne).2

/-- If every vertex misses some triangle on R, then R has at least six vertices. -/
theorem six_of_avoiding_triangles (h4 : Q.CliqueFree 4) (R : Finset (Fin n))
    (v : Fin n) (avoid : ∀ x, ∃ T : Finset (Fin n), T ⊆ R ∧ Q.IsNClique 3 T ∧ x ∉ T) :
    6 ≤ R.card := by
  by_contra! small
  have meet {a b c} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : Q.Adj a b) (ac : Q.Adj a c) (bc : Q.Adj b c)
      {T : Finset (Fin n)} (sub : T ⊆ R) (tri : Q.IsNClique 3 T) (na : a ∉ T) : b ∈ T := by
    by_contra nb
    have eq : insert a (insert b T) = R := by
      apply eq_of_subset_of_card_le
      · exact insert_subset ha (insert_subset hb sub)
      · rw [card_insert_of_notMem (by simp [ab.ne,na]),card_insert_of_notMem nb,tri.2]
        omega
    have ct : c ∈ T := by
      rw [← eq] at hc
      simpa [ac.ne.symm,bc.ne.symm] using hc
    have all (z) (hz : z ∈ R) (ne : z ≠ c) : Q.Adj c z := by
      rw [← eq] at hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ac.symm
      rcases mem_insert.mp hz with rfl | hz
      · exact bc.symm
      exact tri.1 ct hz ne.symm
    obtain ⟨U,su,tu,cu⟩ := avoid c
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := is3Clique_iff.mp tu
    simp only [insert_subset_iff,singleton_subset_iff] at su
    simp only [mem_insert,mem_singleton,not_or] at cu
    exact no_common h4 ij jk ik.symm (all i su.1 (Ne.symm cu.1))
      (all j su.2.1 (Ne.symm cu.2.1)) (all k su.2.2 (Ne.symm cu.2.2))
  obtain ⟨A,sa,ta,_⟩ := avoid v
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp ta
  simp only [insert_subset_iff,singleton_subset_iff] at sa
  obtain ⟨B,sb,tb,na⟩ := avoid a
  have hb := meet sa.1 sa.2.1 sa.2.2 ab ac bc sb tb na
  have hc := meet sa.1 sa.2.2 sa.2.1 ac ab bc.symm sb tb na
  obtain ⟨d,hd,hne⟩ : ∃ d ∈ B, d ∉ ({b,c} : Finset (Fin n)) := by
    by_contra! h
    have h' := card_le_card (show B ⊆ {b,c} from fun z hz => h z hz)
    rw [tb.2] at h'
    simp [bc.ne] at h'
  simp only [mem_insert,mem_singleton,not_or] at hne
  have bd := tb.1 hb hd (Ne.symm hne.1)
  have cd := tb.1 hc hd (Ne.symm hne.2)
  obtain ⟨C,sc,tc,nb⟩ := avoid b
  have ha := meet sa.2.1 sa.1 sa.2.2 ab.symm bc ac sc tc nb
  have hd' := meet sa.2.1 (sb hd) sa.2.2 bd bc cd.symm sc tc nb
  exact no_common h4 ab bc ac.symm (tc.1 hd' ha (fun h => na (h ▸ hd))) bd.symm cd.symm

theorem Critical.degree_add_seven (core : Critical G Q) (v : Fin n) :
    Q.degree v + 7 ≤ (active Q).card := by
  by_cases hv : v ∈ active Q
  · let R := active Q \ insert v (Q.neighborFinset v)
    have avoid (x : Fin n) : ∃ T, T ⊆ R ∧ Q.IsNClique 3 T ∧ x ∉ T := by
      by_contra h
      apply core.no
      apply good_after_one core.four x (fun z => decide (Q.Adj v z))
      intro a b c ax bx cx ab bc ca p q
      have e : Q.Adj v a ↔ Q.Adj v b := by simpa using p
      have f : Q.Adj v b ↔ Q.Adj v c := by simpa using q
      by_cases va : Q.Adj v a
      · exact no_common core.four ab bc ca va (e.mp va) (f.mp (e.mp va))
      have vb := mt e.mpr va
      have vc := mt f.mpr vb
      have av : a ≠ v := fun he => vb (he ▸ ab)
      have bv : b ≠ v := fun he => vc (he ▸ bc)
      have cv : c ≠ v := fun he => va (he ▸ ca)
      apply h
      refine ⟨{a,b,c},?_,is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩,by simp [ax.symm,bx.symm,cx.symm]⟩
      simp [R,insert_subset_iff,active_of_adj ca,active_of_adj ab,active_of_adj bc,av,bv,cv,va,vb,vc]
    have h := six_of_avoiding_triangles core.four R v avoid
    have sub : insert v (Q.neighborFinset v) ⊆ active Q :=
      insert_subset hv (fun z hz => active_of_adj ((Q.mem_neighborFinset _ _).mp hz))
    unfold R at h
    rw [card_sdiff_of_subset sub,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree] at h
    omega
  · have h := core.order
    simp [active] at hv
    omega

theorem Critical.sixteen (core : Critical G Q) : 16 ≤ (active Q).card := by
  obtain ⟨v,_,hv⟩ := core.large
  have := core.degree_add_seven v
  omega

#print axioms good_after_one
#print axioms Critical.degree_add_seven
#print axioms Critical.sixteen
end Erdos151.Order67.G11Core
