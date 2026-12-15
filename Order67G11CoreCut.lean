import Order67G11CoreFacts

/-! A cut of fewer than eight edges can always be coloured after its two
sides. The cut edges are vertices of a triangle-free auxiliary graph. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {U : Finset (Fin n)}

private theorem remove_colour (core : Critical G Q) (x : Fin n) (hx : x ∈ active Q) :
    ∃ c, GoodEdgeColoring (Q.deleteIncidenceSet x) c := by
  apply core.minimal _ (Q.deleteIncidenceSet_le x)
  have lt : (Q.deleteIncidenceSet x).edgeFinset.card < Q.edgeFinset.card := by
    have := Q.card_edgeFinset_deleteIncidenceSet x
    have := Q.degree_le_card_edgeFinset (v:=x)
    have := core.positive x hx
    omega
  convert! lt using 1
  congr 3
  apply Subsingleton.elim

private theorem crossing (core : Critical G Q) (touch : ∃ z∈U, z∈active Q)
    (small : U.card < (active Q).card) :
    ∃ x∈U, ∃ y∉U, Q.Adj x y := by
  obtain ⟨p,hp,ha⟩ := touch
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨c,hc⟩ := remove_colour core q hq
  obtain ⟨d,hd⟩ := remove_colour core p ha
  by_contra! no
  have perm (x y : Fin n) (xy : Q.Adj x y) : x ∈ U ↔ y ∈ U :=
    ⟨fun hx => Classical.byContradiction fun hy => no x hx y hy xy,
      fun hy => Classical.byContradiction fun hx => no y hy x hx xy.symm⟩
  let f (x y : Fin n) := if x ∈ U ∧ y ∈ U then c x y else d x y
  apply core.no
  refine ⟨f,fun x y => by simp [f,and_comm,hc.1 x y,hd.1 x y],?_⟩
  intro x y z xy yz zx
  by_cases hx : x ∈ U
  · have hy := (perm x y xy).mp hx
    have hz := (perm y z yz).mp hy
    have ne {v : Fin n} (hv : v ∈ U) : v ≠ q := fun eq => out (eq ▸ hv)
    simpa [f,hx,hy,hz] using hc.2 x y z (deleteIncidenceSet_adj.mpr ⟨xy,ne hx,ne hy⟩)
      (deleteIncidenceSet_adj.mpr ⟨yz,ne hy,ne hz⟩) (deleteIncidenceSet_adj.mpr ⟨zx,ne hz,ne hx⟩)
  · have hy := mt (perm x y xy).mpr hx
    have hz := mt (perm y z yz).mpr hy
    have ne {v : Fin n} (hv : v ∉ U) : v ≠ p := fun eq => hv (eq.symm ▸ hp)
    simpa [f,hx,hy,hz] using hd.2 x y z (deleteIncidenceSet_adj.mpr ⟨xy,ne hx,ne hy⟩)
      (deleteIncidenceSet_adj.mpr ⟨yz,ne hy,ne hz⟩) (deleteIncidenceSet_adj.mpr ⟨zx,ne hz,ne hx⟩)

private noncomputable def shores (Q : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := Q.Adj x y ∧ (x ∈ U ↔ y ∈ U)
  symm.symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := fun _ h => h.1.ne rfl

private theorem shore_colour (core : Critical G Q) (x y : Fin n)
    (hx : x ∈ U) (hy : y ∉ U) (xy : Q.Adj x y) :
    ∃ c, GoodEdgeColoring (shores Q U) c := by
  have le : shores Q U ≤ Q := fun _ _ h => h.1
  apply core.minimal _ le
  apply card_lt_card
  refine ⟨edgeFinset_mono le,fun sub => ?_⟩
  have mem : s(x,y) ∈ Q.edgeFinset := by simpa using xy
  have ad : (shores Q U).Adj x y := by simpa using sub mem
  exact hy (ad.2.mp hx)

private noncomputable def cuts (Q : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Finset (Σ _a : Fin n, Fin n) :=
  U.sigma fun x => Q.neighborFinset x \ U

private theorem cut_adj (e : ↥(cuts Q U)) : Q.Adj e.val.1 e.val.2 :=
  (Q.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_sigma.mp e.property).2).1

private def cut_rel (Q : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    SimpleGraph ↥(cuts Q U) where
  Adj e f := e.val.1 = f.val.1 ∧ Q.Adj e.val.2 f.val.2 ∨
    e.val.2 = f.val.2 ∧ Q.Adj e.val.1 f.val.1
  symm.symm := by
    rintro e f (⟨eq,h⟩|⟨eq,h⟩)
    · exact Or.inl ⟨eq.symm,h.symm⟩
    · exact Or.inr ⟨eq.symm,h.symm⟩
  loopless.irrefl := by
    rintro _ (⟨_,h⟩|⟨_,h⟩) <;> exact h.ne rfl

private theorem cut_free (core : Critical G Q) (U : Finset (Fin n)) :
    (cut_rel Q U).CliqueFree 3 := by
  have four {v a b c : Fin n} (vA : Q.Adj v a) (vB : Q.Adj v b) (vC : Q.Adj v c)
      (ab : Q.Adj a b) (ac : Q.Adj a c) (bc : Q.Adj b c) : False := by
    apply core.four _ ((is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩).insert (a:=v) ?_)
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  intro T hT
  obtain ⟨e,f,g,ef,eg,fg,_⟩ := is3Clique_iff.mp hT
  have he := cut_adj e
  have hf := cut_adj f
  have hg := cut_adj g
  rcases ef with ⟨a,p⟩|⟨a,p⟩ <;> rcases eg with ⟨b,q⟩|⟨b,q⟩ <;> rcases fg with ⟨c,r⟩|⟨c,r⟩
  · exact four he (a.symm ▸ hf) (b.symm ▸ hg) p q r
  · exact r.ne (a.symm.trans b)
  · exact q.ne (a.trans c)
  · exact p.ne (b.trans c.symm)
  · exact p.ne (b.trans c.symm)
  · exact q.ne (a.trans c)
  · exact r.ne (a.symm.trans b)
  · exact four he.symm (a.symm ▸ hf.symm) (b.symm ▸ hg.symm) p q r

private def cutLabel (c : Fin n → Fin n → Bool) (e f : ↥(cuts Q U)) : Bool :=
  if e.val.1 = f.val.1 then c e.val.2 f.val.2 else c e.val.1 f.val.1

private theorem cut_spokes (core : Critical G Q) (small : (cuts Q U).card ≤ 7)
    (c : Fin n → Fin n → Bool) (hc : GoodEdgeColoring (shores Q U) c) :
    ∃ d : ↥(cuts Q U) → Bool, ∀ e f, (cut_rel Q U).Adj e f →
      ¬ (d e = cutLabel c e f ∧ d f = cutLabel c e f) := by
  let ix := Fintype.equivFin ↥(cuts Q U)
  let L := (cut_rel Q U).comap ix.symm
  have tri : L.CliqueFree 3 :=
    (cut_free core U).comap (SimpleGraph.Iso.comap ix.symm _).toCopy.isContained
  have bound : Fintype.card ↥(cuts Q U) ≤ 7 := by simpa using small
  have sym (e f : ↥(cuts Q U)) : cutLabel c e f = cutLabel c f e := by
    by_cases h : e.val.1=f.val.1
    · simp only [cutLabel,if_pos h,if_pos h.symm,hc.1 e.val.2 f.val.2]
    · simp only [cutLabel,if_neg h,if_neg (Ne.symm h),hc.1 e.val.1 f.val.1]
  obtain ⟨d,hd⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 _
    L bound tri (fun x y => cutLabel c (ix.symm x) (ix.symm y)) (fun _ _ => sym _ _)
  refine ⟨fun e => d (ix e),?_⟩
  intro e f adj
  have edge : L.Adj (ix e) (ix f) := by
    change (cut_rel Q U).Adj (ix.symm (ix e)) (ix.symm (ix f))
    simpa only [Equiv.symm_apply_apply] using adj
  simpa only [Equiv.symm_apply_apply] using hd _ _ edge

/-- A nontrivial partition of the support has at least eight crossing edges.
When there are fewer, a colouring of the two shores extends by the link
extension theorem on the triangle-free graph of crossing edges. -/
theorem Critical.cut_eight (core : Critical G Q) (U : Finset (Fin n))
    (touch : ∃ z ∈ U, z ∈ active Q) (small : U.card < (active Q).card) :
    8 ≤ ∑ v ∈ U, (Q.neighborFinset v \ U).card := by
  obtain ⟨p,hp,q,hq,pq⟩ := crossing core touch small
  obtain ⟨c,hc⟩ := shore_colour core p q hp hq pq
  by_contra! few
  have bound : (cuts Q U).card ≤ 7 := by
    rw [cuts,card_sigma]
    omega
  obtain ⟨d,hd⟩ := cut_spokes core bound c hc
  let edge (x y : Fin n) (hx : x ∈ U) (hy : y ∉ U) (xy : Q.Adj x y) : ↥(cuts Q U) :=
    ⟨⟨x,y⟩,mem_sigma.mpr ⟨hx,mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ _).mpr xy,hy⟩⟩⟩
  let f (x y : Fin n) :=
    if h : x ∈ U ∧ y ∉ U ∧ Q.Adj x y then d (edge x y h.1 h.2.1 h.2.2) else c x y
  let co (x y : Fin n) := if x ∈ U then f x y else if y ∈ U then f y x else c x y
  have sym (x y : Fin n) : co x y = co y x := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [co,f,hx,hy,hc.1 x y]
  have same (x y : Fin n) (h : x ∈ U ↔ y ∈ U) : co x y = c x y := by
    by_cases hx : x ∈ U
    · simp [co,f,hx,h.mp hx]
    · simp [co,hx,mt h.mpr hx]
  have cross (x y : Fin n) (hx : x ∈ U) (hy : y ∉ U) (xy : Q.Adj x y) :
      co x y = d (edge x y hx hy xy) := by
    simp only [co,if_pos hx,f,dif_pos (show x ∈ U ∧ y ∉ U ∧ Q.Adj x y from ⟨hx,hy,xy⟩)]
  have inside (x y z : Fin n) (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (hx : x ∈ U) (hy : y ∉ U) (hz : z ∉ U) :
      ¬ (co x y = co y z ∧ co y z = co z x) := by
    rw [sym z x,cross x y hx hy xy,cross x z hx hz zx.symm,same y z (by simp [hy,hz])]
    intro eq
    exact hd (edge x y hx hy xy) (edge x z hx hz zx.symm) (Or.inl ⟨rfl,yz⟩)
      ⟨by simpa [cutLabel,edge] using eq.1,by simpa [cutLabel,edge] using eq.2.symm⟩
  have outside (x y z : Fin n) (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (hx : x ∉ U) (hy : y ∈ U) (hz : z ∈ U) :
      ¬ (co x y = co y z ∧ co y z = co z x) := by
    rw [sym x y,cross y x hy hx xy.symm,cross z x hz hx zx,same y z (by simp [hy,hz])]
    intro eq
    exact hd (edge y x hy hx xy.symm) (edge z x hz hx zx) (Or.inr ⟨rfl,yz⟩)
      ⟨by simpa [cutLabel,edge,yz.ne] using eq.1,by simpa [cutLabel,edge,yz.ne] using eq.2.symm⟩
  have old (x y z : Fin n) (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (h : x ∈ U ↔ y ∈ U) (i : y ∈ U ↔ z ∈ U) :
      ¬ (co x y = co y z ∧ co y z = co z x) := by
    rw [same x y h,same y z i,same z x (h.trans i).symm]
    exact hc.2 x y z ⟨xy,h⟩ ⟨yz,i⟩ ⟨zx,(h.trans i).symm⟩
  apply core.no
  refine ⟨co,sym,?_⟩
  rintro x y z xy yz zx ⟨a,b⟩
  have c' := (a.trans b).symm
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases hz : z ∈ U
  · exact old x y z xy yz zx (by simp [hx,hy]) (by simp [hy,hz]) ⟨a,b⟩
  · exact outside z x y zx xy yz hz hx hy ⟨c',a⟩
  · exact outside y z x yz zx xy hy hz hx ⟨b,c'⟩
  · exact inside x y z xy yz zx hx hy hz ⟨a,b⟩
  · exact outside x y z xy yz zx hx hy hz ⟨a,b⟩
  · exact inside y z x yz zx xy hy hz hx ⟨b,c'⟩
  · exact inside z x y zx xy yz hz hx hy ⟨c',a⟩
  · exact old x y z xy yz zx (by simp [hx,hy]) (by simp [hy,hz]) ⟨a,b⟩

#print axioms Critical.cut_eight

end Erdos151.Order67.G11Core
