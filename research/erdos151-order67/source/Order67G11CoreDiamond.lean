import Order67G11CoreDiamondAssign
import Order67G11CoreDiamondColour
import Order67G11CoreDiamondCases

/-! An edge between two degree-eight vertices cannot lie in two
triangles all of whose vertices have degree eight. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {x y z w : Fin n}

namespace Diamond

theorem start (core : Critical G Q) (hx : Q.degree x = 8)
    (O : Fin n → Prop) (out : ∀ u, O u → u ≠ x) : ∃ c, Partial Q O c := by
  have lt : (Q.deleteIncidenceSet x).edgeFinset.card < Q.edgeFinset.card := by
    have := Q.card_edgeFinset_deleteIncidenceSet x
    have := Q.degree_le_card_edgeFinset (v:=x)
    omega
  obtain ⟨c,hc⟩ := core.minimal _ (Q.deleteIncidenceSet_le x) (by
    convert! lt using 1; congr 3; apply Subsingleton.elim)
  have keep {a b} (oa : O a) (ob : O b) (ab : Q.Adj a b) :
      (Q.deleteIncidenceSet x).Adj a b := deleteIncidenceSet_adj.mpr ⟨ab,out _ oa,out _ ob⟩
  refine ⟨c,hc.1,?_⟩
  intro a b d oa ob od ab bd da
  have ne := hc.2 a b d (keep oa ob ab) (keep ob od bd) (keep od oa da)
  rw [ok,Bool.or_eq_true,bne_iff_ne,bne_iff_ne]
  exact not_and_or.mp ne

theorem finish {O : Fin n → Prop} {co : Fin n → Fin n → Bool}
    (all : ∀ v, O v) (hc : Partial Q O co) : GoodEdgeColoring Q co := by
  refine ⟨hc.1,?_⟩
  rintro u v w uv vw wu ⟨a,b⟩
  have e := hc.2 u v w (all u) (all v) (all w) uv vw wu
  simp [ok,a,b] at e

theorem impossible (d : Instance) (core : Critical G Q)
    (dx : Q.degree x = 8) (dy : Q.degree y = 8) (dz : Q.degree z = 8) (dw : Q.degree w = 8)
    (xy : Q.Adj x y) (xz : Q.Adj x z) (xw : Q.Adj x w)
    (yz : Q.Adj y z) (yw : Q.Adj y w) (ne : z ≠ w) : False := by
  let O (v : Fin n) := v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ w
  have miss : ¬Q.Adj z w := no_adj_on_common_pair core.four xy xz yz xw yw
  obtain ⟨c,hc⟩ := start core dx O (fun _ h => h.1)
  have ox (v) (h : Q.Adj x v) : O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w := by simp [O,h.ne.symm]
  have oy (v) (h : Q.Adj y v) : O v ↔ v ≠ x ∧ v ≠ z ∧ v ≠ w := by simp [O,h.ne.symm]
  have oz (v) (h : Q.Adj z v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vw : v ≠ w := fun e => miss (e ▸ h)
    simp [O,h.ne.symm,vw]
  have ow (v) (h : Q.Adj w v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vz : v ≠ z := fun e => miss (e ▸ h.symm)
    simp [O,h.ne.symm,vz]
  obtain ⟨A,ha,fx⟩ := get_center d core dx dy dz dw xy xz xw yz yw ne ox c hc.1
  obtain ⟨D,hd,fy⟩ := get_center d core dy dx dz dw xy.symm yz yw xz xw ne oy c hc.1
  obtain ⟨L,hl,fz⟩ := get_leaf d core dx dy dz xy xz yz oz c hc.1
  obtain ⟨M,hm,fw⟩ := get_leaf d core dx dy dw xy xw yw ow c hc.1
  obtain ⟨u,hu,v,hv,t,ht,s,hs,r,p,q,a,b,central,zok,wok⟩ :=
    combine d.centerOK' d.leafOK' ha hd hl hm
  obtain ⟨f,xf,fc,f1,f3⟩ := fx u hu
  obtain ⟨g,yg,gc,g1,g3⟩ := fy v hv
  obtain ⟨h,zh,h0,h2⟩ := fz t ht
  obtain ⟨k,wk,k0,k2⟩ := fw s hs
  have pair : Pair Q O x y f g r := by
    intro i oi xi yi
    rw [fc i (mem_common oi xi yi),
      gc i (mem_common oi yi xi)]
    exact central
  simp only [joins,Bool.and_eq_true] at zok wok
  obtain ⟨⟨⟨⟨pz,zx⟩,zx'⟩,zy⟩,zy'⟩ := zok
  obtain ⟨⟨⟨⟨pw,wx⟩,wx'⟩,wy⟩,wy'⟩ := wok
  obtain ⟨co,hco⟩ := assemble hc xf yg zh wk pair (applyPair h0 f1 zx zx') (applyPair h2 g1 zy zy')
    pz (applyPair k0 f3 wx wx') (applyPair k2 g3 wy wy') pw miss
  apply core.no
  refine ⟨co,finish ?_ hco⟩
  intro i
  simp only [grow,O]
  tauto

def certificate : Instance :=
  ⟨stripes,centres,leaves,blockers,bank_valid,center_valid,leaf_valid,by
    intro y hy
    simp only [Excess.allowed8,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact link0
    · exact link1
    · exact link2
    · exact link3
    · exact link4
    · exact link5
    · exact link6⟩

end Diamond

theorem Critical.no_all_light_diamond (core : Critical G Q) {x y z w : Fin n}
    (dx : Q.degree x = 8) (dy : Q.degree y = 8) (dz : Q.degree z = 8) (dw : Q.degree w = 8)
    (xy : Q.Adj x y) (xz : Q.Adj x z) (xw : Q.Adj x w)
    (yz : Q.Adj y z) (yw : Q.Adj y w) (ne : z ≠ w) : False :=
  Diamond.impossible Diamond.certificate core dx dy dz dw xy xz xw yz yw ne

#print axioms Critical.no_all_light_diamond
end Erdos151.Order67.G11Core
