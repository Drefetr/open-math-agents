import order67_lean.master.SmallScreenDiamond
import order67_lean.failure65.Two
import Batteries.Tactic.OpenPrivate

/-! A diamond of four free eights in a minimal failed prescription
can be restored without changing any prescribed edge. The four-star
construction follows R13.Diamond, using the checked SmallScreenDiamond
tables only at the four free vertices. In the absence of global
minimality the required codegree inequalities come from the two-star
restoration for free vertices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Failure LowerDensity
open private eightMaps find_map diagram numberEight stars checked_stars
  from order67_lean.master.SmallScreenDiamond

namespace PrescribedDiamond
open R13.Diamond
variable {Q : Host} {X O : Set67} {x y z w : V}

private theorem chart_at (m : Critical Q X) (hx : free Q X x) (dx : degree Q x = 8) :
    ∃ ch : Chart Q x, localOK stars.bank stars.X stars.Z ch.R = true := by
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 m.four ⟨m.eight hx, m.strong hx⟩
    (fun _ e => m.two hx.2 e) (small_census _ (by omega) (by omega))
  let chart : PathRank.Frame Q x c.rows := by
    exact ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
  have sz : c.rows.length = 8 := (chart.chart (fun _ => False) [] []).size.trans dx
  have z := List.all_eq_true.mp find_map c hc
  simp only [sz,bne_self_eq_false,Bool.false_or] at z
  obtain ⟨b,hb,t⟩ := List.any_eq_true.mp z
  have e := eq_of_beq t
  have frame : Ten.Frame Q x b.row.rows := e.symm ▸ a
  have recoded := numberEight b hb frame
  rw [← e] at sz
  rw [sz] at recoded
  obtain ⟨f,adj,onto,inj,row⟩ := recoded
  exact ⟨⟨f,adj,onto,fun h => inj h,diagram b,fun {i j} => row i j⟩,checked_stars b hb⟩
private theorem port_degree (m : Critical Q X) (ch : Chart Q x)
    (hx : free Q X x) (dx : degree Q x = 8) (i : I)
    (hi : free Q X (ch.f i)) (di : degree Q (ch.f i) = 8) : deg ch.R i ≤ 3 :=
  (ch.degree_eq i).symm ▸ m.light_codegree hx hi (ch.adj i) dx di

private theorem center (m : Critical Q X)
    (hx : free Q X x) (hy : free Q X y) (hz : free Q X z) (hw : free Q X w)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8) (dw : degree Q w = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (xw : Q.adj x w)
    (yz : Q.adj y z) (yw : Q.adj y w) (ne : z ≠ w)
    (ext : ∀ v, Q.adj x v → (O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w))
    (c : V → V → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ stars.X, ∀ a ∈ L, CenterRow Q O x y z w c a := by
  obtain ⟨ch,test⟩ := chart_at m hx dx
  obtain ⟨i,rfl⟩ := ch.onto y xy
  obtain ⟨j,rfl⟩ := ch.onto z xz
  obtain ⟨k,rfl⟩ := ch.onto w xw
  have outside : Exterior ch [i,j,k] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [chart_eq ch]
  have di := port_degree m ch hx dx i hy dy
  have dj := port_degree m ch hx dx j hz dz
  have dk := port_degree m ch hx dx k hw dw
  have jk : j ≠ k := ne ∘ congrArg ch.f
  have top := (checked stars ch test i j yz di dj).2 k jk yw dk
  have pi := (port_count (D:=[i,j,k]) di (by simp : j ∈ [i,j,k])
    (ch.edges.mpr yz)).2 k (by simp) jk (ch.edges.mpr yw)
  have pj := (port_count (D:=[i,j,k]) dj (by simp : i ∈ [i,j,k]) (ch.edges.mpr (Q.symm yz))).1
  have pk := (port_count (D:=[i,j,k]) dk (by simp : i ∈ [i,j,k]) (ch.edges.mpr (Q.symm yw))).1
  obtain ⟨L,hL,u⟩ := actual_shape stars.bankOK' outside (unique_zero pi)
    (by intro a t h; obtain ⟨l,_,e⟩ := List.mem_map.mp h; cases e; decide)
    pj pk c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,p,q,r⟩ := u a ha
  refine ⟨f,hf,?_,q,r⟩
  intro v hv
  obtain ⟨l,hl,rfl⟩ := (port_image outside i v).mp hv
  exact p l 0 (List.mem_map.mpr ⟨l,hl,rfl⟩)

private theorem leaf (m : Critical Q X)
    (hx : free Q X x) (hy : free Q X y) (hz : free Q X z)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (yz : Q.adj y z)
    (ext : ∀ v, Q.adj z v → (O v ↔ v ≠ x ∧ v ≠ y))
    (c : V → V → Bool) (sym : ∀ u v, c u v = c v u) :
    ∃ L ∈ stars.Z, ∀ a ∈ L, LeafRow Q O z x y c a := by
  obtain ⟨ch,test⟩ := chart_at m hz dz
  obtain ⟨i,rfl⟩ := ch.onto x (Q.symm xz)
  obtain ⟨j,rfl⟩ := ch.onto y (Q.symm yz)
  have outside : Exterior ch [i,j] O := by
    intro t
    rw [ext _ (ch.adj t)]
    simp [chart_eq ch]
  have di := port_degree m ch hz dz i hx dx
  have dj := port_degree m ch hz dz j hy dy
  have top := (checked stars ch test i j xy di dj).1
  have pi := (port_count (D:=[i,j]) di (by simp : j ∈ [i,j]) (ch.edges.mpr xy)).1
  have pj := (port_count (D:=[i,j]) dj (by simp : i ∈ [i,j]) (ch.edges.mpr (Q.symm xy))).1
  obtain ⟨L,hL,u⟩ := actual_shape stars.bankOK' outside (P:=[]) (by simp [R13.Diamond.Unique])
    (by simp) pi pj c sym top
  refine ⟨L,hL,?_⟩
  intro a ha
  obtain ⟨f,hf,_,q,r⟩ := u a ha
  exact ⟨f,hf,q,r⟩

private theorem adj_ne {i j : V} (e : Q.adj i j) : i ≠ j := fun h => Q.loopless _ (h ▸ e)

/-- Four compatible star choices contradict criticality, with the
same initial exterior colouring throughout. -/
theorem impossible (m : Critical Q X)
    (hx : free Q X x) (hy : free Q X y) (hz : free Q X z) (hw : free Q X w)
    (dx : degree Q x = 8) (dy : degree Q y = 8) (dz : degree Q z = 8) (dw : degree Q w = 8)
    (xy : Q.adj x y) (xz : Q.adj x z) (xw : Q.adj x w)
    (yz : Q.adj y z) (yw : Q.adj y w) (ne : z ≠ w) : False := by
  let O (v : V) := v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ w
  obtain ⟨c,good,blue⟩ := m.minimal (minus Q x) (cut_sub ..) (fun rev => (rev xy).2.1 rfl)
  have hc : Partial Q O c := by
    refine ⟨good.1,?_⟩
    intro i j l oi oj ol ij jl li
    have bad := good.2 i j l ⟨ij,oi.1,oj.1⟩ ⟨jl,oj.1,ol.1⟩ ⟨li,ol.1,oi.1⟩
    cases a : c i j <;> cases b : c j l <;> cases r : c l i <;> simp [a,b,r,ok] at bad ⊢
  have miss : ¬ Q.adj z w := fun zw => m.four x y z w xy xz xw ⟨yz,zw,Q.symm yw⟩
  have ox (v) (h : Q.adj x v) : O v ↔ v ≠ y ∧ v ≠ z ∧ v ≠ w := by simp [O,(adj_ne h).symm]
  have oy (v) (h : Q.adj y v) : O v ↔ v ≠ x ∧ v ≠ z ∧ v ≠ w := by simp [O,(adj_ne h).symm]
  have oz (v) (h : Q.adj z v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vw : v ≠ w := fun e => miss (e ▸ h)
    simp [O,(adj_ne h).symm,vw]
  have ow (v) (h : Q.adj w v) : O v ↔ v ≠ x ∧ v ≠ y := by
    have vz : v ≠ z := fun e => miss (e ▸ Q.symm h)
    simp [O,(adj_ne h).symm,vz]
  obtain ⟨A,ha,fx⟩ := center m hx hy hz hw dx dy dz dw xy xz xw yz yw ne ox c hc.1
  obtain ⟨D,hd,fy⟩ := center m hy hx hz hw dy dx dz dw (Q.symm xy) yz yw xz xw ne oy c hc.1
  obtain ⟨L,hl,fz⟩ := leaf m hx hy hz dx dy dz xy xz yz oz c hc.1
  obtain ⟨M,hm,fw⟩ := leaf m hx hy hw dx dy dw xy xw yw ow c hc.1
  obtain ⟨u,hu,v,hv,t,ht,s,hs,r,p,q,a,b,central,zok,wok⟩ :=
    combine stars.centerOK' stars.leafOK' ha hd hl hm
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
  have xy' := growPartial (growPartial hc xf) (growFan yg pair)
  have z' := growFan (growFan zh (applyPair h0 f1 zx zx'))
    (growPair (applyPair h2 g1 zy zy') (okCycle (okCycle pz)))
  have w' := growFan (growFan wk (applyPair k0 f3 wx wx'))
    (growPair (applyPair k2 g3 wy wy') (okCycle (okCycle pw)))
  have hco := growPartial (growPartial xy' z') (skipFan w' miss)
  have all (i) : grow w (grow z (grow y (grow x O))) i := by
    by_cases iw : i = w
    · exact .inl iw
    by_cases iz : i = z
    · exact .inr (.inl iz)
    by_cases iy : i = y
    · exact .inr (.inr (.inl iy))
    by_cases ix : i = x
    · exact .inr (.inr (.inr (.inl ix)))
    exact .inr (.inr (.inr (.inr ⟨ix,iy,iz,iw⟩)))
  apply m.bad
  refine ⟨_,⟨hco.1,?_⟩,?_⟩
  · rintro i j l ij jl li ⟨u,v⟩
    have hit := hco.2 i j l (all _) (all _) (all _) ij jl li
    simp [ok,u,v] at hit
  intro i j hi hj ij
  have out (v : V) (hv : X v) : O v :=
    ⟨fun e => hx.2 (e ▸ hv), fun e => hy.2 (e ▸ hv),
      fun e => hz.2 (e ▸ hv), fun e => hw.2 (e ▸ hv)⟩
  obtain ⟨ix,iy,iz,iw⟩ := out i hi
  obtain ⟨jx,jy,jz,jw⟩ := out j hj
  simpa only [add,ix,iy,iz,iw,jx,jy,jz,jw,if_false] using blue i j hi hj ⟨ij,ix,jx⟩

end PrescribedDiamond
end Erdos151.Order67.Master
