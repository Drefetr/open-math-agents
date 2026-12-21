import order67_lean.master.SevenLights22

/-! An omitted set of nine or ten costs at least 24 units. For ten
vertices with three heavy ones, pair restrictions on the seven light
vertices rule out the tight edge count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Drop22
open scoped Classical
open private Eleven.split Eleven.pick Eleven.zero Eleven.pair Eleven.missNonneg
  Eleven.missing Eleven.prod Eleven.zeroEdges Eleven.sortThree Eleven.triangle
  from order67_lean.pathrank.Eleven
open private denseTen from order67_lean.master.TenDrop22
variable {Q H : Host} {R L : Set67}

private theorem two24 (diamond : LightDiamond Q) (k : K4Free Q) (pd : PairDegree Q)
    (li : ∀ i, L i → degree Q i = 8) (he : ∀ i, R i → 9 ≤ degree Q i)
    (n : count R = 2) (size : count L = 7 ∨ count L = 8) :
    edges (cut Q L) + edges (cut Q R) + mass Q R L ≤ 4*(count L : Int) - 2 := by
  have bd := light_edges diamond li (by omega)
  obtain ⟨x,S,rx,sub,sx,sn,se,sm,_⟩ := Eleven.pick Q R L (by omega)
  obtain ⟨y,U,sy,_,_,un,ue,um,ud⟩ := Eleven.pick Q S L (by omega)
  obtain ⟨ze,zm,zd⟩ := Eleven.zero Q U L (by omega)
  rw [ud,zd] at se
  rw [zd] at ue
  have ne : x ≠ y := fun e => sx (e.symm ▸ sy)
  have xx := Eleven.missNonneg Q L x
  have yy := Eleven.missNonneg Q L y
  have cap : edges (cut Q R) ≤ 1 ∧ (edges (cut Q R) = 1 → Q.adj x y) := by
    by_cases e : Q.adj x y
    · rw [if_pos e] at se
      exact ⟨by omega,fun _ => e⟩
    rw [if_neg e] at se
    exact ⟨by omega,by intro; omega⟩
  rcases size with seven | eight
  · rw [seven] at bd
    have pc := (pair7 diamond k pd li (he x rx) (he y (sub _ sy)) ne seven).1
    unfold Eleven.missing at xx yy pc
    omega
  rw [eight] at bd
  obtain ⟨pc,ec,_⟩ := Eleven.pair diamond k pd li (he x rx) (he y (sub _ sy)) ne (.inl eight)
  rw [eight] at pc
  obtain ⟨a,b⟩ := pc
  by_cases edge : edges (cut Q R) = 1
  · obtain ⟨e0,e1,e2,e3⟩ := ec (cap.2 edge) eight
    unfold Eleven.missing at xx yy a b e0 e1 e2 e3
    omega
  unfold Eleven.missing at xx yy a b
  omega

private theorem three24 (diamond : LightDiamond Q) (k : K4Free Q) (pd : PairDegree Q)
    (li : ∀ i, L i → degree Q i = 8) (he : ∀ i, R i → 9 ≤ degree Q i)
    (n : count R = 3) (size : count L = 7) :
    edges (cut Q L) + edges (cut Q R) + mass Q R L ≤ 31 := by
  have bd := light_edges diamond li (by omega)
  rw [size] at bd
  obtain ⟨x,S,rx,sub,sx,sn,se,sm,_⟩ := Eleven.pick Q R L (by omega)
  obtain ⟨y,U,sy,us,uy,un,ue,um,ud⟩ := Eleven.pick Q S L (by omega)
  obtain ⟨z,V,uz,_,_,vn,ve,vm,vd⟩ := Eleven.pick Q U L (by omega)
  obtain ⟨ze,zm,zd⟩ := Eleven.zero Q V L (by omega)
  rw [ud,vd,zd] at se
  rw [vd,zd] at ue
  rw [zd] at ve
  have xy : x ≠ y := fun e => sx (e.symm ▸ sy)
  have xz : x ≠ z := fun e => sx (e.symm ▸ us _ uz)
  have yz : y ≠ z := fun e => uy (e.symm ▸ uz)
  have num : edges (cut Q R) = (if Q.adj x y then 1 else 0) + (if Q.adj x z then 1 else 0) +
      (if Q.adj y z then 1 else 0) := by
    rw [se,ue,ve,ze]
    have cast (p : Prop) [Decidable p] : ((if p then 1 else 0 : Nat) : Int) =
        (if p then 1 else 0) := by split <;> rfl
    simp only [Int.natCast_add,Int.natCast_zero,cast]
    omega
  obtain ⟨a,b,c,ra,rb,rc,ab,ac,bc,per,elo,ehi,t,u,v⟩ :=
    Eleven.sortThree Q L rx (sub _ sy) (sub _ (us _ uz)) xy xz yz num
  obtain ⟨p,d⟩ := pair7 diamond k pd li (he _ ra) (he _ rb) ab size
  obtain ⟨q,f⟩ := pair7 diamond k pd li (he _ ra) (he _ rc) ac size
  obtain ⟨s,_⟩ := pair7 diamond k pd li (he _ rb) (he _ rc) bc size
  have triangle (h : edges (cut Q R) = 3) :=
    Eleven.triangle k L (t (by omega)) (u (by omega)) (v h)
  rw [size] at triangle
  have cost := triple7 (Eleven.missNonneg Q L a) (Eleven.missNonneg Q L b)
    (Eleven.missNonneg Q L c) (by omega : edges (cut Q L) ≤ 12) elo ehi p q s
    (fun h => d (t h)) (fun h => f (u h)) triangle
  unfold Eleven.missing at cost
  omega

theorem nineTen24 (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (size : count (omitted Q H) = 9 ∨ count (omitted Q H) = 10) : 24 ≤ loss Q H := by
  have cost := omitted_internal eight H
  have diamond := cov.diamond eight
  have pd := cov.pair eight
  let L := fun i => omitted Q H i ∧ degree Q i = 8
  let R := fun i => omitted Q H i ∧ 9 ≤ degree Q i
  have light : ∀ i, L i → degree Q i = 8 := fun _ h => h.2
  have heavy : ∀ i, R i → 9 ≤ degree Q i := fun _ h => h.2
  obtain ⟨sz,eq⟩ := Eleven.split (A := L) (B := R) (P := omitted Q H) Q
    (fun _ h => h.1) (fun _ h => h.1) (fun i a b => by have := a.2; have := b.2; omega)
    (fun i h => by
      have := eight i h.1
      by_cases d : degree Q i = 8
      · exact .inl ⟨h,d⟩
      exact .inr ⟨h,by omega⟩)
  rw [mass_symm Q L R] at eq
  change omittedEdges Q H = _ at eq
  have he : omittedHeavy Q H = count R := rfl
  by_cases low : count R = 0
  · obtain ⟨ze,zm,_⟩ := Eleven.zero Q R L low
    have bd := light_edges diamond light (by omega)
    rcases size with a|a <;> rw [show count L = count (omitted Q H) by omega,a] at bd <;> omega
  by_cases one : count R = 1
  · have bd := light_edges diamond light (by omega)
    have up := Eleven.prod Q R L
    have zb := Eleven.zeroEdges (Q := Q) (A := R) (fun i a j b ij =>
      Q.loopless _ ((Exterior41.one (A := R) (by omega) b a) ▸ ij))
    rw [one] at up
    have c : count L = 8 ∨ count L = 9 := by omega
    rcases c with a|a <;> rw [a] at bd <;> omega
  by_cases two : count R = 2
  · have := two24 diamond k pd light heavy two (by omega)
    omega
  rcases size with nine|ten
  · have bd := omitted_turan k H
    rw [nine] at bd
    omega
  by_cases three : count R = 3
  · have := three24 diamond k pd light heavy three (by omega)
    omega
  obtain ⟨s,b,t⟩ := denseTen k eight (fun _ eq S sub small => lightLink cov eq S sub small) ten
  omega

end Erdos151.Order67.Master
