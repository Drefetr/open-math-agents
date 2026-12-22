import order67_lean.pathrank.LightEdges
import order67_lean.pathrank.Dense
import order67_lean.pathrank.Accounting
import order67_lean.pathrank.Drop

/-! Graph inputs to the scalar eleven-vertex argument. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

def PairDegree (Q : Host) : Prop :=
  ∀ w i j, degree Q w = 8 → 9 ≤ degree Q i → 9 ≤ degree Q j → i ≠ j →
    Q.adj w i → Q.adj w j →
    count (fun t => Q.adj w t ∧ Q.adj i t ∧ Q.adj j t ∧ degree Q t = 8) ≤ 2

namespace Eleven
variable {Q H : Host} {P A B L R : Set67} {x y z : V}

private theorem split (Q : Host)
    (a : ∀ i, A i → P i) (b : ∀ i, B i → P i)
    (dis : ∀ i, A i → ¬ B i) (cov : ∀ i, P i → A i ∨ B i) :
    count P = count A + count B ∧
    edges (cut Q P) = edges (cut Q A) + edges (cut Q B) + mass Q A B := by
  have add (S : Set67) : mass Q P S = mass Q A S + mass Q B S := by
    unfold mass
    rw [← total_add]
    apply total_congr
    intro i
    by_cases p : P i
    · rcases cov i p with ai | bi
      · simp [keep,p,ai,dis i ai]
      · simp [keep,p,bi,show ¬ A i from fun ai => dis i ai bi]
    · simp [keep,p,show ¬ A i from fun ai => p (a i ai),show ¬ B i from fun bi => p (b i bi)]
  have eq := add P
  rw [mass_symm Q A P,mass_symm Q B P,add A,add B,mass_symm Q B A,mass_eq,mass_eq,mass_eq] at eq
  exact ⟨Nat.le_antisymm (count_cover_le cov) (count_disjoint_le a b dis), by omega⟩

private theorem cap (Q : Host) (A B : Set67) (k : Nat)
    (d : ∀ i, A i → into Q B i ≤ k) :
    mass Q A B ≤ (count A : Int) * k := by
  rw [← total_keep]
  apply total_le
  intro i
  by_cases a : A i
  · simpa [keep,a] using d i a
  simp [keep,a]

private theorem prod (Q : Host) (A B : Set67) :
    mass Q A B ≤ (count A : Int) * count B :=
  cap Q A B _ fun _ _ => count_mono fun _ h => h.1

private theorem completeBound (Q : Host) (B : Set67) :
    2 * edges (cut Q B) ≤ (count B : Int) * (count B - (1 : Int)) := by
  rw [← mass_eq, ← total_keep]
  apply total_le
  intro i
  by_cases b : B i
  · have lt : into Q B i < count B := count_lt (fun _ h => h.1) b (fun h => Q.loopless _ h.2)
    simp [keep,b]; omega
  simp [keep,b]

private theorem zeroEdges (f : ∀ i, A i → ∀ j, A j → ¬ Q.adj i j) :
    edges (cut Q A) = 0 := by
  have z : mass Q A A = 0 := by
    unfold mass
    rw [← total_zero]
    apply total_congr
    intro i
    by_cases a : A i
    · have no : into Q A i = 0 := count_empty fun j h => f i a j h.1 h.2
      simp [keep,no]
    simp [keep,a]
  rw [mass_eq] at z
  omega

private theorem commonLoss (diamond : LightDiamond Q)
    (la : ∀ i, A i → degree Q i = 8) (lb : ∀ i, B i → degree Q i = 8)
    (bx : B x) (by' : B y) (xy : Q.adj x y) :
    mass Q A B ≤ (count A : Int) * (count B - (1 : Int)) + 1 := by
  let C := fun i => A i ∧ Q.adj x i ∧ Q.adj y i
  have cc : count C ≤ 1 := by
    by_cases ex : ∃ i, C i
    · obtain ⟨i,ai,xi,yi⟩ := ex
      rw [← count_singleton i]
      exact count_mono fun j h =>
        diamond x y j i (lb _ bx) (lb _ by') (la _ h.1) (la _ ai) xy h.2.1 xi h.2.2 yi
    have : count C = 0 := count_empty fun i a => ex ⟨i,a⟩
    omega
  suffices mass Q A B ≤ (count A : Int) * (count B - (1 : Int)) + count C by omega
  unfold mass
  rw [← total_keep,← indicator C,← total_add]
  apply total_le
  intro i
  by_cases a : A i
  · by_cases c : C i
    · have t : into Q B i ≤ count B := count_mono fun _ h => h.1
      simp [keep,a,c]; omega
    have t : into Q B i < count B := by
      by_cases e : Q.adj x i
      · exact count_lt (fun _ h => h.1) by' (fun h => c ⟨a,e,Q.symm h.2⟩)
      exact count_lt (fun _ h => h.1) bx (fun h => e (Q.symm h.2))
    simp [keep,a,c]; omega
  simp [keep,a,show ¬ C i from fun h => a h.1]

private theorem independentCap (diamond : LightDiamond Q)
    (la : ∀ i, A i → degree Q i = 8) (lb : ∀ i, B i → degree Q i = 8)
    (ind : ∀ i, A i → ∀ j, A j → ¬ Q.adj i j) (big : 4 ≤ count A) (small : count B ≤ 3)
    (eq : edges (cut Q L) = edges (cut Q A) + edges (cut Q B) + mass Q A B) :
    edges (cut Q L) ≤ (count A : Int) * count B := by
  rw [zeroEdges ind] at eq
  by_cases ex : ∃ x y, B x ∧ B y ∧ Q.adj x y
  · obtain ⟨x,y,bx,by',xy⟩ := ex
    have bd := commonLoss diamond la lb bx by' xy
    rw [Int.mul_sub,Int.mul_one] at bd
    have cb := completeBound Q B
    have le : edges (cut Q B) ≤ 3 := by
      have hh : count B = 0 ∨ count B = 1 ∨ count B = 2 ∨ count B = 3 := by omega
      rcases hh with h|h|h|h <;> rw [h] at cb <;> simp at cb <;> omega
    omega
  have z := zeroEdges (Q := Q) (A := B) (fun i bi j bj e => ex ⟨i,j,bi,bj,e⟩)
  have := prod Q A B
  omega

private noncomputable def missing (Q : Host) (L : Set67) (x : V) : Int :=
  (count L : Int) - into Q L x

private theorem missNonneg (Q : Host) (L : Set67) (x : V) : 0 ≤ missing Q L x := by
  have : into Q L x ≤ count L := count_mono fun _ h => h.1
  unfold missing
  omega

private theorem pair (diamond : LightDiamond Q) (k : K4Free Q) (pd : PairDegree Q)
    (li : ∀ i, L i → degree Q i = 8) (dx : 9 ≤ degree Q x) (dy : 9 ≤ degree Q y)
    (ne : x ≠ y) (size : count L = 8 ∨ count L = 9) :
    PairCaps (count L) (edges (cut Q L)) (missing Q L x + missing Q L y) ∧
    (Q.adj x y → count L = 8 → EdgeCaps8 (edges (cut Q L)) (missing Q L x + missing Q L y)) ∧
    (Q.adj x y → count L = 9 → missing Q L x + missing Q L y ≤ 2 → edges (cut Q L) ≤ 15) := by
  let A := fun i => L i ∧ Q.adj x i ∧ Q.adj y i
  let B := fun i => L i ∧ ¬ A i
  obtain ⟨cnt,eq⟩ := split (A := A) (B := B) (P := L) Q (fun _ h => h.1)
    (fun _ h => h.1) (fun _ a b => b.2 a)
    (fun i t => (Classical.em (A i)).imp_right fun u => ⟨t,u⟩)
  have bm : (count B : Int) ≤ missing Q L x + missing Q L y := by
    unfold missing into
    simp only [← indicator]
    rw [← total_sub,← total_sub,← total_add]
    apply total_le
    intro i
    by_cases l : L i <;> by_cases u : Q.adj x i <;> by_cases v : Q.adj y i <;>
      simp [keep,A,B,l,u,v] <;> omega
  have edge (xy : Q.adj x y) (small : count B ≤ 3) :
      edges (cut Q L) ≤ (count A : Int) * count B := by
    apply independentCap diamond (fun i h => li i h.1) (fun i h => li i h.1) _ (by omega) small eq
    intro i ai j aj ij
    exact k x y i j xy ai.2.1 aj.2.1 ⟨ai.2.2,ij,Q.symm aj.2.2⟩
  constructor
  · have v := cap Q A A 2 (fun i h => Nat.le_trans (count_mono fun _ a =>
      ⟨a.2,a.1.2.1,a.1.2.2,li _ a.1.1⟩) (pd i x y (li i h.1) dx dy ne (Q.symm h.2.1) (Q.symm h.2.2)))
    rw [mass_eq] at v
    have b := completeBound Q B
    have p := prod Q A B
    have aux (small : count B ≤ 1) :
        edges (cut Q L) ≤ (count A : Int) + (count A : Int) * count B := by
      have h : edges (cut Q B) ≤ 0 := by
        have : count B = 0 ∨ count B = 1 := by omega
        rcases this with t|t <;> rw [t] at b <;> simp at b <;> omega
      omega
    constructor
    · intro z
      have := aux (by omega)
      rw [show count B = 0 by omega] at this
      simp at this; omega
    intro z
    have key := aux (by omega)
    have : count B = 0 ∨ count B = 1 := by omega
    rcases this with t|t <;> rw [t] at key <;> simp at key <;> omega
  have f (xy : Q.adj x y) (small : count B ≤ 3) :
      edges (cut Q L) ≤ (count L : Int) * count B - (count B : Int)*count B := by
    have e := edge xy small
    rw [show (count A : Int) = (count L : Int) - count B by omega,Int.sub_mul] at e
    exact e
  constructor
  · intro xy eight
    unfold EdgeCaps8
    refine ⟨?_,?_,?_,?_⟩ <;> intro z <;> have e := f xy (by omega) <;>
      rw [eight] at e <;>
      have h : count B = 0 ∨ count B = 1 ∨ count B = 2 ∨ count B = 3 := by omega
    all_goals rcases h with t|t|t|t <;> rw [t] at e <;> simp at e <;> omega
  intro xy nine z
  have e := f xy (by omega)
  rw [nine] at e
  have h : count B = 0 ∨ count B = 1 ∨ count B = 2 := by omega
  rcases h with t|t|t <;> rw [t] at e <;> simp at e <;> omega

private theorem pick (Q : Host) (R L : Set67) (pos : 0 < count R) :
    ∃ (x : V) (S : Set67), R x ∧ (∀ i, S i → R i) ∧ ¬ S x ∧ count R = count S + 1 ∧
      edges (cut Q R) = edges (cut Q S) + into Q S x ∧
      mass Q R L = mass Q S L + into Q L x ∧
      ∀ i, into Q R i = into Q S i + if Q.adj i x then 1 else 0 := by
  have ex : ∃ x, R x := by
    apply Classical.byContradiction
    intro no
    have : count R = 0 := count_empty fun x h => no ⟨x,h⟩
    omega
  obtain ⟨x,hx⟩ := ex
  let S := fun i => R i ∧ i ≠ x
  let X := fun i => i = x
  have sx : ¬ S x := fun h => h.2 rfl
  obtain ⟨n,e⟩ := split (A := S) (B := X) (P := R) Q (fun _ h => h.1)
    (fun _ h => h.symm ▸ hx) (fun _ h => h.2)
    (fun i h => (Classical.em (i=x)).symm.imp_left fun ne => ⟨h,ne⟩)
  have single (T : Set67) : mass Q X T = into Q T x := by
    have eq (i) : keep (X i) (into Q T i) = keep (X i) (into Q T x) := by
      by_cases h : i = x
      · rw [h]
      simp [keep,X,h]
    unfold mass
    rw [total_congr eq,total_keep,show count X = 1 from count_singleton x]
    simp
  have off := zeroEdges (Q := Q) (A := X) (by
    intro i hi j hj ij
    exact Q.loopless _ ((show j = i from hj.trans hi.symm) ▸ ij))
  rw [mass_symm,single,off,Int.add_zero] at e
  rw [show count X = 1 from count_singleton x] at n
  refine ⟨x,S,hx,fun _ h => h.1,sx,n,e,?_,?_⟩
  · rw [← single L]
    unfold mass
    rw [← total_add]
    apply total_congr
    intro i
    by_cases eq : i=x
    · subst i; simp [keep,X,hx,sx]
    simp [keep,X,S,eq]
  intro i
  by_cases a : Q.adj i x
  · rw [if_pos a, ← count_singleton x]
    exact Nat.le_antisymm (count_cover_le fun j t =>
      (Classical.em (j=x)).symm.imp_left fun ne => ⟨⟨t.1,ne⟩,t.2⟩)
      (count_disjoint_le (fun _ t => ⟨t.1.1,t.2⟩) (fun j h => h.symm ▸ (show R x ∧ Q.adj i x from ⟨hx,a⟩)) (fun _ h => h.1.2))
  rw [if_neg a,Nat.add_zero]
  exact Nat.le_antisymm (count_mono fun j t => ⟨⟨t.1,fun h => a (h ▸ t.2)⟩,t.2⟩)
    (count_mono fun _ t => ⟨t.1.1,t.2⟩)

private theorem zero (Q : Host) (R L : Set67) (cnt : count R = 0) :
    edges (cut Q R) = 0 ∧ mass Q R L = 0 ∧ ∀ i, into Q R i = 0 := by
  have no (i) (hi : R i) : False := by
    have c : count (fun j => j=i) ≤ count R := count_mono fun _ h => h.symm ▸ hi
    rw [count_singleton] at c
    omega
  refine ⟨zeroEdges fun i hi => (no i hi).elim,?_,fun i => count_empty fun j h => no j h.1⟩
  unfold mass
  rw [← total_zero]
  exact total_congr fun i => by simp [keep,show ¬ R i from no i]

private theorem sortThree (Q : Host) (L : Set67) (rx : R x) (ry : R y) (rz : R z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {e : Int}
    (num : e = (if Q.adj x y then 1 else 0) + (if Q.adj x z then 1 else 0) +
      (if Q.adj y z then 1 else 0)) :
    ∃ a b c, R a ∧ R b ∧ R c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      into Q L a + into Q L b + into Q L c = into Q L x + into Q L y + into Q L z ∧
      0 ≤ e ∧ e ≤ 3 ∧ (1 ≤ e → Q.adj a b) ∧ (2 ≤ e → Q.adj a c) ∧ (e = 3 → Q.adj b c) := by
  by_cases u : Q.adj x y <;> by_cases v : Q.adj x z <;> by_cases w : Q.adj y z <;>
    simp [u,v,w] at num
  · exact ⟨x,y,z,rx,ry,rz,xy,xz,yz,rfl,by omega,by omega,fun _ => u,fun _ => v,fun _ => w⟩
  · exact ⟨x,y,z,rx,ry,rz,xy,xz,yz,rfl,by omega,by omega,fun _ => u,fun _ => v,by intro; omega⟩
  · exact ⟨y,x,z,ry,rx,rz,xy.symm,yz,xz,by omega,by omega,by omega,fun _ => Q.symm u,fun _ => w,by intro; omega⟩
  · exact ⟨x,y,z,rx,ry,rz,xy,xz,yz,rfl,by omega,by omega,fun _ => u,by intro; omega,by intro; omega⟩
  · exact ⟨z,x,y,rz,rx,ry,xz.symm,yz.symm,xy,by omega,by omega,by omega,fun _ => Q.symm v,
      fun _ => Q.symm w,by intro; omega⟩
  · exact ⟨x,z,y,rx,rz,ry,xz,xy,yz.symm,by omega,by omega,by omega,fun _ => v,by intro; omega,by intro; omega⟩
  · exact ⟨y,z,x,ry,rz,rx,yz,xy.symm,xz.symm,by omega,by omega,by omega,fun _ => w,by intro; omega,by intro; omega⟩
  exact ⟨x,y,z,rx,ry,rz,xy,xz,yz,rfl,by omega,by omega,by intro; omega,by intro; omega,by intro; omega⟩

private theorem triangle (k : K4Free Q) (L : Set67)
    (xy : Q.adj x y) (xz : Q.adj x z) (yz : Q.adj y z) :
    (count L : Int) ≤ missing Q L x + missing Q L y + missing Q L z := by
  unfold missing into
  simp only [← indicator]
  rw [← total_sub,← total_sub,← total_sub,← total_add,← total_add]
  apply total_le
  intro i
  have no : Q.adj x i → Q.adj y i → Q.adj z i → False :=
    fun xi yi zi => k i x y z (Q.symm xi) (Q.symm yi) (Q.symm zi) ⟨xy,yz,Q.symm xz⟩
  by_cases li : L i <;> by_cases a : Q.adj x i <;> by_cases b : Q.adj y i <;>
    by_cases c : Q.adj z i <;> simp [keep,li,a,b,c] <;> first | omega | exact no a b c

end Eleven
open Eleven

set_option maxHeartbeats 1000000 in
/-- Eleven omitted vertices. The heavy graph has one, two or three
vertices in the sparse cases. Order the three by their mutual adjacencies
and count the mixed edges missing from each heavy star. -/
theorem elevenData {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : LightDiamond Q) (pd : PairDegree Q) (dl : DenseLinks Q)
    (size : count (omitted Q H) = 11) :
    ElevenData (omittedHeavy Q H) (omittedEdges Q H) := by
  let L := fun i => omitted Q H i ∧ degree Q i = 8
  let R := fun i => omitted Q H i ∧ 9 ≤ degree Q i
  have light : ∀ i, L i → degree Q i = 8 := fun _ h => h.2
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
  refine ⟨?_,?_,?_,fun _ => denseEleven k eight dl size⟩
  · intro one
    have cnt : count L = 10 := by omega
    have bd := light_edges diamond light (by omega)
    have up := prod Q R L
    have zb := zeroEdges (Q := Q) (A := R) (fun i a j b ij =>
      Q.loopless _ ((Exterior41.one (A := R) (by omega) b a) ▸ ij))
    rw [show count R = 1 by omega,cnt] at up
    rw [cnt] at bd
    exact ⟨edges (cut Q L),by omega,by omega⟩
  · intro two
    have cnt : count L = 9 := by omega
    have bd := light_edges diamond light (by omega)
    rw [cnt] at bd
    obtain ⟨x,S,rx,sub,sx,sn,se,sm,_⟩ := pick Q R L (by omega)
    obtain ⟨y,U,sy,_,_,un,ue,um,ud⟩ := pick Q S L (by omega)
    obtain ⟨ze,zm,zd⟩ := zero Q U L (by omega)
    rw [ud,zd] at se
    rw [zd] at ue
    have ne : x ≠ y := fun e => sx (e.symm ▸ sy)
    obtain ⟨pc,_,ec⟩ := pair diamond k pd light rx.2 (sub _ sy).2 ne (.inr cnt)
    rw [cnt] at pc
    have xx := missNonneg Q L x
    have yy := missNonneg Q L y
    have cap : 0 ≤ edges (cut Q R) ∧ edges (cut Q R) ≤ 1 ∧
        (edges (cut Q R) = 1 → Q.adj x y) := by
      by_cases e : Q.adj x y
      · rw [if_pos e] at se
        exact ⟨by omega,by omega,fun _ => e⟩
      rw [if_neg e] at se
      exact ⟨by omega,by omega,by intro; omega⟩
    exact ⟨edges (cut Q L),missing Q L x + missing Q L y,edges (cut Q R),
      by omega,by omega,cap.1,cap.2.1,by unfold missing; omega,pc,fun t => ec (cap.2.2 t) cnt⟩
  · intro three
    have cnt : count L = 8 := by omega
    have bd := light_edges diamond light (by omega)
    rw [cnt] at bd
    obtain ⟨x,S,rx,sub,sx,sn,se,sm,_⟩ := pick Q R L (by omega)
    obtain ⟨y,U,sy,us,uy,un,ue,um,ud⟩ := pick Q S L (by omega)
    obtain ⟨z,V,uz,_,_,vn,ve,vm,vd⟩ := pick Q U L (by omega)
    obtain ⟨ze,zm,zd⟩ := zero Q V L (by omega)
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
      sortThree Q L rx (sub _ sy) (sub _ (us _ uz)) xy xz yz num
    obtain ⟨p,d,_⟩ := pair diamond k pd light ra.2 rb.2 ab (.inl cnt)
    obtain ⟨q,f,_⟩ := pair diamond k pd light ra.2 rc.2 ac (.inl cnt)
    obtain ⟨s,_,_⟩ := pair diamond k pd light rb.2 rc.2 bc (.inl cnt)
    rw [cnt] at p q s
    refine ⟨edges (cut Q L),missing Q L a,missing Q L b,missing Q L c,edges (cut Q R),
      by omega,missNonneg ..,missNonneg ..,missNonneg ..,elo,ehi,by unfold missing; omega,
      p,q,s,fun h => d (t h) cnt,fun h => f (u h) cnt,?_⟩
    intro h
    have := triangle k L (t (by omega)) (u (by omega)) (v h)
    omega

#print axioms elevenData
end Erdos151.Order67.PathRank
