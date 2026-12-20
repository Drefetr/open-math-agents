import Batteries.Tactic.OpenPrivate
import order67_lean.pathrank.Eleven
import order67_lean.pathrank.Light
import order67_lean.pathrank.LinkCap

/-! Ten omitted vertices. The degree-square bound controls three or
more heavy vertices. For exactly two heavy vertices use the size of
their common light neighbourhood as well as the light edge count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
open private point_num light_point from order67_lean.pathrank.Dense
open private Eleven.split Eleven.pick Eleven.zero Eleven.pair Eleven.missNonneg Eleven.missing Eleven.prod Eleven.zeroEdges
  from order67_lean.pathrank.Eleven

private theorem denseTen {Q H : Host} (k : K4Free Q) (lo : MinEight Q) (localBound : DenseLinks Q)
    (sz : count (omitted Q H) = 10) :
    ∃ s : Int, 22 * omittedEdges Q H - 400 + 2 * (10 - (omittedHeavy Q H : Int)) ≤ s ∧
      s ≤ 10 * omittedEdges Q H := by
  let T := omitted Q H
  let B := fun i => T i ∧ 9 ≤ degree Q i
  let D := cut Q T
  change count T = 10 at sz
  have sub : ∀ i j, D.adj i j → T j := fun _ _ h => h.2.2
  have point (i) : 22 * (degree D i : Int) - keep (T i) 76 - keep (B i) 4 ≤
      2 * ((degree D i : Int) * degree D i) - linkPairs D i := by
    have mantel := link_mantel (k.mono (cut_sub Q T)) i
    change linkPairs D i ≤ 2 * (((degree D i : Int) * degree D i) / 4) at mantel
    by_cases ti : T i
    · by_cases light : degree Q i = 8
      · have cap : degree D i ≤ 8 := Nat.le_trans (degree_mono (cut_sub Q T) i) (Nat.le_of_eq light)
        have small : 6 ≤ degree D i → linkPairs D i ≤ 4 * (degree D i : Int) - 8 := by
          intro di
          have a := localBound i light (D.adj i) (fun _ h => h.1) di
          have b := twice_mono (G := cut Q (D.adj i)) (Q := cut D (D.adj i))
            (fun _ _ h => ⟨h.1.1,h.2⟩)
          exact Int.le_trans b a
        have nb : ¬ B i := fun h => Nat.not_le_of_gt (by omega : degree Q i < 9) h.2
        simp only [keep,ti,nb,if_true,if_false,Int.sub_zero]
        exact light_point cap mantel small
      · have d := lo i ti.1
        have bi : B i := ⟨ti,by omega⟩
        have cap : degree D i ≤ count T := count_mono (sub i)
        have bd := point_num (by omega : degree D i ≤ 11) mantel
        simp only [keep,ti,bi,if_true]
        omega
    · have nb : ¬ B i := fun h => ti h.1
      have off : degree D i = 0 := count_empty (fun _ e => ti e.2.1)
      simp only [keep,ti,nb,if_false,off] at mantel ⊢
      omega
  have lower := total_le point
  rw [total_sub,total_sub,total_mul,sum_degree,twice_edges,total_keep,total_keep,
    total_sub,total_mul] at lower
  have tri : total (linkPairs D) = 6 * triangles D := triangle_count D
  rw [tri,sz] at lower
  have upper := square_upper sub
  rw [sz] at upper
  change ∃ s : Int, 22 * edges D - 400 + 2 * (10 - (count B : Int)) ≤ s ∧ s ≤ 10 * edges D
  exact ⟨_,by omega,upper⟩

private theorem fewTen {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : LightDiamond Q) (pd : PairDegree Q)
    (size : count (omitted Q H) = 10) (few : 1 ≤ omittedHeavy Q H ∧ omittedHeavy Q H ≤ 2) :
    omittedEdges Q H ≤ 29 + omittedHeavy Q H := by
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
  by_cases one : omittedHeavy Q H = 1
  · have cnt : count L = 9 := by omega
    have bd := light_edges diamond light (by omega)
    have up := Eleven.prod Q R L
    have zb := Eleven.zeroEdges (Q := Q) (A := R) (fun i a j b ij =>
      Q.loopless _ ((Exterior41.one (A := R) (by omega) b a) ▸ ij))
    rw [show count R = 1 by omega,cnt] at up
    rw [cnt] at bd
    omega
  have cnt : count L = 8 := by omega
  have bd := light_edges diamond light (by omega)
  rw [cnt] at bd
  obtain ⟨x,S,rx,sub,sx,sn,se,sm,_⟩ := Eleven.pick Q R L (by omega)
  obtain ⟨y,U,sy,_,_,un,ue,um,ud⟩ := Eleven.pick Q S L (by omega)
  obtain ⟨ze,zm,zd⟩ := Eleven.zero Q U L (by omega)
  rw [ud,zd] at se
  rw [zd] at ue
  have ne : x ≠ y := fun e => sx (e.symm ▸ sy)
  obtain ⟨pc,_,_⟩ := Eleven.pair diamond k pd light rx.2 (sub _ sy).2 ne (.inl cnt)
  rw [cnt] at pc
  have xx := Eleven.missNonneg Q L x
  have yy := Eleven.missNonneg Q L y
  have cap : edges (cut Q R) ≤ 1 := by
    by_cases e : Q.adj x y
    · rw [if_pos e] at se
      omega
    rw [if_neg e] at se
    omega
  obtain ⟨a,b⟩ := pc
  unfold Eleven.missing at xx yy a b
  omega

theorem ten_drop22 {Q H : Host} (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (size : count (omitted Q H) = 10) : 22 ≤ loss Q H := by
  have price := omitted_internal eight H
  rw [size] at price
  by_cases low : omittedHeavy Q H = 0
  · obtain ⟨b,cap,bd⟩ := omitted_light (H := H) eight (cov.diamond eight) (by omega) (by omega)
    rw [size,low] at cap bd
    omega
  by_cases few : omittedHeavy Q H ≤ 2
  · have := fewTen k eight (cov.diamond eight) (cov.pair eight) size (by omega)
    omega
  obtain ⟨s,b,t⟩ := denseTen k eight (fun _ eq S sub small => lightLink cov eq S sub small) size
  omega

end Erdos151.Order67.Master
