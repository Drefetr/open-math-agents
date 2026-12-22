import order67_lean.master.Chart30

/-! Costs of removing four through nine vertices from a witness.
At nine, use the degree-square estimate for three or more heavy
vertices and the common light neighbourhood for two heavy vertices. -/
namespace Erdos151.Order67.Master.Path128
open Reduction Exterior41 PathRank
open scoped Classical
open private point_num light_point from order67_lean.pathrank.Dense
open private Eleven.split Eleven.pick Eleven.zero Eleven.pair Eleven.missNonneg Eleven.missing Eleven.prod Eleven.zeroEdges
  from order67_lean.pathrank.Eleven

private theorem denseNine {Q H : Host} (k : K4Free Q) (lo : MinEight Q) (localBound : DenseLinks Q)
    (sz : count (omitted Q H) = 9) :
    ∃ s : Int, 22 * omittedEdges Q H - 360 + 2 * (9 - (omittedHeavy Q H : Int)) ≤ s ∧
      s ≤ 9 * omittedEdges Q H := by
  let T := omitted Q H
  let B := fun i => T i ∧ 9 ≤ degree Q i
  let D := cut Q T
  change count T = 9 at sz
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
  change ∃ s : Int, 22 * edges D - 360 + 2 * (9 - (count B : Int)) ≤ s ∧ s ≤ 9 * edges D
  exact ⟨_,by omega,upper⟩

variable {Q H : Host} {R L : Set67}

private theorem twoNine (diamond : LightDiamond Q) (k : K4Free Q) (pd : PairDegree Q)
    (li : ∀ i, L i → degree Q i = 8) (he : ∀ i, R i → 9 ≤ degree Q i)
    (n : count R = 2) (size : count L = 7) :
    edges (cut Q L) + edges (cut Q R) + mass Q R L ≤ 25 := by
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

  rw [size] at bd
  obtain ⟨pc,ec⟩ := Drop22.pair7 diamond k pd li (he x rx) (he y (sub _ sy)) ne size
  by_cases edge : edges (cut Q R) = 1
  · obtain ⟨e0,e1⟩ := ec (cap.2 edge)
    unfold Eleven.missing at xx yy e0 e1
    omega
  unfold Eleven.missing at xx yy pc
  omega

theorem drop (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (size : 4 ≤ count (omitted Q H)) (upper : count (omitted Q H) ≤ 9) :
    (if count (omitted Q H) ≤ 5 then 24 else 26) ≤ loss Q H := by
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
  have tur := omitted_turan k H
  by_cases low : count R = 0
  · obtain ⟨ze,zm,_⟩ := Eleven.zero Q R L low
    have bd := light_edges diamond light (by omega)
    rw [show count L = count (omitted Q H) by omega] at bd
    have cases : count (omitted Q H) = 4 ∨ count (omitted Q H) = 5 ∨
        count (omitted Q H) = 6 ∨ count (omitted Q H) = 7 ∨ count (omitted Q H) = 8 ∨
        count (omitted Q H) = 9 := by omega
    rcases cases with t|t|t|t|t|t <;> rw [t] at bd <;> split <;> omega
  by_cases sm : count (omitted Q H) ≤ 7
  · have cases : count (omitted Q H) = 4 ∨ count (omitted Q H) = 5 ∨
        count (omitted Q H) = 6 ∨ count (omitted Q H) = 7 := by omega
    rcases cases with t|t|t|t <;> rw [t] at tur <;> split <;> omega
  by_cases one : count R = 1
  · have bd := light_edges diamond light (by omega)
    have up := Eleven.prod Q R L
    have zb := Eleven.zeroEdges (Q := Q) (A := R) (fun i a j b ij =>
      Q.loopless _ ((Exterior41.one (A := R) (by omega) b a) ▸ ij))
    rw [one] at up
    have c : count L = 7 ∨ count L = 8 := by omega
    rcases c with a|a <;> rw [a] at bd <;> split <;> omega
  by_cases sz8 : count (omitted Q H) = 8
  · rw [sz8] at tur
    split <;> omega
  by_cases two : count R = 2
  · have := twoNine diamond k pd light heavy two (by omega)
    split <;> omega
  obtain ⟨s,b,t⟩ := denseNine k eight (H := H)
    (fun _ eq S sub small => lightLink cov eq S sub small) (by omega)
  split <;> omega

end Erdos151.Order67.Master.Path128
