import order67_lean.master.Drop128

/-! Three omissions in a path obstruction. At loss eighteen they
span a light triangle. At loss twenty a position of induced degree
five would see either a triangle or a light diamond. -/
namespace Erdos151.Order67.Master.Path128
open Reduction Exterior41 PathRank
open scoped Classical
open private Eleven.completeBound Eleven.zeroEdges Eleven.cap from order67_lean.pathrank.Eleven
open private degree_partition partition_mantel from order67_lean.pathrank.Accounting
open private Missed22.six30 from order67_lean.master.Chart30
open private Relaxed28.light from order67_lean.master.Relaxed28Path
variable {Q H : Host} {i j : V} {T : Set67}

private theorem clique (n : count T = 3) (m : edges (cut Q T) = 3)
    (a b : V) (ta : T a) (tb : T b) (ab : a ≠ b) : Q.adj a b := by
  obtain ⟨size,d⟩ := ComparisonFloors.erase_identity ta Q
  rw [mass_eq,mass_eq,m] at d
  have c := Eleven.completeBound Q (ComparisonFloors.without T a)
  rw [show count (ComparisonFloors.without T a) = 2 by omega] at c
  apply Classical.byContradiction
  intro no
  have : into Q T a < count (ComparisonFloors.without T a) := by
    apply count_lt (v := b)
    · exact fun z h => ⟨h.1,fun e => Q.loopless a (e ▸ h.2)⟩
    · exact ⟨tb,Ne.symm ab⟩
    exact fun h => no h.2
  omega

private theorem single (diamond : LightDiamond Q) (li : ∀ i, omitted Q H i → degree Q i = 8)
    (n : count (omitted Q H) = 3) (m : edges (cut Q (omitted Q H)) = 3) (di : degree Q i = 8) (si : support H i) :
    into Q (omitted Q H) i ≤ 1 := by
  by_cases any : ∃ a, (omitted Q H) a ∧ Q.adj i a
  · obtain ⟨a,ta,ia⟩ := any
    rw [← count_singleton a]
    apply count_mono
    intro b h
    apply Classical.byContradiction
    intro ne
    have ex : ∃ c, (omitted Q H) c ∧ c ≠ a ∧ c ≠ b := by
      apply Classical.byContradiction
      intro no
      have u : count (omitted Q H) ≤ count (fun i => i = a) + count (fun i => i = b) := by
        apply count_cover_le
        intro c tc
        by_cases ca : c = a
        · exact .inl ca
        exact .inr (Classical.byContradiction fun cb => no ⟨c,tc,ca,cb⟩)
      rw [count_singleton,count_singleton] at u
      omega
    obtain ⟨c,tc,ca,cb⟩ := ex
    have eq := diamond a b c i (li a ta) (li b h.1) (li c tc) di
      (clique n m a b ta h.1 (Ne.symm ne)) (clique n m a c ta tc (Ne.symm ca))
      (Q.symm ia) (clique n m b c h.1 tc (Ne.symm cb)) (Q.symm h.2)
    exact tc.2 (eq.symm ▸ si)
  have : into Q (omitted Q H) i = 0 := count_empty fun a h => any ⟨a,h⟩
  omega

private theorem sees (eight : MinEight Q) (n : count (omitted Q H) = 3)
    (si : support H i) (qi : support Q i) (low : (keptDegree Q H i : Int) = 5) :
    degree Q i = 8 ∧ ∀ j, omitted Q H j → Q.adj i j := by
  have := eight i qi
  have := degree_partition Q H i
  rw [keptDegree,inside_degree si] at low
  have cap : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ h => h.1
  refine ⟨by omega,?_⟩
  intro j oj
  apply Classical.byContradiction
  intro no
  have : into Q (omitted Q H) i < count (omitted Q H) :=
    count_lt (fun _ h => h.1) oj (fun h => no h.2)
  omega

theorem triple (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (n : count (omitted Q H) = 3) (si : support H i) (qi : support Q i) :
    (omittedEdges Q H = 3 → 6 ≤ (keptDegree Q H i : Int)) ∧
    (omittedEdges Q H = 3 → omittedHeavy Q H = 0 → 7 ≤ (keptDegree Q H i : Int)) ∧
    (omittedEdges Q H = 2 → omittedHeavy Q H = 0 → 6 ≤ (keptDegree Q H i : Int)) := by
  have base := eight i qi
  have part := degree_partition Q H i
  have cap : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ h => h.1
  refine ⟨Missed22.six30 k eight si qi n,?_,?_⟩
  · intro m h
    have six := Missed22.six30 k eight si qi n m
    rw [keptDegree,inside_degree si] at six ⊢
    by_cases di : degree Q i = 8
    · have := single diamond (fun _ t => Relaxed28.light eight t h) n m di si
      omega
    have seen (u : V) (ou : omitted Q H u) (eq : into Q (omitted Q H) i = 3) : Q.adj i u := by
      apply Classical.byContradiction
      intro no
      have : into Q (omitted Q H) i < count (omitted Q H) :=
        count_lt (fun _ t => t.1) ou (fun t => no t.2)
      omega
    by_cases eq : into Q (omitted Q H) i = 3
    · have p := partition_mantel k (fun u t => seen u t eq)
      rw [mass_eq,n] at p
      unfold omittedEdges at m
      omega
    omega
  intro m h
  apply Int.le_of_not_gt
  intro low
  have five : (keptDegree Q H i : Int) = 5 := by
    rw [keptDegree,inside_degree si] at low ⊢
    omega
  obtain ⟨di,all⟩ := sees eight n si qi five
  have li (u) (ou : omitted Q H u) := Relaxed28.light eight ou h
  have p := Eleven.cap Q (omitted Q H) (omitted Q H) 1 (by
    intro u ou
    by_cases any : ∃ j, omitted Q H j ∧ Q.adj u j
    · obtain ⟨j,oj,uj⟩ := any
      rw [← count_singleton j]
      apply count_mono
      exact fun z hz => diamond i u z j di (li _ ou) (li _ hz.1) (li _ oj)
        (all _ ou) (all _ hz.1) (all _ oj) hz.2 uj
    have : into Q (omitted Q H) u = 0 := count_empty fun j t => any ⟨j,t⟩
    omega)
  rw [mass_eq,n] at p
  unfold omittedEdges at m
  omega

theorem adjacent (k : K4Free Q) (eight : MinEight Q) (n : count (omitted Q H) = 3)
    (si : support H i) (sj : support H j) (ij : Q.adj i j)
    (a : (keptDegree Q H i : Int) = 5) (b : (keptDegree Q H j : Int) = 5) :
    omittedEdges Q H = 0 := by
  have ea := (sees eight n si ⟨_,ij⟩ a).2
  have eb := (sees eight n sj ⟨_,Q.symm ij⟩ b).2
  exact Eleven.zeroEdges (fun u ou v ov uv => k i j u v ij (ea _ ou) (ea _ ov)
    ⟨eb _ ou,uv,Q.symm (eb _ ov)⟩)

end Erdos151.Order67.Master.Path128
