import order67_lean.master.NinePair125

/-! The two exceptional dense omissions. Four omitted lights forbid a
fifth light with three neighbours there. With a single nine, two such
positions would put six edges on five light neighbours of the nine. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 PathRank
open scoped Classical
open private degree_partition partition_mantel from order67_lean.pathrank.Accounting
open private Eleven.cap Eleven.completeBound Eleven.split Eleven.zeroEdges Eleven.prod from order67_lean.pathrank.Eleven
variable {Q H : Host} {i j t : V} {L R : Set67}

private def add (L : Set67) (i : V) : Set67 := fun u => L u ∨ u = i

private theorem grow (Q : Host) (off : ¬ L i) :
    count (add L i) = count L + 1 ∧
    edges (cut Q (add L i)) = edges (cut Q L) + into Q L i := by
  obtain ⟨n,b⟩ := ComparisonFloors.erase_identity (P := add L i) (x := i) (.inr rfl) Q
  have e : ComparisonFloors.without (add L i) i = L := by
    funext j
    exact propext ⟨fun a => a.1.resolve_right a.2,fun a => ⟨.inl a,fun h => off (h ▸ a)⟩⟩
  have g : into Q (add L i) i = into Q L i :=
    Nat.le_antisymm (count_mono fun _ h => ⟨h.1.resolve_right (fun e => Q.loopless _ (e ▸ h.2)),h.2⟩)
      (count_mono fun _ h => ⟨.inl h.1,h.2⟩)
  rw [e] at n
  rw [e,g,mass_eq,mass_eq] at b
  exact ⟨n.symm,by omega⟩

theorem nine_of_tight (eight : MinEight Q) (ot : omitted Q H t) (dt : 9 ≤ degree Q t)
    (tight : omittedExcess Q H = (omittedHeavy Q H : Int)) : degree Q t = 9 := by
  have b : (omittedHeavy Q H : Int) + (degree Q t - (9:Int)) ≤ omittedExcess Q H := by
    unfold omittedHeavy omittedExcess
    have card : ((degree Q t : Int) - 9) =
        Exterior41.total (fun u => keep (u = t) ((degree Q t : Int) - 9)) := by
      rw [total_keep,count_singleton,Int.natCast_one,Int.one_mul]
    rw [← indicator,card,← total_add]
    apply total_le
    intro u
    by_cases e : u = t
    · subst u
      simp only [keep,weight,ot,ot.1,dt,and_self,if_true]
      omega
    by_cases o : omitted Q H u
    · have := eight u o.1
      simp only [keep,weight,o,o.1,e,if_false,if_true,true_and]
      split <;> omega
    simp [keep,e,o]
  omega

theorem dense_six (eight : MinEight Q) (cov : CatalogueCover Q)
    (light : ∀ i, L i → degree Q i = 8) (heavy : ∀ i, R i → degree Q i = 9)
    (r : count R = 2) (l : count L = 6) :
    edges (cut Q L) + edges (cut Q R) + mass Q R L ≤ 20 := by
  have cl := light_edges (cov.diamond eight) light (by omega)
  have cr := Eleven.completeBound Q R
  rw [l] at cl
  rw [r] at cr
  by_cases any : ∃ t, R t ∧ ∀ i, L i → Q.adj t i
  · obtain ⟨t,rt,sub⟩ := any
    have := nine_cap eight cov (heavy t rt) L sub light
    have up := Eleven.cap Q R L 6 (fun _ _ => Nat.le_trans (count_mono fun _ e => e.1) (Nat.le_of_eq l))
    rw [r] at up
    omega
  have up := Eleven.cap Q R L 5 (by
    intro t rt
    apply Nat.le_of_not_gt
    intro many
    apply any
    refine ⟨t,rt,?_⟩
    intro j lj
    apply Classical.byContradiction
    intro no
    have : into Q L t < count L := count_lt (fun _ h => h.1) lj (fun h => no h.2)
    omega)
  rw [r] at up
  omega

private theorem tiny (k : K4Free Q) (eight : MinEight Q)
    (si : support H i) (qi : support Q i)
    (s : count (omitted Q H) = 4 ∧ 5 ≤ omittedEdges Q H ∨
      count (omitted Q H) = 5 ∧ 8 ≤ omittedEdges Q H)
    (low : (keptDegree Q H i : Int) + count (omitted Q H) ≤ 9) :
    degree Q i = 8 ∧ (keptDegree Q H i : Int) + count (omitted Q H) = 9 := by
  have d := eight i qi
  have part := degree_partition Q H i
  have lt : into Q (omitted Q H) i < count (omitted Q H) := by
    apply Nat.lt_of_not_ge
    intro many
    have cap := partition_mantel (v := i) (A := omitted Q H) k (by
      intro j oj
      apply Classical.byContradiction
      intro no
      have : into Q (omitted Q H) i < count (omitted Q H) :=
        count_lt (fun _ h => h.1) oj (fun h => no h.2)
      omega)
    rw [mass_eq] at cap
    unfold omittedEdges at s
    rcases s with ⟨r,_⟩|⟨r,_⟩ <;> rw [r] at cap <;> omega
  rw [keptDegree,inside_degree si] at low ⊢
  omega

theorem four_lights (diamond : LightDiamond Q) (light : ∀ i, L i → degree Q i = 8)
    (oi : ¬ L i) (di : degree Q i = 8) (l : count L = 4) (m : 4 ≤ edges (cut Q L)) :
    into Q L i ≤ 2 := by
  obtain ⟨n,b⟩ := grow Q oi
  have cap := light_edges (P := add L i) diamond (by
    rintro a (h|rfl)
    · exact light a h
    exact di) (by omega)
  rw [show count (add L i) = 5 by omega] at cap
  omega

theorem five_one (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (n : count (omitted Q H) = 5) (m : 8 ≤ omittedEdges Q H) (l : count L = 4)
    (sub : ∀ i, L i → omitted Q H i) (light : ∀ i, L i → degree Q i = 8)
    (skip : ∀ i, omitted Q H i → L i ∨ i = t)
    (high : 4 ≤ edges (cut Q L)) (si : support H i) (qi : support Q i) :
    5 ≤ (keptDegree Q H i : Int) := by
  apply Int.le_of_not_gt
  intro low
  obtain ⟨di,_⟩ := tiny k eight si qi (.inr ⟨n,m⟩) (by omega)
  have cap := four_lights diamond light (fun h => (sub _ h).2 si) di l high
  have up : into Q (omitted Q H) i ≤ into Q L i + count (fun j => j = t) :=
    count_cover_le fun u h => (skip u h.1).imp_left (fun lu => ⟨lu,h.2⟩)
  rw [count_singleton] at up
  have := degree_partition Q H i
  rw [keptDegree,inside_degree si] at low
  omega

theorem one_low (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (n : count (omitted Q H) = 4) (m : 5 ≤ omittedEdges Q H) (l : count L = 3)
    (sub : ∀ i, L i → omitted Q H i) (light : ∀ i, L i → degree Q i = 8)
    (skip : ∀ i, omitted Q H i → L i ∨ i = t)
    (high : 5 ≤ edges (cut Q L) + into Q L t)
    (si : support H i) (qi : support Q i) (low : (keptDegree Q H i : Int) ≤ 5) :
    (keptDegree Q H i : Int) = 5 ∧ degree Q i = 8 ∧
      Q.adj t i ∧ 2 ≤ into Q L i ∧ 2 ≤ edges (cut Q L) ∧ ∀ j, L j → Q.adj t j := by
  obtain ⟨di,e⟩ := tiny k eight si qi (.inl ⟨n,m⟩) (by omega)
  have de := degree_partition Q H i
  have eq : (keptDegree Q H i : Int) = 5 := by omega
  rw [keptDegree,inside_degree si] at e
  have up : into Q (omitted Q H) i ≤ into Q L i + count (fun j => j = t) :=
    count_cover_le fun u h => (skip u h.1).imp_left (fun lu => ⟨lu,h.2⟩)
  rw [count_singleton] at up
  have cap : into Q L t ≤ count L := count_mono fun _ h => h.1
  obtain ⟨sz,ed⟩ := grow Q (L := L) (i := i) (fun h => (sub _ h).2 si)
  have small := light_edges (P := add L i) (cov.diamond eight) (by
    rintro a (h|rfl)
    · exact light a h
    exact di) (by omega)
  rw [show count (add L i) = 4 by omega] at small
  refine ⟨eq,di,?_,by omega,by omega,?_⟩
  · apply Classical.byContradiction
    intro no
    have : into Q (omitted Q H) i ≤ into Q L i :=
      count_mono fun u h => ⟨(skip u h.1).resolve_right (fun u => no (u ▸ Q.symm h.2)),h.2⟩
    omega
  intro j lj
  apply Classical.byContradiction
  intro no
  have : into Q L t < count L := count_lt (fun _ h => h.1) lj (fun h => no h.2)
  omega

theorem no_two_low (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (n : count (omitted Q H) = 4) (m : 5 ≤ omittedEdges Q H) (l : count L = 3)
    (sub : ∀ i, L i → omitted Q H i) (light : ∀ i, L i → degree Q i = 8)
    (skip : ∀ i, omitted Q H i → L i ∨ i = t) (dt : degree Q t = 9)
    (high : 5 ≤ edges (cut Q L) + into Q L t)
    (si : support H i) (qi : support Q i) (sj : support H j) (qj : support Q j)
    (ne : i ≠ j) (lo : (keptDegree Q H i : Int) ≤ 5)
    (lj : (keptDegree Q H j : Int) ≤ 5) : False := by
  obtain ⟨_,di,ti,ci,mc,all⟩ := one_low k eight cov n m l sub light skip high si qi lo
  obtain ⟨_,dj,tj,cj,_⟩ := one_low k eight cov n m l sub light skip high sj qj lj
  obtain ⟨s1,e1⟩ := grow Q (L := L) (i := i) (fun h => (sub _ h).2 si)
  obtain ⟨s2,e2⟩ := grow Q (L := add L i) (i := j)
    (fun h => h.elim (fun a => (sub _ a).2 sj) (Ne.symm ne))
  have large : into Q L j ≤ into Q (add L i) j :=
    count_mono fun _ h => ⟨.inl h.1,h.2⟩
  have bd := nine_cap eight cov dt (add (add L i) j)
    (by rintro a ((h|rfl)|rfl); exact all _ h; exact ti; exact tj)
    (by rintro a ((h|rfl)|rfl); exact light _ h; exact di; exact dj)
  omega

end Erdos151.Order67.Master.Path125
