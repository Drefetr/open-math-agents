import order67_lean.selection32.ActiveSlack
import order67_lean.selection32.EightWidth

/-! Triangle-free links on eight vertices admitting no one-exception split have at most twelve
edges. An independent neighbourhood and its at most three non-neighbours
replace the general shortest-odd-cycle estimate at this order. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 ComparisonFloors
open WitnessCore (TriangleFreeOn Split)
open scoped Classical
noncomputable section

namespace EightLink
variable {F : Host} {Y A B : Set67} {v c : V}

private theorem bill_le {n : Nat} (deg : ∀ x, A x → into F B x ≤ n) :
    mass F A B ≤ (count A : Int) * n := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases h : A x
  · simp only [keep,if_pos h]
    exact Int.ofNat_le.mpr (deg x h)
  · simp [keep,h]

private theorem split_mass (part : ∀ x, Y x ↔ A x ∨ B x) (disj : ∀ x, A x → ¬ B x)
    (ind : Independent F A) :
    mass F Y Y = 2*mass F A B + mass F B B := by
  have sides (T : Set67) : mass F Y T = mass F A T + mass F B T := by
    unfold mass
    rw [← total_add]
    apply total_congr
    intro x
    by_cases a : A x
    · simp [keep,part,a,disj x a]
    · simp [keep,part,a]
  have z : mass F A A = 0 := by
    apply Eq.trans _ total_zero
    apply total_congr
    intro x
    by_cases a : A x
    · have e : into F A x = 0 := count_empty (fun y h => ind x y a h.1 h.2)
      simp [e,keep]
    · simp [keep,a]
  rw [sides, mass_symm F A Y, mass_symm F B Y, sides, sides, z, mass_symm F B A]
  omega

private theorem tiny (sz : count B ≤ 4) (bv : B v) (off : ∀ y, B y → ¬ F.adj v y) :
    mass F B B ≤ 6 := by
  have e : into F B v = 0 := count_empty fun y h => off y h.1 h.2
  obtain ⟨s,m⟩ := erase_identity bv F
  have b : mass F (without B v) (without B v) ≤ (count (without B v) : Int) * 2 := by
    apply bill_le (n := 2)
    intro y hy
    have : into F (without B v) y < count (without B v) :=
      count_lt (fun _ h => h.1) hy (fun h => F.loopless _ h.2)
    omega
  omega

private theorem misses (tf : TriangleFreeOn F Y) (sub : ∀ y, B y → Y y)
    (nb : ¬ Independent F B) (a : Y v) : into F B v < count B := by
  have gap : ∃ y, B y ∧ ¬ F.adj v y := by
    apply Classical.byContradiction
    intro no
    have all (y) (hy : B y) : F.adj v y :=
      Classical.byContradiction fun p => no ⟨y,hy,p⟩
    exact nb fun i j p q e => tf v i j a (sub i p) (sub j q)
      ⟨all i p,e,F.symm (all j q)⟩
  obtain ⟨y,h,miss⟩ := gap
  exact count_lt (fun _ t => t.1) h (fun t => miss t.2)

private theorem centre (tf : TriangleFreeOn F Y) (sub : ∀ y, B y → Y y)
    (a : Y v) (eq : into F B v + 1 = count B) :
    ∃ c, B c ∧ Independent F (without B c) := by
  have gap : ∃ c, B c ∧ ¬ F.adj v c := by
    apply Classical.byContradiction
    intro no
    have all : count B ≤ into F B v :=
      count_mono fun y h => ⟨h,Classical.byContradiction fun p => no ⟨y,h,p⟩⟩
    omega
  obtain ⟨c,h,miss⟩ := gap
  have full (y : V) (hy : without B c y) : F.adj v y := by
    apply Classical.byContradiction
    intro no
    have small : into F B v < count (without B c) :=
      count_lt (fun _ t => ⟨t.1,fun e => miss (e ▸ t.2)⟩) hy (fun t => no t.2)
    have := (erase_identity h F).1
    omega
  exact ⟨c,h,fun i j p q e => tf v i j a (sub i p.1) (sub j q.1)
    ⟨full i p,e,F.symm (full j q)⟩⟩

/-- The independent side leaves at least two distinct edges on the other
side, because a single exceptional edge permits restoration. -/
private theorem two_edges (no : ¬ Split F Y) (ind : Independent F A)
    (cover : ∀ x, Y x → A x ∨ B x) :
    ∃ i j p r, B i ∧ B j ∧ F.adj i j ∧ B p ∧ B r ∧ F.adj p r ∧
      ¬ ((i=p ∧ j=r) ∨ (i=r ∧ j=p)) := by
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨fun x => decide (A x),?_⟩
  have right {x y} (hx : Y x) (hy : Y y) (e : F.adj x y)
      (eq : decide (A x) = decide (A y)) : B x ∧ B y := by
    have p := decide_eq_decide.mp eq
    have off : ¬ A x := fun u => ind x y u (p.mp u) e
    exact ⟨(cover x hx).resolve_left off,(cover y hy).resolve_left fun t => off (p.mpr t)⟩
  intro i j p r hi hj ij e hp hr pr f
  obtain ⟨bi,bj⟩ := right hi hj ij e
  obtain ⟨bp,br⟩ := right hp hr pr f
  exact Classical.byContradiction fun h => bad ⟨i,j,p,r,bi,bj,ij,bp,br,pr,h⟩

private theorem four (no : ¬ Split F Y) (ind : Independent F A)
    (cover : ∀ x, Y x → A x ∨ B x)
    (bv : B v) (off : ∀ y, B y → ¬ F.adj v y) : 4 ≤ count B := by
  obtain ⟨i,j,p,r,bi,bj,ij,bp,br,pr,diff⟩ := two_edges no ind cover
  have iv : i ≠ v := fun e => off j bj (e ▸ ij)
  have jv : j ≠ v := fun e => off i bi (F.symm (e ▸ ij))
  have pv : p ≠ v := fun e => off r br (e ▸ pr)
  have rv : r ≠ v := fun e => off p bp (F.symm (e ▸ pr))
  have a : count (without B v) + 1 = count B := (erase_identity bv F).1
  by_cases lo : 4 ≤ count B
  · exact lo
  have rest {t} (bt : B t) (tv : t ≠ v) : t=i ∨ t=j := by
    by_cases h : t=i
    · exact .inl h
    have small : count (without (without B v) i) ≤ 1 := by
      have := (erase_identity (P := without B v) (x := i) ⟨bi,iv⟩ F).1
      omega
    exact .inr (one small ⟨⟨bt,tv⟩,h⟩ ⟨⟨bj,jv⟩,fun e => F.loopless _ (e ▸ ij)⟩)
  exfalso
  rcases rest bp pv with h|h <;> rcases rest br rv with g|g
  · exact F.loopless _ ((h.trans g.symm) ▸ pr)
  · exact diff (.inl ⟨h.symm,g.symm⟩)
  · exact diff (.inr ⟨g.symm,h.symm⟩)
  · exact F.loopless _ ((h.trans g.symm) ▸ pr)

private theorem many (no : ¬ Split F Y) (left : Independent F A)
    (right : Independent F B) (cover : ∀ x, Y x → A x ∨ (B x ∨ x = c)) :
    2 ≤ into F B c := by
  obtain ⟨i,j,p,r,bi,bj,ij,bp,br,pr,diff⟩ := two_edges no left cover
  by_cases good : 2 ≤ into F B c
  · exact good
  have orient {x y} (bx : B x ∨ x = c) (by' : B y ∨ y = c) (xy : F.adj x y) :
      ∃ w, (B w ∧ F.adj c w) ∧ ((x = c ∧ y = w) ∨ (x = w ∧ y = c)) := by
    rcases bx with hx|rfl <;> rcases by' with hy|rfl
    · exact (right x y hx hy xy).elim
    · exact ⟨x,⟨hx,F.symm xy⟩,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨y,⟨hy,xy⟩,.inl ⟨rfl,rfl⟩⟩
    · exact (F.loopless _ xy).elim
  obtain ⟨u,hu,ou⟩ := orient bi bj ij
  obtain ⟨w,hw,ow⟩ := orient bp br pr
  have e : u = w := one (A := fun v => B v ∧ F.adj c v)
    (show into F B c ≤ 1 by omega) hu hw
  exfalso
  apply diff
  subst w
  rcases ou with ⟨l,r'⟩|⟨l,r'⟩ <;> rcases ow with ⟨s,t⟩|⟨s,t⟩ <;> simp [l,r',s,t]

private theorem star (tf : TriangleFreeOn F Y) (no : ¬ Split F Y)
    (part : ∀ x, Y x ↔ A x ∨ B x) (ind : Independent F A) (bc : B c)
    (rest : Independent F (without B c)) (sizeA : count A = 4) (sizeB : count B = 4)
    (bv : B v) (off : ∀ y, B y → ¬ F.adj v y)
    (degreeB : ∀ x, A x → into F B x ≤ 3) :
    2*mass F A B + mass F B B ≤ 24 := by
  have hit : 2 ≤ into F A c := by
    apply many no rest ind
    intro y h
    rcases (part y).mp h with a|b
    · exact .inr (.inl a)
    by_cases e : y=c
    · exact .inr (.inr e)
    · exact .inl ⟨b,e⟩
  have big : 2 ≤ into F B c := by
    have t : 2 ≤ into F (without B c) c := by
      apply many no ind rest
      intro y h
      rcases (part y).mp h with a|b
      · exact .inl a
      by_cases e : y=c
      · exact .inr (.inr e)
      · exact .inr (.inl ⟨b,e⟩)
    exact Nat.le_trans t (count_mono fun _ h => ⟨h.1.1,h.2⟩)
  have iz : mass F (without B c) (without B c) = 0 := by
    apply Eq.trans _ total_zero
    apply total_congr
    intro x
    by_cases h : without B c x
    · have e : into F (without B c) x = 0 := count_empty (fun y t => rest x y h t.1 t.2)
      simp [keep,e]
    · simp [keep,h]
  obtain ⟨_,m⟩ := erase_identity bc F
  rw [iz] at m
  have vc : v ≠ c := by
    intro e
    subst v
    have zero : into F B c = 0 := count_empty fun y h => off y h.1 h.2
    omega
  have deg : into F B c ≤ 2 := by
    have h : into F B c < count (without B v) :=
      count_lt (fun _ t => ⟨t.1,fun e => off c bc (F.symm (e ▸ t.2))⟩)
        ⟨bc,Ne.symm vc⟩ (fun t => F.loopless _ t.2)
    have := (erase_identity bv F).1
    omega
  have sharpen : mass F A B + (into F A c : Int) ≤ (count A : Int)*3 := by
    unfold mass into
    rw [← indicator,← total_keep,← total_add]
    apply total_le
    intro z
    by_cases az : A z
    · by_cases e : F.adj c z
      · have dis : into F B z + into F B c ≤ count B := by
          apply count_disjoint_le (fun _ t => t.1) (fun _ t => t.1)
          intro w p q
          exact tf z c w ((part z).mpr (.inl az)) ((part c).mpr (.inr bc))
            ((part w).mpr (.inr p.1)) ⟨F.symm e,q.2,F.symm p.2⟩
        simp only [keep,if_pos az,if_pos (And.intro az e)]
        unfold into at dis big
        omega
      · have := degreeB z az
        unfold into at this
        simp [keep,az,e]
        omega
    · simp [keep,az]
  rw [sizeA] at sharpen
  omega

/-- At a vertex with at least four neighbours, the other side has size
exactly four and includes an isolate. If there is a row of three cross
edges, the two required edges on the other side form a star. Moving its
centre forces at least two rows with at most two cross edges. -/
theorem bound (tf : TriangleFreeOn F Y) (sz : count Y = 8) (no : ¬ Split F Y) :
    mass F Y Y ≤ 24 := by
  by_cases hi : ∃ v, Y v ∧ 4 ≤ into F Y v
  · obtain ⟨v,hv,d⟩ := hi
    let A : Set67 := fun y => Y y ∧ F.adj v y
    let B : Set67 := fun y => Y y ∧ ¬ F.adj v y
    have bv : B v := ⟨hv,F.loopless _⟩
    have off (y) (hy : B y) : ¬ F.adj v y := hy.2
    have sub (y) (hy : B y) : Y y := hy.1
    have part (y) : Y y ↔ A y ∨ B y := by
      by_cases e : F.adj v y <;> simp [A,B,e]
    have aj : ∀ y, A y → ¬ B y := fun _ p t => t.2 p.2
    have size : count A + count B = 8 := by
      rw [← sz]
      exact Nat.le_antisymm (count_disjoint_le (fun _ t => t.1) sub aj)
        (count_cover_le fun y h => (part y).mp h)
    change 4 ≤ count A at d
    have independent : Independent F A :=
      fun x y a b e => tf v x y hv a.1 b.1 ⟨a.2,e,F.symm b.2⟩
    have cover := fun y => (part y).mp
    have other := four no independent cover bv off
    have bad : ¬ Independent F B := by
      obtain ⟨i,j,_,_,bi,bj,ij,_⟩ := two_edges no independent cover
      exact fun h => h i j bi bj ij
    have upper (y) (hy : A y) : into F B y < count B := misses tf sub bad hy.1
    rw [split_mass part aj independent]
    by_cases big : ∃ y, A y ∧ 3 ≤ into F B y
    · obtain ⟨y,ay,h⟩ := big
      have := upper y ay
      obtain ⟨c,bc,rest⟩ := centre tf sub ay.1 (by omega : into F B y + 1 = count B)
      exact star tf no part independent bc rest (by omega) (by omega) bv off
        (fun z az => by have := upper z az; omega)
    have few : mass F A B ≤ (count A : Int)*2 := by
      apply bill_le (n := 2)
      intro y h
      have small : ¬ 3 ≤ into F B y := fun t => big ⟨y,h,t⟩
      omega
    have boundB := tiny (by omega : count B ≤ 4) bv off
    omega
  · have low : mass F Y Y ≤ (count Y : Int)*3 := by
      apply bill_le (n := 3)
      intro v h
      have : ¬ 4 ≤ into F Y v := fun e => hi ⟨v,h,e⟩
      omega
    omega

end EightLink

variable {G : Host} {x : V}

theorem eight_edges (k : K4Free G) (cap : Cap G) (hx : fives G x) :
    mass (marked G) ((marked G).adj x) ((marked G).adj x) ≤ 24 := by
  apply EightLink.bound _ (five_degrees k cap hx).2.1 (eight_no_split k cap hx)
  exact fun i j l a b d t => k x i j l a.1 b.1 d.1 (t.mono (marked_sub G))

theorem eight_facts (k : K4Free G) (cap : Cap G) (hx : fives G x) : EightFacts G x :=
  ⟨eight_width64 k cap hx,eight_edges k cap hx⟩

/-- No separate input about the neighbours' excesses is needed. -/
theorem Six.active_roots {mode : Mode} {c : Triple} {a : Paint} (s : Six G x mode c a)
    (fees : Charges12) (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (m : mode = .slack) (i : Fin 3) :
    320 + 20*activeAt G x ≤ 7*((s.first i).insideL + (s.second i).insideL) :=
  s.active_slack fees k cap hx (eight_facts k cap hx) m i

end
end Erdos151.Order67.Selection32
