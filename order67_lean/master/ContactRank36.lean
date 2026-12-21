import order67_lean.master.Spend36

/-! Count high vertices at distance two from a low vertex of degree thirteen.
Each outside high either has two contacts or uses up a distinct singleton
slot at a neighbour. Every unused slot strengthens the bound by one. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {v x x' y z : V}

namespace HighContacts

def single (G : Host) (v x y : V) : Prop :=
  high G x ∧ ¬ G.adj v x ∧ G.adj v y ∧ G.adj x y ∧
    ∀ w, G.adj v w → G.adj x w → w = y

def missed (G : Host) (v y : V) : Prop := G.adj v y ∧ ¬ ∃ x, single G v x y

theorem bareHigh (f : Facts G) (p : Spend36.Exterior G) (h : high G x) (e : G.adj y x) :
    Reduction.Bare G y x := by
  refine ⟨e,fun m => ?_⟩
  have j : (Lower33.J G).adj y x := by rw [p.exactMarks]; exact ⟨e,m⟩
  have := WitnessCore.active_low f.free f.cap j.2.2
  change 6 ≤ Reduction.bareDegree G x at h
  omega

private theorem fixes (lo : ¬ high G v) (s : single G v x y) : repair G v x y := by
  refine ⟨⟨fun e => lo (e ▸ s.1),s.2.1⟩,s.2.2.1,s.2.2.2.1,?_,?_⟩
  · exact fun i hi e => hi.2 (s.2.2.2.2 _ hi.1 e.1)
  exact fun i hi _ _ e => hi.2 (s.2.2.2.2 _ hi.1 e.1)

theorem unique (f : Facts G) (p : Spend36.Exterior G) (lo : ¬ high G v)
    (d : degree G v = 13) (s : single G v x y) (s' : single G v x' y) : x = x' := by
  apply Classical.byContradiction
  intro ne
  have e := pair_adj f.free f.cap d (fixes lo s) (fixes lo s') ne
  exact (bareHigh f p s'.1 e).2 ⟨y,G.symm s.2.2.2.1,G.symm s'.2.2.2.1⟩

private theorem column (f : Facts G) (p : Spend36.Exterior G) (lo : ¬ high G v)
    (d : degree G v = 13) (y : V) :
    Exterior41.total (fun x => keep (single G v x y) 1) + keep (missed G v y) 1 ≤
      keep (G.adj v y) 1 := by
  rw [indicator]
  by_cases some : ∃ x, single G v x y
  · have off : ¬ missed G v y := fun h => h.2 some
    obtain ⟨x,s⟩ := some
    have one : count (fun x => single G v x y) ≤ 1 := by
      rw [← count_singleton x]
      apply count_mono
      exact fun _ t => unique f p lo d t s
    simp only [keep,if_neg off,if_pos s.2.2.1]
    rw [Int.add_zero]
    exact Int.ofNat_le.mpr one
  rw [count_empty (fun i h => some ⟨i,h⟩)]
  simp [missed,some]

private def contact (G : Host) (v x y : V) : Prop :=
  G.adj v y ∧ Reduction.Bare G y x ∧ high G x

private theorem row (f : Facts G) (p : Spend36.Exterior G)
    (d : degree G v = 13) (x : V) :
    keep (high G x) 2 ≤ keep (Reduction.Bare G v x ∧ high G x) 2 +
      Exterior41.total (fun y => keep (contact G v x y) 1) +
      Exterior41.total (fun y => keep (single G v x y) 1) := by
  rw [indicator,indicator]
  by_cases hx : high G x
  case neg => simp [keep,hx]; omega
  by_cases e : G.adj v x
  · simp [keep,hx,bareHigh f p hx e]; omega
  have hits : ∃ y, G.adj v y ∧ G.adj x y := by
    apply Classical.byContradiction
    intro no
    have fit : fits G (G.adj v) x :=
      ⟨fun y h g => no ⟨y,h,g.1⟩,fun y h _ _ g => no ⟨y,h,g.1⟩⟩
    have : degree G v < 13 :=
      Nat.lt_of_lt_of_le (add_one e) (f.cap _ (safe_fit (safe_neighbourhood f.free v) fit))
    omega
  obtain ⟨y,vy,xy⟩ := hits
  have hit (i) (vi : G.adj v i) (xi : G.adj x i) :
      contact G v x i := ⟨vi,bareHigh f p hx (G.symm xi),hx⟩
  have hy := hit y vy xy
  have floor : 2 ≤ count (contact G v x) + count (single G v x) := by
    by_cases two : 2 ≤ count (contact G v x)
    · omega
    have s : single G v x y := ⟨hx,e,vy,xy,fun w vw xw =>
      Exterior41.one (by omega : count (contact G v x) ≤ 1) (hit w vw xw) hy⟩
    have a : count (fun i => i = y) ≤ count (contact G v x) :=
      count_mono (fun _ h => h.symm ▸ hy)
    have b : count (fun i => i = y) ≤ count (single G v x) :=
      count_mono (fun _ h => h.symm ▸ s)
    rw [count_singleton] at a b
    omega
  simp only [keep,if_pos hx]
  split <;> omega

theorem count_slots (f : Facts G) (p : Spend36.Exterior G) (lo : ¬ high G v)
    (d : degree G v = 13) :
    2*(Reduction.highCount G : Int) + count (missed G v) ≤
      13 + 2*(highBare G v : Int) + neighbours G (fun y => (highBare G y : Int)) v := by
  have a := Exterior41.total_le (row f p d)
  have b := Exterior41.total_le (column f p lo d)
  have col (y : V) : Exterior41.total (fun x => keep (contact G v x y) 1) =
      keep (G.adj v y) (highBare G y : Int) := by
    by_cases h : G.adj v y
    · simp only [contact,h,true_and]
      rw [indicator,keep,if_true]
      rfl
    simp [contact,h,keep]
  rw [total_keep,total_add,total_add,total_keep,transpose,transpose
    (fun x y => keep (single G v x y) 1)] at a
  rw [Exterior41.total_congr col] at a
  rw [total_add,indicator (missed G v),indicator (G.adj v)] at b
  change count (G.adj v) = 13 at d
  let slots := Exterior41.total fun y => Exterior41.total (fun x => keep (single G v x y) 1)
  change (Reduction.highCount G : Int)*2 ≤ (highBare G v : Int)*2 +
    neighbours G (fun y => (highBare G y : Int)) v + slots at a
  change slots + (count (missed G v) : Int) ≤ (count (G.adj v) : Int) at b
  omega

end HighContacts

theorem high_contacts36 (f : Facts G) (p : Spend36.Exterior G)
    (h : Reduction.highCount G = 36) {v : V} (lo : ¬ high G v) (d : degree G v = 13) :
    59 + (count (HighContacts.missed G v) : Int) ≤
      2*(highBare G v : Int) + neighbours G (fun y => (highBare G y : Int)) v := by
  have := HighContacts.count_slots f p lo d
  omega

end Erdos151.Order67.Master
