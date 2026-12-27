import ZProfile177
import SpectrumInterval
import ZPrices

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
variable {b : Layers.Branch} {f : Fork.Support} {h a X Z n : ℕ}
  {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}

theorem jointBare.high (p : jointBare b f h a X n D L U sharp) :
    Fork.passes f.high D (highMass L) :=
  p.1.1.1.1.2.1.2

theorem jointZ.support (p : jointZ b f h a X Z n D L U sharp) :
    (if f.high then 0 < Z else Z = 0) := by
  have pos := p.1.1.live.1.1.1.2.1.1
  have flag := p.1.high
  rw [Fork.passes,p.2] at flag
  split at flag <;> rename_i hflag
  · simp only [hflag,if_true]
    by_contra! h
    rw [show Z = 0 by omega] at flag
    simp at flag
    omega
  · have zero := (mul_eq_zero.mp flag).resolve_left (ne_of_gt pos)
    simpa [hflag] using zero

/-- The unrestricted profile definition already forces the search bounds.
    Both deleted roles contribute to Z, each with weight at most one. -/
theorem jointZ.valid (p : jointZ b f h a X Z n D L U sharp) : ZCount.valid 35 f Z := by
  obtain ⟨pos,_,_,pre,last,_⟩ := p.1.1.live.1.1.1.2.1
  have bound : highMass L ≤ count (withTags L (tags U)) Role.pre +
      count (withTags L (tags U)) Role.last := by
    have eq : ws (withTags L (tags U)) (fun y => if y.gone then Fork.high y.e else 0) =
        highMass L :=
      At178.hostSum_eq L (tags U)
        (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph,Sample.gone])
    rw [← eq,count,count,← At178.ws_plus]
    apply Seven.ws_mono
    rintro ⟨_,role,_,_,_,_⟩ _
    cases role <;> simp [Sample.gone,Fork.high] <;> split <;> omega
  rw [pre,last,p.2] at bound
  have le : (Z:ℤ) ≤ 36 := le_of_mul_le_mul_left (by linear_combination bound) pos
  exact ⟨by omega,p.support⟩

theorem jointZ.unique {Y : ℕ} {V : Entries} (p : jointZ b f h a X Z n D L U sharp)
    (q : jointZ b f h a X Y n D L V sharp) : Z = Y := by
  have pos := p.1.1.live.1.1.1.2.1.1
  exact_mod_cast mul_left_cancel₀ (ne_of_gt pos) (p.2.symm.trans q.2)

/-- At the exhibited minimum all high weight is concentrated on the
    first deletion type. In particular no row has deletion excess 12. -/
theorem jointZ.concentrated (p : jointZ b f h a X (ZCount.least f) n D L U sharp)
    (unit : firstUnit D L (First.root f)) {y} (hy : y ∈ L)
    (gone : y.2.gone) (large : 12 ≤ y.2.e) :
    f.high = true ∧ y.2.role = Role.pre ∧ y.2.x = First.root f ∧ y.2.e = 13 ∧ y.2.B = 0 := by
  let paid : Sample → ℤ := fun i => if f.high then firstWeight (First.root f) i else 0
  have le : D*ZCount.least f ≤ ws L paid := by
    cases flag : f.high
    · simp [ZCount.least,paid,flag,ws]
    · simpa [paid,ZCount.least,flag,firstMass] using unit.1
  let rest (i : Sample) : ℤ :=
    if i.gone ∧ 12 ≤ i.e ∧ paid i = 0 then 1 else 0
  have bound : ws L paid + ws L rest ≤ highMass L := by
    rw [← At178.ws_plus]
    apply Seven.ws_mono
    intro i _
    by_cases flag : f.high
    · by_cases hit : i.2.role = Role.pre ∧ First.matchesRow (First.root f) i.2.x i.2.e i.2.B
      · have g : i.2.gone := Or.inl hit.1
        have e : i.2.e = 13 := by rw [hit.2.2.1,First.root,if_pos flag]; rfl
        have pos : paid i.2 = 1 := by simp only [paid,flag,if_true,firstWeight,if_pos hit]
        simp [rest,pos,g,e,Fork.high]
      · have off : paid i.2 = 0 := by simp only [paid,flag,if_true,firstWeight,if_neg hit]
        by_cases g : i.2.gone <;> by_cases e : 12 ≤ i.2.e <;> simp [rest,off,g,e,Fork.high]
    · by_cases g : i.2.gone <;> by_cases e : 12 ≤ i.2.e <;> simp [rest,paid,flag,g,e,Fork.high]
  have pos := (of_decide_eq_true (List.all_eq_true.mp p.1.1.live.1.1.1.1 y hy)).1
  have used : paid y.2 ≠ 0 := by
    intro off
    have term : (y.1:ℤ)*rest y.2 ≤ ws L rest := by
      apply List.single_le_sum _ _ (List.mem_map_of_mem hy)
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      simp only [rest]
      split <;> simp
    rw [show rest y.2 = 1 by simp [rest,gone,large,off],mul_one] at term
    rw [p.2] at bound
    omega
  have flag : f.high = true := by
    by_contra off
    exact used (by simp [paid,off])
  have ok : y.2.role = Role.pre ∧ First.matchesRow (First.root f) y.2.x y.2.e y.2.B := by
    by_contra miss
    exact used (by simp only [paid,flag,if_true,firstWeight,if_neg miss])
  refine ⟨flag,ok.1,(First.same_iff.mp ok.2.1).symm,?_,?_⟩
  · rw [ok.2.2.1,First.root,if_pos flag]; rfl
  · rw [ok.2.2.2,First.root,if_pos flag]; rfl

end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.High
open Erdos151.PriceCheck.Paired.Live
open LiveCell Spectrum

variable {b : Layers.Branch} {f : Fork.Support} {h a X Z : ℕ}

/-- The new linear equality fixes Z before mixing the endpoints. -/
def Family (b : Layers.Branch) (f : Fork.Support) (h a Z : ℕ) (D T : ℤ) :=
  ∃ L U, firstUnit D L (First.root f) ∧ (∀ sharp, jointEight b f h a 177 D L U sharp) ∧
    bareMass L U = T ∧ highMass L = D*Z

theorem Family.add {D E T W : ℤ} (p : Family b f h a Z D T) (q : Family b f h a Z E W) :
    Family b f h a Z (D+E) (T+W) := by
  obtain ⟨L,U,left,pl,rfl,cl⟩ := p
  obtain ⟨R,V,right,pr,rfl,cr⟩ := q
  have first := first_append left right
  refine ⟨_,_,first,fun sharp => eight_join (pl sharp) (pr sharp) first,crossing_sum L R U V,?_⟩
  rw [add_mul,← cl,← cr]
  exact sum_append L R (fun y => if y.gone then Fork.high y.e else 0)

theorem Fixed.family (p : Fixed b f h a X Z) :
    ∃ d : ℤ, 0 < d ∧ Family b f h a Z d (d*X) := by
  obtain ⟨d,L,U,unit,all⟩ := p
  exact ⟨d,(all false).1.1.live.1.1.1.2.1.1,L,U,unit,fun s => (all s).1.1,
    (all false).1.2,(all false).2⟩

theorem common {lo hi : ℕ} (left : Fixed b f h a lo Z) (right : Fixed b f h a hi Z) :
    ∃ D : ℤ, 0 < D ∧ ∀ x : ℕ, lo ≤ x → x ≤ hi →
      ∃ L U, firstUnit D L (First.root f) ∧ ∀ sharp, jointZ b f h a x Z 177 D L U sharp := by
  obtain ⟨d,pd,u⟩ := left.family
  obtain ⟨e,pe,v⟩ := right.family
  obtain ⟨D,pos,all⟩ := interpolate (Family b f h a Z) Family.add pd pe u v
  refine ⟨D,pos,?_⟩
  intro x lower upper
  obtain ⟨L,U,unit,both,cross,eq⟩ := all x lower upper
  exact ⟨L,U,unit,fun s => ⟨⟨both s,cross⟩,eq⟩⟩

theorem zero (flag : f.high = false) (p : Maximum.Fixed b f h a X) :
    Fixed b f h a X 0 := by
  obtain ⟨D,L,U,unit,all⟩ := p
  refine ⟨D,L,U,unit,fun s => ⟨all s,?_⟩⟩
  simpa [Fork.passes,flag] using (all s).high

#print axioms LiveCell.jointZ.support
#print axioms LiveCell.jointZ.valid
#print axioms LiveCell.jointZ.unique
#print axioms LiveCell.jointZ.concentrated
#print axioms Family.add
#print axioms common
#print axioms zero
end Erdos151.Cap21.Limit.High
