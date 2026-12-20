import order67_lean.master.NineInside

/-! Transfer each checked nine-link subset through its witness chart. -/
namespace Erdos151.Order67.Master.NineInside
open Reduction Exterior41
open PathRank hiding checked
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private LightLinks.pairsOn LightLinks.selected LightLinks.transport LightLinks.pack
  LightLinks.reads from order67_lean.pathrank.LinkCap

open private cover scan matrices covered checked from order67_lean.master.NineInside

private theorem represent {n : Nat} (sz : n = 9) (f : Fin n → Prop) :
    ∃ a ∈ List.range 512, ∀ i : Fin n, a.testBit i.val = true ↔ f i := by
  let L := (List.finRange n).filter fun i => decide (f i)
  refine ⟨LightLinks.pack L % (2^9),List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  intro i
  have lt : i.val < 9 := sz ▸ i.isLt
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,LightLinks.reads]
  simp [L]

private theorem light_count {Q : Host} {v : V} {g : Group} {m z a : Nat} {S : Set67}
    (c : Chart Q v g m) (sz : g.rows.length = 9) (mz : z &&& m = z)
    (sub : ∀ i, S i → Q.adj v i)
    (ok : ∀ i : Fin g.rows.length, a.testBit i.val = true ↔ S (c.f i)) :
    count (fun j => S j ∧ degree Q j = 8) ≤ bits g.rows.length (a &&& (511 ^^^ z)) := by
  let P := fun j => S j ∧ ∃ i, c.f i = j ∧ z.testBit i.val = false
  have small : count (fun j => S j ∧ degree Q j = 8) ≤ count P := by
    apply count_mono
    intro j h
    obtain ⟨i,eq⟩ := c.onto j (sub _ h.1)
    refine ⟨h.1,i,eq,?_⟩
    have no : m.testBit i.val = false := by
      have : ¬ 9 ≤ degree Q (c.f i) := by rw [eq,h.2];decide
      simpa using mt (c.heavy i).mp this
    have := congrArg (fun b : Nat => b.testBit i.val) mz
    simpa [no] using this.symm
  apply Nat.le_trans small
  unfold bits
  rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
  apply Nat.le_of_eq
  symm
  apply List.Perm.length_eq
  apply c.perm P _ (fun j h => sub _ h.1)
  intro i
  have mask : (511 : Nat).testBit i.val = true := by
    rw [show (511 : Nat) = 2^9-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_and,Nat.testBit_xor,mask,Bool.and_eq_true,ok]
  simp only [P]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,i,rfl,by simpa using e⟩
  rintro ⟨t,j,e,off⟩
  have := c.inj e
  subst j
  simp [t,off]

theorem nine_bound {Q : Host} (cov : CatalogueCover Q) (v : V)
    (d : degree Q v = 9) (S : Set67) (sub : ∀ i, S i → Q.adj v i) :
    twice (cut Q S) + 4 * (count (fun j => S j ∧ degree Q j = 8) : Int) ≤
      2 * ((count S : Int)-6) * ((count S : Int)-6) + 36 := by
  have sv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨g,hg,m,hm,c,_⟩ := cov v sv (by omega)
  have sz := c.size.trans d
  have which := List.all_eq_true.mp covered _ hg
  simp only [sz,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true] at which
  obtain ⟨p,hp,good⟩ := which
  simp only [cover,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at good
  obtain ⟨z,hz,mz⟩ := good.2 m hm
  obtain ⟨a,ha,ok⟩ := represent sz (fun i => S (c.f i))
  obtain ⟨card,price⟩ := LightLinks.transport c sub ok
  have small := light_count c sz mz sub ok
  have valid := List.all_eq_true.mp checked _ hp
  have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid _ ha) _ hz)
  simp only [fast_eq] at bound
  rw [← good.1] at bound
  unfold LightLinks.pairsOn at price
  rw [card,price] at bound
  omega

end Erdos151.Order67.Master.NineInside
