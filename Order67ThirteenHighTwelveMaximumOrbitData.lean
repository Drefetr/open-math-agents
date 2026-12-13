import Order67ThirteenHighTwelveHighMaximumMask

/-! Replay a representative after a mark-preserving relabelling of the high graph. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def orbitLabel (code : Nat) (i : Fin 13) : Fin 13 :=
  if i.val<9 then ⟨((code >>> (4*i.val))%16)%9,by omega⟩ else i

def OrbitCompatible (outside : Array Nat) (source target code : Nat) : Prop :=
  let f := orbitLabel code
  (∀ i j, f i=f j → i=j) ∧
    (∀ i j : Fin 13, (row (nineDirectRows outside target) i).testBit j =
      (row (nineDirectRows outside source) (f i)).testBit (f j))

instance (outside : Array Nat) (source target code : Nat) : Decidable (OrbitCompatible outside source target code) := by
  unfold OrbitCompatible
  infer_instance

def orbitMaximumInterval (deg a b : Nat) : Prop := ∀ k : Fin 1897, a≤k.val → k.val<b →
  ∀ m : Fin 512, highMaximumEligible (nineExpectedRows k) m = true → pop13 m = deg →
    ∃ t code p : Nat, OrbitCompatible (nineExpectedRows k) m t code ∧
      maxRootMarkReplay (nineExpectedRows k) t p = true

structure OrbitRecord where
  rows : Array Nat
  transports : List (Nat × Nat × Nat)
  representatives : List (Nat × Nat)

def orbitRecordCheck (deg : Nat) (r : OrbitRecord) : Bool :=
  ((List.range 512).all fun m => !(pop13 m == deg && highMaximumEligible r.rows m) ||
    r.transports.any (fun a => a.1 == m)) &&
  (r.transports.all fun a => decide (OrbitCompatible r.rows a.1 a.2.1 a.2.2) &&
    r.representatives.any (fun t => t.1 == a.2.1)) &&
  (r.representatives.all fun t => maxRootMarkReplay r.rows t.1 t.2)

theorem orbit_record_sound {deg : Nat} {r : OrbitRecord} {m : Fin 512}
    (hc : orbitRecordCheck deg r=true) (hm : highMaximumEligible r.rows m = true) (hd : pop13 m=deg) :
    ∃ t code p, OrbitCompatible r.rows m t code ∧ maxRootMarkReplay r.rows t p=true := by
  obtain ⟨h1,hRep⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hTable,hMaps⟩ := Bool.and_eq_true_iff.mp h1
  have h := List.all_eq_true.mp hTable m.val (List.mem_range.mpr m.isLt)
  simp only [hd,beq_self_eq_true,Bool.true_and,hm,Bool.not_true,Bool.false_or] at h
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp h
  obtain ⟨hMap,hTo⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hMaps a ha)
  obtain ⟨t,ht,hEq⟩ := List.any_eq_true.mp hTo
  have hReplay := List.all_eq_true.mp hRep t ht
  refine ⟨a.2.1,a.2.2,t.2,?_,?_⟩
  · rw [← beq_iff_eq.mp he]
    exact of_decide_eq_true hMap
  · change maxRootMarkReplay r.rows t.1 t.2=true at hReplay
    rwa [beq_iff_eq.mp hEq] at hReplay

theorem orbit_interval_join {d a b c : Nat} (h : orbitMaximumInterval d a b)
    (g : orbitMaximumInterval d b c) : orbitMaximumInterval d a c := by
  intro k hl hu
  by_cases he : k.val<b
  · exact h k hl he
  · exact g k (by omega) hu

#print axioms orbit_record_sound
#print axioms orbit_interval_join
end Erdos151.Order67.RankTwelveSupport
