import order67_lean.master.LooseRates36
import order67_lean.master.LooseCount36
import order67_lean.master.BusySigned36
import order67_lean.master.Saturated36

/-! Route the three charges through the zero outsiders. For three zeros,
a saturated outsider with two high contacts bears all three units.
When there is no such outsider each zero bears just one unit. -/
namespace Erdos151.Order67.Master.Spend36.Loose
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {x v : V}

private inductive Ticket
  | V3
  | W2
  | U2

private def Ticket.supply : Ticket → Nat → Int
  | .V3 => supplyV
  | .W2 => supplyW
  | .U2 => supplyU

private def Ticket.demand : Ticket → Nat → Nat → Int
  | .V3 => demandV
  | .W2 => demandW
  | .U2 => demandU

private def Ticket.ordinary : Ticket → Nat → Int
  | .V3,t => if t ≤ 1 then 1 else 0
  | .W2,t => if t = 0 then 1 else 0
  | .U2,_ => 0

private def Ticket.tight : Ticket → Nat → Int
  | .V3,t => if t = 2 then 3 else 0
  | .W2,t => if t = 1 then 1 else 0
  | .U2,t => if t = 0 then 1 else 0

private def saturated (G : Host) (v : V) : Set67 :=
  fun x => Reduction.bareDegree G x = 12 ∧ zeros G x v ∧
    highBare G v + count (double35 G x) + noContact G x = 12

private noncomputable def ticket (G : Host) (q : Ticket) (x v : V) : Int :=
  keep (active G v)
    (keep (jobs G v x) (q.ordinary (highBare G v)) +
     keep (saturated G v x) (q.tight (highBare G v)))

private theorem credit (G : Host) (q : Ticket) (x v : V) : 0 ≤ ticket G q x v := by
  have left : 0 ≤ q.ordinary (highBare G v) := by
    cases q <;> simp [Ticket.ordinary] <;> split <;> omega
  have right : 0 ≤ q.tight (highBare G v) := by
    cases q <;> simp [Ticket.tight] <;> split <;> omega
  unfold ticket keep
  split <;> [skip; omega]
  split <;> split <;> omega

private theorem receive (f : Facts G) (p : Exterior G) (stop : NoSigning G)
    (done : Complete G) (full : ∀ v, active G v → degree G v = 13) (q : Ticket) (v : V) :
    Exterior41.total (fun x => ticket G q x v) ≤ keep (active G v) (q.supply (highBare G v)) := by
  by_cases a : active G v
  · have top : count (saturated G v) ≤ 2 := saturated_occupancy f done stop p v
    have normal := bound f p done full v
    simp only [ticket,keep_active a,total_add,total_keep]
    by_cases z : highBare G v = 0
    · have n := normal (by omega)
      rw [if_pos z] at n
      cases q <;> simp [Ticket.ordinary,Ticket.tight,Ticket.supply,supplyV,supplyW,supplyU,z] <;>
        omega
    by_cases o : highBare G v = 1
    · have n := normal (by omega)
      rw [if_neg z] at n
      cases q <;> simp [Ticket.ordinary,Ticket.tight,Ticket.supply,supplyV,supplyW,supplyU,o] <;>
        omega
    have two : ¬ highBare G v ≤ 1 := by omega
    by_cases t : highBare G v = 2
    · cases q <;> simp [Ticket.ordinary,Ticket.tight,Ticket.supply,supplyV,supplyW,supplyU,t]
      omega
    cases q <;> simp [Ticket.ordinary,Ticket.tight,Ticket.supply,supplyV,supplyW,supplyU,two,z,o,t]
  simp [ticket,keep,a]
where
  keep_active (a : active G v) (i : Int) : keep (active G v) i = i := if_pos a

private theorem allZeros (G : Host) (q : Ticket) (x : V)
    (pay : ∀ v, zeros G x v → 1 ≤ ticket G q x v) :
    (noContact G x : Int) ≤ Exterior41.total (ticket G q x) := by
  change (count (zeros G x) : Int) ≤ _
  rw [← indicator]
  apply Exterior41.total_le
  intro v
  unfold keep
  split
  · next h => exact pay v h
  exact credit G q x v

private theorem three (f : Facts G) (p : Exterior G) (stop : NoSigning G) (done : Complete G)
    (hx : Reduction.bareDegree G x = 12) (k : count (double35 G x) = 7) (z : noContact G x = 3) :
    3 ≤ Exterior41.total (ticket G .V3 x) := by
  by_cases low : ∀ i, zeros G x i → highBare G i ≤ 1
  · have pay (v : V) (hv : zeros G x v) : 1 ≤ ticket G .V3 x v := by
      have a := active_zero f p done hx hv
      have j : jobs G v x := ⟨hx,hv,by omega,fun _ => ⟨z,low⟩⟩
      have h := low v hv
      have n : highBare G v ≠ 2 := by omega
      simp [ticket,keep,a,j,Ticket.ordinary,Ticket.tight,h,n]
    have := allZeros G .V3 x pay
    omega
  have hit : ∃ v, zeros G x v ∧ ¬ highBare G v ≤ 1 := by
    apply Classical.byContradiction
    intro no
    exact low fun i hi => Classical.byContradiction fun n => no ⟨i,hi,n⟩
  obtain ⟨v,hv,big⟩ := hit
  have a := active_zero f p done hx hv
  have := busy_point_signed36 f done stop p hx hv
  have s : saturated G v x := ⟨hx,hv,by omega⟩
  have t : highBare G v = 2 := by omega
  have pay : 3 ≤ ticket G .V3 x v := by
    simp [ticket,keep,a,s,Ticket.ordinary,Ticket.tight,t]
  have le : Exterior41.total (fun i => keep (i = v) 3) ≤ Exterior41.total (ticket G .V3 x) := by
    apply Exterior41.total_le
    intro i
    by_cases e : i = v
    · subst i; simpa [keep] using pay
    simpa [keep,e] using credit G .V3 x i
  rw [total_keep,count_singleton] at le
  omega

private theorem ordinary (f : Facts G) (p : Exterior G) (stop : NoSigning G)
    (done : Complete G) (hx : Reduction.bareDegree G x = 12)
    (k : count (double35 G x) + noContact G x = 11) :
    (noContact G x : Int) ≤ Exterior41.total (ticket G .W2 x) := by
  apply allZeros
  intro v hv
  have a := active_zero f p done hx hv
  have := busy_point_signed36 f done stop p hx hv
  by_cases z : highBare G v = 0
  · have j : jobs G v x := ⟨hx,hv,by omega,fun h => by omega⟩
    simp [ticket,keep,a,j,Ticket.ordinary,Ticket.tight,z]
  have s : saturated G v x := ⟨hx,hv,by omega⟩
  have t : highBare G v = 1 := by omega
  simp [ticket,keep,a,s,Ticket.ordinary,Ticket.tight,t]

private theorem tight (f : Facts G) (p : Exterior G) (stop : NoSigning G)
    (done : Complete G) (hx : Reduction.bareDegree G x = 12)
    (k : count (double35 G x) + noContact G x = 12) :
    (noContact G x : Int) ≤ Exterior41.total (ticket G .U2 x) := by
  apply allZeros
  intro v hv
  have a := active_zero f p done hx hv
  have := busy_point_signed36 f done stop p hx hv
  have s : saturated G v x := ⟨hx,hv,by omega⟩
  have t : highBare G v = 0 := by omega
  simp [ticket,keep,a,s,Ticket.ordinary,Ticket.tight,t]

private theorem pay (f : Facts G) (p : Exterior G) (stop : NoSigning G) (done : Complete G)
    (q : Ticket) (x : V) :
    keep (Reduction.bareDegree G x = 12) (q.demand (count (double35 G x)) (noContact G x)) ≤
      Exterior41.total (ticket G q x) := by
  have pos : 0 ≤ Exterior41.total (ticket G q x) := by
    rw [← total_zero]
    exact Exterior41.total_le (credit G q x)
  unfold keep
  split
  · next h =>
      cases q with
      | V3 =>
        change demandV _ _ ≤ _
        unfold demandV
        split
        · next e => exact three f p stop done h e.1 e.2
        exact pos
      | W2 =>
        change demandW _ _ ≤ _
        unfold demandW
        split
        · next e => have := ordinary f p stop done h (by omega); omega
        split
        · next e => have := ordinary f p stop done h (by omega); omega
        exact pos
      | U2 =>
        change demandU _ _ ≤ _
        unfold demandU
        split
        · next e => have := tight f p stop done h (by omega); omega
        split
        · next e => have := tight f p stop done h (by omega); omega
        exact pos
  exact pos

theorem charges (f : Facts G) (p : Exterior G) (stop : NoSigning G) (done : Complete G)
    (full : ∀ v, active G v → degree G v = 13) :
    Covers G supplyV demandV ∧ Covers G supplyW demandW ∧ Covers G supplyU demandU := by
  have all (q : Ticket) : Covers G q.supply q.demand := by
    have rows := Exterior41.total_le (pay f p stop done q)
    rw [transpose (ticket G q)] at rows
    exact Int.le_trans rows (Exterior41.total_le (receive f p stop done full q))
  exact ⟨all .V3,all .W2,all .U2⟩

end Erdos151.Order67.Master.Spend36.Loose
#print axioms Erdos151.Order67.Master.Spend36.Loose.charges
