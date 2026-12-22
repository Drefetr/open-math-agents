import order67_lean.partition.Table

namespace Erdos151.Order67.Partition

/-- Strict increase suffices. No converse, digit bound or injectivity is needed. -/
def Key.rank (k : Key) : Nat :=
  ((((k.h * 256 + k.a) * 256 + k.E) * 256 + k.D) * 256 + k.e) * 256 + k.j

def weight (t : Table) := (t.map fun w => population w.input.mask 128).sum

/-- Width is checked for reporting counts only. The coverage proof uses whole masks. -/
structure Block (t : Table) (lo hi n bits : Nat) : Prop extends Closed t where
  ordered : lo ≤ hi
  bounds : ∀ w ∈ t, lo ≤ w.input.key.rank ∧ w.input.key.rank < hi
  width : ∀ w ∈ t, w.input.mask < 2^128
  keys : t.length = n
  pairs : weight t = bits

def scan (lo hi : Nat) (t : Table) : Bool :=
  match t with
  | [] => decide (lo ≤ hi)
  | w :: ws => decide (lo ≤ w.input.key.rank) && decide (w.input.key.rank < hi) &&
      decide (w.input.mask < 2^128) && w.check && w.rest == 0 &&
      scan (w.input.key.rank + 1) hi ws

def checkBlock (t : Table) (lo hi n bits : Nat) : Bool :=
  scan lo hi t && t.length == n && weight t == bits

variable {lo mid hi n b n' b' : Nat} {t u : Table}

theorem Block.append (a : Block t lo mid n b) (d : Block u mid hi n' b') :
    Block (t ++ u) lo hi (n+n') (b+b') := by
  have between := a.ordered
  have upper := d.ordered
  refine { unique := ?_, rows := ?_, empty := ?_, ordered := by omega, bounds := ?_, width := ?_,
           keys := ?_, pairs := ?_ }
  · simp only [inputs, List.map_append, List.nodup_append]
    refine ⟨a.unique,d.unique,?_⟩
    intro k hk q hq eq
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    have h := (a.bounds w hw).2
    rw [eq] at h
    exact Nat.not_lt.mpr (d.bounds z hz).1 h
  · intro w hw
    exact (List.mem_append.mp hw).elim (a.rows w) (d.rows w)
  · unfold residuals
    rw [List.map_append, List.filter_append]
    change residuals t ++ residuals u = []
    rw [a.empty,d.empty]; rfl
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have := a.bounds w hw
      omega
    · have := d.bounds w hw
      omega
  · intro w hw
    exact (List.mem_append.mp hw).elim (a.width w) (d.width w)
  · rw [List.length_append, a.keys, d.keys]
  · unfold weight
    rw [List.map_append, List.sum_append]
    change weight t + weight u = _
    rw [a.pairs,d.pairs]

private theorem scan_sound (ok : scan lo hi t = true) : Block t lo hi t.length (weight t) := by
  induction t generalizing lo with
  | nil =>
    exact { unique := List.nodup_nil, rows := by simp, empty := rfl,
            ordered := of_decide_eq_true ok, bounds := by simp,
            width := by simp, keys := rfl, pairs := rfl }
  | cons w ws ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at ok
    obtain ⟨l,h,lim,v,z,tail⟩ := ok
    have a := ih tail
    refine { unique := ?_, rows := ?_, empty := ?_, ordered := by omega, bounds := ?_, width := ?_,
             keys := rfl, pairs := rfl }
    · rw [inputs,List.map_cons,List.map_cons,List.nodup_cons]
      refine ⟨?_,a.unique⟩
      intro bad
      obtain ⟨i,hi',eq⟩ := List.mem_map.mp bad
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi'
      have low := (a.bounds u hu).1
      rw [eq] at low
      omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact v
      · exact a.rows u hu
    · rw [residuals,List.map_cons,List.filter_cons]
      simp only [Row.output, z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact a.empty
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨l,h⟩
      · have := a.bounds u hu
        omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact lim
      · exact a.width u hu

theorem checked (ok : checkBlock t lo hi n b = true) : Block t lo hi n b := by
  simp only [checkBlock, Bool.and_eq_true, beq_iff_eq] at ok
  rw [← ok.1.2, ← ok.2]
  exact scan_sound ok.1.1

end Erdos151.Order67.Partition
