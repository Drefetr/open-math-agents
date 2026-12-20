import order67_lean.failure65.Isolate
import order67_lean.failure65.Triple

/-! The ten padded codes containing K₃,₃,₃ have just two layouts.
Positions 3 and 4 are left out of the base in either layout. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

private abbrev Pos := Fin 11

private def link (code : Nat) (i j : Pos) : Bool :=
  decide (i ≠ j) && code.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)

private abbrev block (f : Pos → V) (L : List Pos) : Set67 :=
  fun x => ∃ i ∈ L, f i = x

private theorem block_size {f : Pos → V} (inj : ∀ i j, f i = f j → i = j)
    {a b c : Pos} (n : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    count (block f [a,b,c]) = 3 := by
  let S := fun x => x = f a ∨ x = f b
  let T := fun x => S x ∨ x = f c
  have ea : f b ≠ f a := fun e => n.1 (inj _ _ e.symm)
  have ec : ¬ S (f c) :=
    fun e => e.elim (fun h => n.2.1 (inj _ _ h.symm)) (fun h => n.2.2 (inj _ _ h.symm))
  have h := count_lt (T := S) (S := fun x => x = f a)
    (fun _ e => .inl e) (.inr rfl : S (f b)) ea
  have k := count_lt (T := T) (S := S) (fun _ e => .inl e) (.inr rfl : T (f c)) ec
  have u := count_cover_le (U := T) (S := S) (T := fun x => x = f c) (fun _ e => e)
  have w := count_cover_le (U := S) (S := fun x => x = f a) (T := fun x => x = f b)
    (fun _ e => e)
  have eq : block f [a,b,c] = T := by
    funext x
    simp [block,T,S,or_assoc,eq_comm]
  rw [count_singleton] at h u
  rw [count_singleton,count_singleton] at w
  rw [eq]
  omega

private theorem block_join {K : Host} {f : Pos → V} {code : Nat}
    (real : ∀ i j, K.adj (f i) (f j) ↔ link code i j = true) {L M : List Pos}
    (join : ∀ i ∈ L, ∀ j ∈ M, link code i j = true) :
    Joined K (block f L) (block f M) := by
  rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  exact (real i j).mpr (join i hi j hj)

private theorem layouts {code : Nat}
    (mem : code ∈ tripleCodes) :
    ∃ b c : Pos, ((b = 7 ∧ c = 10) ∨ (b = 10 ∧ c = 7)) ∧
      (∀ i ∈ [0,1,2], ∀ j ∈ [5,6,b], link code i j = true) ∧
      (∀ i ∈ [0,1,2], ∀ j ∈ [8,9,c], link code i j = true) ∧
      (∀ i ∈ [5,6,b], ∀ j ∈ [8,9,c], link code i j = true) := by
  simp only [tripleCodes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨10,7,by decide⟩
  · exact ⟨10,7,by decide⟩
  all_goals exact ⟨7,10,by decide⟩

theorem decode_triple {K : Host} {W : Set67} {code : Nat}
    (mem : code ∈ tripleCodes)
    (real : Realizes K W code) {v : V} (wv : W v) (iso : ¬ support K v) :
    ∃ A B C z, TripleBase K (fun i => W i ∧ i ≠ v) A B C z := by
  obtain ⟨f,inj,ran,edges⟩ := real
  have link_iff (i j) : K.adj (f i) (f j) ↔ link code i j = true := by
    simp [link,edges]
  obtain ⟨b,c,bc,ab,ac,join⟩ := layouts mem
  let A := block f [0,1,2]
  let B := block f [5,6,b]
  let C := block f [8,9,c]
  have aj : Joined K A B := block_join link_iff ab
  have bj : Joined K A C := block_join link_iff ac
  have cj : Joined K B C := block_join link_iff join
  have a0 : A (f 0) := ⟨0,by decide,rfl⟩
  have b5 : B (f 5) := ⟨5,by simp,rfl⟩
  have wa (i) (a : A i) : W i ∧ i ≠ v := by
    have iv : i ≠ v := fun e => iso ⟨_,e ▸ aj a b5⟩
    obtain ⟨j,_,e⟩ := a
    exact ⟨(ran _).mpr ⟨j,e⟩,iv⟩
  have wb (i) (h : B i) : W i ∧ i ≠ v := by
    have iv : i ≠ v := fun e => iso ⟨_,e ▸ K.symm (aj a0 h)⟩
    obtain ⟨j,_,e⟩ := h
    exact ⟨(ran _).mpr ⟨j,e⟩,iv⟩
  have wc (i) (h : C i) : W i ∧ i ≠ v := by
    have iv : i ≠ v := fun e => iso ⟨_,e ▸ K.symm (bj a0 h)⟩
    obtain ⟨j,_,e⟩ := h
    exact ⟨(ran _).mpr ⟨j,e⟩,iv⟩
  have parts (i) (h : W i) : A i ∨ B i ∨ C i ∨ i = f 3 ∨ i = f 4 := by
    obtain ⟨p,rfl⟩ := (ran i).mp h
    have cover : ∀ p : Pos, p ∈ [0,1,2] ∨ p ∈ [5,6,b] ∨ p ∈ [8,9,c] ∨ p = 3 ∨ p = 4 := by
      rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    rcases cover p with ha|hb|hc|rfl|rfl
    · exact .inl ⟨p,ha,rfl⟩
    · exact .inr (.inl ⟨p,hb,rfl⟩)
    · exact .inr (.inr (.inl ⟨p,hc,rfl⟩))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  have vr : v = f 3 ∨ v = f 4 := by
    rcases parts v wv with ha|hb|hc|h
    · exact ((wa v ha).2 rfl).elim
    · exact ((wb v hb).2 rfl).elim
    · exact ((wc v hc).2 rfl).elim
    · exact h
  obtain ⟨z,wz,ne,pair⟩ : ∃ z, W z ∧ z ≠ v ∧ ∀ i, (i = f 3 ∨ i = f 4) → i ≠ v → i = z := by
    rcases vr with rfl|rfl
    · exact ⟨_,(ran _).mpr ⟨4,rfl⟩,fun h => (by decide : (4 : Pos) ≠ 3) (inj _ _ h),
        fun _ h n => h.resolve_left n⟩
    · exact ⟨_,(ran _).mpr ⟨3,rfl⟩,fun h => (by decide : (3 : Pos) ≠ 4) (inj _ _ h),
        fun _ h n => h.resolve_right n⟩
  refine ⟨A,B,C,z,wa,wb,wc,⟨wz,ne⟩,?_,aj,bj,cj,block_size inj (by decide),
    block_size inj ?_,block_size inj ?_⟩
  · exact fun i h => (parts i h.1).imp_right fun e =>
      e.imp_right fun w => w.imp_right fun u => pair i u h.2
  · rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end Erdos151.Order67.Failure
