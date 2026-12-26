import HostSystem178

/-! An integer case split followed by an exact linear contradiction.
    A node branches on a sum of host multiplicities. Each leaf gives
    nonnegative integer multipliers of the inherited lower bounds. -/
namespace Erdos151.Cap21.Limit.At178

def zero : Form := ⟨fun _ => 0,0⟩

def combine (S : List Form) : List (ℕ × ℕ) → Form
  | [] => zero
  | (i,k)::rest =>
    let a := S[i]?.getD zero
    let b := combine S rest
    ⟨fun y => (k:ℤ)*a.coeff y + b.coeff y,(k:ℤ)*a.rhs + b.rhs⟩

private theorem combine_valid {L : Profile} {S : List Form} (hs : Valid L S)
    (terms : List (ℕ × ℕ)) : (combine S terms).Holds L := by
  have hz : zero.Holds L := by simp [zero,Form.Holds,total,ws]
  induction terms with
  | nil => exact hz
  | cons a l ih =>
    obtain ⟨i,k⟩ := a
    have h : (S[i]?.getD zero).Holds L := by
      cases e : S[i]? with
      | none => exact hz
      | some v => exact hs v (List.mem_of_getElem? e)
    have mul (f : Sample → ℤ) : ws L (fun y => (k:ℤ) * f y) = (k:ℤ) * ws L f := by
      clear h hs ih hz
      induction L with
      | nil => simp [ws]
      | cons a L ih =>
        simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]
        ring
    simp only [combine,Form.Holds,total]
    rw [ws_plus,mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)) ih

/-- The label comparison deliberately omits the terminal degree. -/
def same (x y : Sample) : Bool := decide (
  x.role = y.role ∧ x.x.m = y.x.m ∧ x.x.b = y.x.b ∧ x.x.a = y.x.a ∧
  x.x.q = y.x.q ∧ x.x.live = y.x.live ∧ x.e = y.e ∧ x.B = y.B)

def indicator (xs : List Sample) (y : Sample) : ℤ :=
  if xs.any (same y) then 1 else 0

def refutes (P : Profile) (a : Form) : Bool :=
  decide (0 < a.rhs) && P.all fun b => decide (b.2.graph → a.coeff (host b.2) ≤ 0)

private theorem contradiction_of_refutes {L P : Profile} {a : Form}
    (used : usesHosts L P) (bad : refutes P a) (ok : a.Holds L) : False := by
  simp only [refutes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at bad
  have nn : total L a.coeff ≤ 0 := by
    clear ok
    induction L with
    | nil => exact le_rfl
    | cons x L ih =>
      rw [usesHosts,List.all_cons,Bool.and_eq_true] at used
      obtain ⟨on,mem⟩ := Bool.and_eq_true_iff.mp used.1
      obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp mem
      have on' := of_decide_eq_true on
      have sameHost := of_decide_eq_true eq
      have live : b.2.graph := by
        unfold Sample.graph at on' ⊢
        rw [← sameHost.1]
        exact on'
      have he : host x.2 = host b.2 := by
        rcases x with ⟨_,⟨_,⟨_,_,_,_,_⟩,_,_,_⟩⟩
        rcases b with ⟨_,⟨_,⟨_,_,_,_,_⟩,_,_,_⟩⟩
        simp only at sameHost
        rcases sameHost with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        rfl
      have hn := bad.2 b hb live
      rw [← he] at hn
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg x.1) hn) (ih used.2)
  exact (not_lt_of_ge (le_trans ok nn)) bad.1

inductive ProofTree where
  | leaf (terms : List (ℕ × ℕ))
  | split (hosts : List Sample) (n : ℤ) (above below : ProofTree)

def ProofTree.check (P : Profile) (S : List Form) : ProofTree → Bool
  | .leaf terms => refutes P (combine S terms)
  | .split xs n a b =>
    a.check P (⟨indicator xs,n+1⟩ :: S) &&
    b.check P (neg ⟨indicator xs,n⟩ :: S)

theorem ProofTree.sound {P L : Profile} (used : usesHosts L P)
    {S : List Form} (hs : Valid L S) {tree : ProofTree} (ok : tree.check P S) : False := by
  induction tree generalizing S with
  | leaf terms => exact contradiction_of_refutes used ok (combine_valid hs terms)
  | split xs n a b ha hb =>
    rw [check,Bool.and_eq_true] at ok
    by_cases e : n < total L (indicator xs)
    · refine ha ?_ ok.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Int.add_one_le_of_lt e
      · exact hs _ hv
    · refine hb ?_ ok.2
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · change -n ≤ total L (fun y => -indicator xs y)
        rw [total_neg]
        omega
      · exact hs _ hv

#print axioms ProofTree.sound
end Erdos151.Cap21.Limit.At178
