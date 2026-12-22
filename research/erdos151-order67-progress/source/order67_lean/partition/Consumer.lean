import order67_lean.partition.Partition

namespace Erdos151.Order67.Partition.Consumer

example {k : Key} {m : Mask} {cs : List Removal} {x : Nat}
    (h : chain k m cs 0 = true) (h₁ : live m x) :
    cs.countP (assigned k x) = 1 := chain_once h h₁

example {t : Table} {ins outs : List Entry} {cs : List Removal}
    (ok : Joined t ins cs outs) (k : Key) (x : Nat) :
    Contains outs k x ↔ Contains ins k x ∧ cs.countP (assigned k x) = 0 :=
  ok.leftover k x

example {t : Table} {is : List Entry} {cs : List Removal}
    (v : Closed t) (p : is.Perm (inputs t)) (q : cs.Perm (removals t))
    {k : Key} {x : Nat} (h : Contains is k x) : cs.countP (assigned k x) = 1 :=
  (v.join.permute p q (.refl [])).once h

example : Block Transfer.table 40681930227712 41781441855488 23 162 := Transfer.verified
example : advance H37.table = Transfer.table := H37.transfer_eq
example : Block Round17.table 38482906972160 45079976738816 9792 89777 := Round17.verified
example : (points Round17.table).Nodup ∧ (points Round17.table).length = 89777 ∧
    ∀ k x, (k,x) ∈ points Round17.table ↔ Contains (inputs Round17.table) k x :=
  Round17.enumerates

example {k : Key} {x : Nat} (h : Contains (inputs Round17.table) k x) :
    (removals Round17.table).countP (assigned k x) = 1 :=
  Round17.once h

variable {G : Type} {P : G → Prop} {R : G → Key → Nat → Prop}

example : Bridge Transfer.table P R →
    Obligation Transfer.table R ⟨"","Floor132"⟩ → Obligation Transfer.table R ⟨"","Mixed"⟩ →
    Obligation Transfer.table R ⟨"","Pure"⟩ → Obligation Transfer.table R ⟨"","Saturated"⟩ →
    ∀ g, ¬ P g := Transfer.exclude

example : Sound (firstPhase H37.table) R →
    Obligation Transfer.table R Transfer.floor132 → Obligation Transfer.table R Transfer.mixed →
    Obligation Transfer.table R Transfer.pureCase → Obligation Transfer.table R Transfer.saturated →
    Sound H37.table R := H37.sound_of_transfer

example : Bridge Round17.table P R → Sound H35.table R → Sound H36.table R →
    Sound H37.table R → Sound H38.table R → Sound H39.table R → Sound H40.table R →
    ∀ g, ¬ P g := Round17.exclude

end Erdos151.Order67.Partition.Consumer
