import TrioBand173_0
import TrioBand173_1
import TrioBand173_2
import TrioBand173_3
import TrioBand173_4
import TrioBand173_5
import TrioBand173_6
import TrioBand173_7
import TrioBand173_8
import TrioBand173_9
import TrioBand173_10
import TrioBand173_11
import TrioCertified173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 43 → Certified choose → ∀ k, 20+k ≤ s → Row s k := by
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 20) (u := 43) support20 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 21) (u := 43) support21 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 22) (u := 43) support22 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 23) (u := 43) support23 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 24) (u := 43) support24 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 25) (u := 43) support25 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 26) (u := 43) support26 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 27) (u := 43) support27 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 28) (u := 43) support28 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 29) (u := 43) support29 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 30) (u := 43) support30 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 31) (u := 43) support31 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 32) (u := 43) support32 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 33) (u := 43) support33 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 34) (u := 43) support34 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 35) (u := 43) support35 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 36) (u := 43) support36 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 37) (u := 43) support37 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 38) (u := 43) support38 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 39) (u := 43) support39 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 40) (u := 43) support40 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 41) (u := 43) support41 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 42) (u := 43) support42 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 43) (u := 43) support43 ?_
  intro s lo hi
  omega

theorem covered173 : Covered := by
  intro s k hk hs
  exact allRowsValid s (by omega) hs certified k hk
#print axioms covered173

end Erdos151.Cap21.Nested.Trio
