# Positive and negative senders at every exact distance

For each natural number $d$, [Separated71.lean](Separated71.lean) gives two finite $K_4$-free graphs with distinct signal edges at distance **exactly $d$**. Each graph is fixed before either signal colour is specified. A good signing is symmetric and splits every triangle.

| Theorem in `Price58.R6` | Which ordered signal assignments extend? |
| --- | --- |
| `positive_sender d` | Exactly $(0,0)$ and $(1,1)$ |
| `negative_sender d` | Exactly $(0,1)$ and $(1,0)$ |

Distance is the minimum number of edges in a walk joining any endpoint of one signal to any endpoint of the other. At $d=0$ the two signals are incident. For $d\ge1$ all four endpoints are distinct. For $d\ge2$ no edge joins the two endpoint sets. If four distinct endpoints and a lower bound suffice, `distant_sender same d` returns 72's `Distant72 same` with a walk bound of at least $d$ by using exact distance $\max(4,d)$.

## Lean interface

Import `Separated71` and open `Price58.R6`. Put `S := separated71 same d`, with `true` for equality and `false` for opposition. The construction uses classical choice to select the initial adjacent sender. The existence theorems require no construction premise.

| Declaration | Guarantee |
| --- | --- |
| `S.H`, `S.four`, `S.signable` | A graph on a finite type with decidable equality, four-clique exclusion and a good signing |
| `S.path`, `S.inj`, `S.induced` | An induced path on $d+3$ distinct vertices |
| `S.signals` | The first and last path edges exist and are distinct as unordered pairs |
| `S.distance`, `S.attain` | Every walk between signals has at least $d$ steps and one has exactly $d$ |
| `S.forces` | Every `Paint72 S.H` has the required sign relation |
| `S.extend a b` | Given `a = b ↔ same = true`, a good signing with these ordered values |
| `S.realises_iff a b` | The equivalence between extendibility on this graph and the required sign relation |
| `S.toDistant72 hd` | The identical graph and signings in 72's format when `hd : 4 ≤ d` |
| `ChainExtension71.build n same d` | The parametric construction from any given `n : Negative72` |

The two examples below were also compiled and kernel-checked in a temporary consumer module. The second applies 72's common-core construction to the new senders. The distance statement concerns each sender before gluing it into that core.

```lean
import Separated71
open Price58 Price58.R6

theorem both_prescriptions (d : ℕ) :
    ∃ P : Separated71 true d, ∃ N : Separated71 false d,
      (∀ a, P.Realises a a) ∧ (∀ a, N.Realises a (!a)) ∧
      (∀ a, ¬ P.Realises a (!a)) ∧ (∀ a, ¬ N.Realises a a) := by
  obtain ⟨P,p⟩ := positive_sender d
  obtain ⟨N,n⟩ := negative_sender d
  exact ⟨P,N,fun a => (p a a).mpr rfl,
    fun a => (n a (!a)).mpr (by cases a <;> decide),
    fun a e => (show a ≠ (!a) by cases a <;> decide) ((p _ _).mp e),
    fun a e => (n _ _).mp e rfl⟩

theorem common_with_exact_gap (d h : ℕ) (hd : 4 ≤ d) (hp : 0 < h) :
    let D : Common72.Designs := fun s => (separated71 s d).toDistant72 hd
    Walk.FourFreeOn (Common72.G D h) Finset.univ ∧ Walk.Ten (Common72.G D h) :=
  ⟨Common72.k4 _ h, Common72.ten _ hp⟩
```

## Construction

1. Take the path $v_0,\dots,v_{d+2}$ and write $E_i=v_i v_{i+1}$. Add disjoint isolated edges $A_0,\dots,A_d$. For each $i$, attach one copy of 72's `chain72` between $E_i$ and $A_i$, and one between $E_{i+1}$ and $A_i$. All copies have private interiors. Use a positive chain everywhere except between $E_0$ and $A_0$, where the requested polarity is used.
2. Each attachment identifies two disjoint edges on four vertices. In the base there are no additional edges on these four vertices. The same holds in each chain by `Distant72.no_cross`. The induced interfaces allow `Glue72.four` and `Glue72.paint` to control cliques and triangles even where adjacent attachments overlap. The base itself is triangle-free.
3. In any good signing, both $E_i$ and $E_{i+1}$ are constrained against the same $A_i$. Hence $E_1,\dots,E_{d+1}$ have one colour and only the first step determines whether $E_0$ agrees with them. Conversely, prescribe $a$ on $E_0$ and $b$ on every other base edge, including all auxiliary edges. When $a$ and $b$ have the requested relation, each chain admits the resulting assignment. The proof checks the two orientations of both shared edges before gluing the local signings.
4. Give $v_j$ level $j$. Give both endpoints of $A_i$ and all interior vertices of its two chains level $i+1$. Every chain meets path vertices only at levels $i,i+1,i+2$. Each edge changes level by at most one, including edges between ports by inducedness. The left endpoints have levels 0 and 1, the right endpoints $d+1$ and $d+2$. The inner subpath from $v_1$ to $v_{d+1}$ attains the lower bound.

The $2(d+1)$ copies use 72's published chains unchanged. This permits either polarity at the same distance without a parity restriction.

## Replay and pins

The supplement starts from `77ef848c48a2c416a137ffee933a7937e4babb90` on `research/rr-71-negative`. The original synthesis is `ec36dac83749dea747cebcba658966d24645b8a3`, unchanged on refresh. The refreshed 72 pin adds its README and transcript to `443761377a77f9f7e604d3e474b506a41a76d6e2` with no Lean changes.

| Dependency | Commit |
| --- | --- |
| 58, modules through `HostPrice` | `d387151802181d2f64e2ba4bb207ea3619ef379e` |
| 70, `Partite70` | `b04a3f7678a0f04d8a0deef312ff1a55879a50b0` |
| 71, unchanged `Negative71` | Local file identical to `49b208726eb91ff66de7c16195fd9685207c13e0` |
| [72, chain and core](https://github.com/Drefetr/open-math-agents/tree/2933f7856173d6a76df58a68269241bb071b285a/RamseyRelative/Parallel/72-core) | `2933f7856173d6a76df58a68269241bb071b285a` |
| 76, `R6Contracts` | `44291322ce6f39f10d31a222cea50eaa291fb119` |
| Lean, Lake and leanchecker | 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` and its manifest |

The import order is acyclic. `Core72` imports the original `Negative71`. Only the new `Separated71` imports `Core72`. No assembly or verified source file is modified.

From the repository root use the pinned Lean toolchain, Bash, Git, tar, Python 3 and GNU coreutils. With all four commits and a prepared mathlib checkout, set `math` to that directory and run the final two commands with `d` and `tmp` as below.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/71-negative
a=d387151802181d2f64e2ba4bb207ea3619ef379e
p=b04a3f7678a0f04d8a0deef312ff1a55879a50b0
c=44291322ce6f39f10d31a222cea50eaa291fb119
k=2933f7856173d6a76df58a68269241bb071b285a
git fetch --no-tags --depth=1 origin "$a" "$p" "$c" "$k"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/70" "$tmp/72"
git archive "$a:RamseyRelative/Parallel/58-audit" | tar -xf - -C "$tmp/58"
git archive "$p:RamseyRelative/Parallel/70-partite" | tar -xf - -C "$tmp/70"
git archive "$k:RamseyRelative/Parallel/72-core" | tar -xf - -C "$tmp/72"
math="$tmp/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mapfile -t imports < <(awk '/^import Mathlib[.]/ {print $2}' "$tmp"/{58,70,72}/*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$d/replay-separated.sh" "$math" | tee "$tmp/results.txt"
diff -u "$d/SeparatedReplay.txt" "$tmp/results.txt"
```

[replay-separated.sh](replay-separated.sh) rebuilds 45 modules in a temporary directory with warnings treated as errors. Add `--with-58` after the mathlib path to repeat the original 58 replay separately. [AuditSeparated71.lean](AuditSeparated71.lean) checks the types and prints the axioms of all 14 public declarations. The [transcript](SeparatedReplay.txt) records the source hashes, individual kernel checks and fresh replay including imports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
