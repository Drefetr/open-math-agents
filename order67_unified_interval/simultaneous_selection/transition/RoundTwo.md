# Round two · Simultaneous selection at order 67

**The reduced noncolourable interval is now 34–42** using [Omit](Omit.md)
and the [order-25 theorem](../../critical_transfer/RoundTwo.md). The
original 33-high endpoint remains open. Every such original must have
26≤a≤32, 16≤E≤e₀≤22 and X₀≥41. Every critical witness spans A and
every active deletion permits a good colouring. The colourable case
already supplies a comparison for the Erdős question. Its separate
safe-set endpoint remains open.

| Original induced excess | 16 | 18 | 20 | 22 | Total |
|---|---:|---:|---:|---:|---:|
| Triples after Normal | 58 | 44 | 26 | 13 | 141 |
| Triples after Two | 58 | 44 | 18 | 5 | 125 |
| Triples after Pages | 58 | 38 | 18 | 5 | 119 |

The minimum-positive choice has a completed successor among 187 states
and 540 records, with X≥79. One to eight promotions are required.
These counts use Bridge's projection. The independent [integration
transport](../../integration/Transport.md) additionally couples the
marked exterior support on the two sides and may reduce the detailed
records further. For the latest results here see [Pages](Pages.md)
and the linked tables. At a=32 we require E=e₀=18, 22≤D₀≤23 and at
least four original marked crossings. At e₀=22 only a=31 and
22≤D₀≤26 survive.

The original README and ReplayAll.sh inside this directory are the
**intermediate** versions pinned by integration's TerminalInputs.sha256.
The complete local sequence from the simultaneous_selection directory is

```sh
sh replay.sh
sh transition/ReplayAll.sh
python3 -B transition/Omit.py
python3 -B transition/Normal.py
python3 -B transition/Two.py
python3 -B transition/Pages.py
```

See [Bridge](Bridge.md) for the pinned joint inputs and reproduction
of the baseline 3,978-state table. These are integer certificates with
the project graph and catalogue inputs. The new graph arguments are
outside Lean.
