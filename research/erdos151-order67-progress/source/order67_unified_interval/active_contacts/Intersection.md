# Intersection with the pure-family projection

Under the combined reduced-host hypotheses, **692 of 706 groups remain**. Each group fixes (H,a,E). The [contact results](README.md) remove nine groups at H=34 and four at H=35. The separate [conflict argument](../pure_neighbourhoods/Conflict.md) removes (34,33,52). These counts refer to the table at 3b657f1. All eleven high counts survive this comparison.

| H | Groups | X range | E max | Pure ≥10 min | Pure ≥11 min |
|---:|---:|---:|---:|---:|---:|
| 33 | 50 | 69–98 | 24 | 19 | 15 |
| 34 | 128 | 68–102 | 50 | 19 | 15 |
| 35 | 119 | 68–106 | 52 | 19 | 14 |
| 36 | 107 | 67–112 | 52 | 19 | 14 |
| 37 | 89 | 67–116 | 52 | 19 | 13 |
| 38 | 71 | 67–121 | 50 | 18 | 13 |
| 39 | 53 | 68–127 | 46 | 18 | 12 |
| 40 | 37 | 69–132 | 40 | 19 | 12 |
| 41 | 23 | 70–137 | 34 | 19 | 12 |
| 42 | 12 | 73–141 | 30 | 19 | 11 |
| 43 | 3 | 76–141 | 24 | 22 | 12 |

The lower endpoint 67 requires E=14, with a=25 or 26 at H=36,37 and a=25 at H=38. Every single active vertex then hits all critical witnesses by [the omission bound](Deletion.md). At H=43 the active order is 24, leaving only E=20,22,24. The columns give enclosing intervals and separate extrema. No graph realisation follows.

## Replay and inputs

Use [the family calculation](../integration/FamilyJoin.md) and [its table](../integration/families.csv). At each triple take the maximum of its X floor, the fixed-E contact floor and the (H,a) floor in [joint.csv](joint.csv). Compare with the family ceiling and check E against the (H,a) cap. All thirteen contact exclusions already violate that E cap. Apply the independent conflict exclusion last.

The earlier integration [contacts snapshot](../integration/contacts.csv) was frozen before the final active-contact replay. Its earlier file hashes and exact equality check are version specific. The new bounds imply every entry required by that snapshot, with 154 strict improvements. The optional comparison here verifies the implication without replacing those historical inputs. Run from this directory with Python 3.10 or later and assertions enabled.

```sh
bash replay.sh
python3 -B family_intersection.py
```

The second command prints the excluded triples and table. Its independent inputs are pinned at commits 3b657f1 and 6930276. The first command checks the contact certificates and the inactive projection intersection. The adjacent graph arguments and computer-assisted inputs remain separate dependencies.
