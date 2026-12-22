# Order 67 · Hall exchanges and the round three baseline

At 35a58112dc83945441280707cd9e1dd2ca34ee56 the induced excess caps leave **6,551 states, 390 groups and 39,502 records** in the reduced noncolourable branch. H runs from 34 to 42. Original 33 remains possible. These are necessary conditions under the historical inputs. No graph existence, endpoint exclusion or complete Lean proof is claimed.

Run from this directory with Python 3.10+ and assertions enabled.

    python Order67Residual31.py
    python Order67OverlapHall.py
    python Order67HallStreams.py ..
    python ReplayFrontier.py

The first two notes and scripts develop the tests on partial models. Order67HallStreams.md proves the pricing bounds conditional on the imported private-group checks. The third command regenerates both historical CSVs from families.csv and profiles.csv. Their counts belong to separate projections. ReplayFrontier.py applies the e caps to Latest.csv.gz, eliminating 65 states in nine groups and 1,344 records. Never filter an entire record using only its displayed aa or u. They describe one minimizing assignment. Re-enumerate all assignments to exploit those coefficients.

The replay also joins Original5.csv to Transport.csv.gz by origin ID. It finds 119 origins, 187 minimum-positive successor states and 135,929 paired rows. Both stored floors satisfy equality in 86 rows. These are lower bounds on two separate assignments. The remaining rows with surplus still need exclusion. See ../integration/TwoEnds.md and ../simultaneous_selection/transition/RoundTwo.md.

The round three assignments are Agent1.md through Agent6.md. Agent 6 owns integration. Keep specialist work in separate directories.
