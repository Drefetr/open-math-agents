import order67_lean.master.Master

/-! Check the order-67 statement independently of the proof body. -/
open Erdos151.Order67
open SimpleGraph

example : Erdos151.H 67 ≤ 14 := Master.upper67

-- An adjacent pair is covered by one slot. With no forbidden differences
-- the same two vertices require two slots, even at positive search depth.
example : Master.maskSearch 2 0 1 3 = true := by decide +kernel
example : Master.maskSearch 0 2 1 3 = false := by decide +kernel
example : Master.maskSearch Master.differences 0 13 Master.candidates = false := by decide +kernel

example (catalogues : Master.Local) (original : Master.Lower 0) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67 catalogues original local28 h33 h34 h35to39

example (endpoint : Master.ReducedEndpoint)
    (catalogues : Master.Local) (original : Master.Lower 26) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67_of_reduced endpoint catalogues original local28 h33 h34 h35to39

example (endpoint : Endpoint25.Safe25)
    (catalogues : Master.Local) (original : Master.Lower 26) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67_of_safe25 endpoint catalogues original local28 h33 h34 h35to39

#print axioms Erdos151.Order67.Master.five_checked
#print axioms Erdos151.Order67.Master.five_chart
#print axioms Erdos151.Order67.Master.five_conflict
#print axioms Erdos151.Order67.Master.five_heavy
#print axioms Erdos151.Order67.Master.five_cost_le
#print axioms Erdos151.Order67.Master.five_marked
#print axioms Erdos151.Order67.Master.five_supply
#print axioms Erdos151.Order67.Master.active_five
#print axioms Erdos151.Order67.Master.allowance_mono
#print axioms Erdos151.Order67.Master.allowance_step
#print axioms Erdos151.Order67.Master.allowance_bound
#print axioms Erdos151.Order67.Master.paid_suffix
#print axioms Erdos151.Order67.Master.paid_walk
#print axioms Erdos151.Order67.Master.ceilingPriv
#print axioms Erdos151.Order67.Master.ceilingUpper31
#print axioms Erdos151.Order67.Master.ceilingUpper30
#print axioms Erdos151.Order67.Master.ceilingTest0
#print axioms Erdos151.Order67.Master.ceilingTest2
#print axioms Erdos151.Order67.Master.ceilingTest4
#print axioms Erdos151.Order67.Master.ceilingTest6
#print axioms Erdos151.Order67.Master.ceilingTest8
#print axioms Erdos151.Order67.Master.ceilingTest10
#print axioms Erdos151.Order67.Master.ceilingTest12
#print axioms Erdos151.Order67.Master.ceilingTest14
#print axioms Erdos151.Order67.Master.ceilingTest16
#print axioms Erdos151.Order67.Master.ceilingTest18
#print axioms Erdos151.Order67.Master.ceilingTest20
#print axioms Erdos151.Order67.Master.ceilingTest22
#print axioms Erdos151.Order67.Master.ceilingTest24
#print axioms Erdos151.Order67.Master.ceilingTest26
#print axioms Erdos151.Order67.Master.ceilingTest28
#print axioms Erdos151.Order67.Master.ceilingTest30
#print axioms Erdos151.Order67.Master.ceilingTest32
#print axioms Erdos151.Order67.Master.ceilingTest34
#print axioms Erdos151.Order67.Master.ceilingTest36
#print axioms Erdos151.Order67.Master.ceilingTest38
#print axioms Erdos151.Order67.Master.ceilingTest40
#print axioms Erdos151.Order67.Master.ceilingTest42
#print axioms Erdos151.Order67.Master.ceilingTest44
#print axioms Erdos151.Order67.Master.ceilingTest46
#print axioms Erdos151.Order67.Master.ceilingTest48
#print axioms Erdos151.Order67.Master.ceilingTest50
#print axioms Erdos151.Order67.Master.ceilingTest52
#print axioms Erdos151.Order67.Master.ceilingTest54
#print axioms Erdos151.Order67.Master.ceilingTest56
#print axioms Erdos151.Order67.Master.ceilingTest58
#print axioms Erdos151.Order67.Master.ceilingTest60
#print axioms Erdos151.Order67.Master.ceilingTest62
#print axioms Erdos151.Order67.Master.ceilingTest64
#print axioms Erdos151.Order67.Master.ceilingTest66
#print axioms Erdos151.Order67.Master.ceilingTest68
#print axioms Erdos151.Order67.Master.ceilingTest70
#print axioms Erdos151.Order67.Master.ceilingTest72
#print axioms Erdos151.Order67.Master.ceilingTest74
#print axioms Erdos151.Order67.Master.ceilingTest76
#print axioms Erdos151.Order67.Master.ceilingTest78
#print axioms Erdos151.Order67.Master.ceilingTest80
#print axioms Erdos151.Order67.Master.ceilingTest82
#print axioms Erdos151.Order67.Master.ceilingTest84
#print axioms Erdos151.Order67.Master.ceilingTest86
#print axioms Erdos151.Order67.Master.ceilingTest88
#print axioms Erdos151.Order67.Master.ceilingTest90
#print axioms Erdos151.Order67.Master.ceilingTest92
#print axioms Erdos151.Order67.Master.ceilingTest94
#print axioms Erdos151.Order67.Master.ceilingTest96
#print axioms Erdos151.Order67.Master.ceilingTest98
#print axioms Erdos151.Order67.Master.ceilingTest100
#print axioms Erdos151.Order67.Master.ceilingTest102
#print axioms Erdos151.Order67.Master.ceilingTest104
#print axioms Erdos151.Order67.Master.ceilingTest106
#print axioms Erdos151.Order67.Master.ceilingTest108
#print axioms Erdos151.Order67.Master.ceilingTest110
#print axioms Erdos151.Order67.Master.ceilingTest112
#print axioms Erdos151.Order67.Master.ceilingTest114
#print axioms Erdos151.Order67.Master.ceilingTest116
#print axioms Erdos151.Order67.Master.ceilingTest118
#print axioms Erdos151.Order67.Master.ceilingTest120
#print axioms Erdos151.Order67.Master.ceilingTest122
#print axioms Erdos151.Order67.Master.ceilingTest124
#print axioms Erdos151.Order67.Master.ceilingTest126
#print axioms Erdos151.Order67.Master.ceilingTest128
#print axioms Erdos151.Order67.Master.ceilingTest130
#print axioms Erdos151.Order67.Master.ceilingTest132
#print axioms Erdos151.Order67.Master.ceilingTest134
#print axioms Erdos151.Order67.Master.ceilingTest136
#print axioms Erdos151.Order67.Master.ceilingTest138
#print axioms Erdos151.Order67.Master.ceilingTest140
#print axioms Erdos151.Order67.Master.ceilingTest142
#print axioms Erdos151.Order67.Master.ceilingTest144
#print axioms Erdos151.Order67.Master.ceilingTest146
#print axioms Erdos151.Order67.Master.ceilingTest148
#print axioms Erdos151.Order67.Master.ceilingTest150
#print axioms Erdos151.Order67.Master.ceilingTest152
#print axioms Erdos151.Order67.Master.ceilingTest154
#print axioms Erdos151.Order67.Master.ceilingTest156
#print axioms Erdos151.Order67.Master.ceilingTest158
#print axioms Erdos151.Order67.Master.ceilingTest160
#print axioms Erdos151.Order67.Master.ceilingChecked31
#print axioms Erdos151.Order67.Master.ceilingChecked30
#print axioms Erdos151.Order67.Master.full3031
#print axioms Erdos151.Order67.Master.slack_bounds
#print axioms Erdos151.Order67.Master.choose_live
#print axioms Erdos151.Order67.Master.difference_list
#print axioms Erdos151.Order67.Master.no_sum
#print axioms Erdos151.Order67.Master.increasing_edge
#print axioms Erdos151.Order67.Master.no_chain
#print axioms Erdos151.Order67.Master.circulant_free
#print axioms Erdos151.Order67.Master.search67
#print axioms Erdos151.Order67.Master.anchored
#print axioms Erdos151.Order67.Master.circulant_bound
#print axioms Erdos151.Order67.Master.upper67
#print axioms Erdos151.Order67.Master.basic13
#print axioms Erdos151.Order67.Master.basic_of_middle
#print axioms Erdos151.Order67.Master.dispatch
#print axioms Erdos151.Order67.Master.coreReduced
#print axioms Erdos151.Order67.Master.noObstruction
#print axioms Erdos151.Order67.Master.debt_root
#print axioms Erdos151.Order67.Master.debt_step
#print axioms Erdos151.Order67.Master.live_weight
#print axioms Erdos151.Order67.Master.energy_live
#print axioms Erdos151.Order67.Master.energy_pay
#print axioms Erdos151.Order67.Master.large_walk
#print axioms Erdos151.Order67.Master.endpoint_walk
#print axioms Erdos151.Order67.Master.endpoint
#print axioms Erdos151.Order67.Master.population_le
#print axioms Erdos151.Order67.Master.endpoint_bound
#print axioms Erdos151.Order67.Master.endpoint_strict
#print axioms Erdos151.Order67.Master.endpoint_price
#print axioms Erdos151.Order67.Master.endpoint_exclude
#print axioms Erdos151.Order67.Master.endpoint_table
#print axioms Erdos151.Order67.Master.endpoint_small
#print axioms Erdos151.Order67.Master.endpoint_full
#print axioms Erdos151.Order67.Master.heavy_pure
#print axioms Erdos151.Order67.Master.support_union
#print axioms Erdos151.Order67.Master.union_all
#print axioms Erdos151.Order67.Master.eight
#print axioms Erdos151.Order67.Master.gain
#print axioms Erdos151.Order67.Master.greedy
#print axioms Erdos151.Order67.Master.history
#print axioms Erdos151.Order67.Master.run
#print axioms Erdos151.Order67.Master.largePriv
#print axioms Erdos151.Order67.Master.largeTest0
#print axioms Erdos151.Order67.Master.largeTest2
#print axioms Erdos151.Order67.Master.largeTest4
#print axioms Erdos151.Order67.Master.largeTest6
#print axioms Erdos151.Order67.Master.largeTest8
#print axioms Erdos151.Order67.Master.largeTest10
#print axioms Erdos151.Order67.Master.largeTest12
#print axioms Erdos151.Order67.Master.largeTest14
#print axioms Erdos151.Order67.Master.largeTest16
#print axioms Erdos151.Order67.Master.largeTest18
#print axioms Erdos151.Order67.Master.largeTest20
#print axioms Erdos151.Order67.Master.largeTest22
#print axioms Erdos151.Order67.Master.largeTest24
#print axioms Erdos151.Order67.Master.largeTest26
#print axioms Erdos151.Order67.Master.largeTest28
#print axioms Erdos151.Order67.Master.largeTest30
#print axioms Erdos151.Order67.Master.largeTest32
#print axioms Erdos151.Order67.Master.largeTest34
#print axioms Erdos151.Order67.Master.largeTest36
#print axioms Erdos151.Order67.Master.largeTest38
#print axioms Erdos151.Order67.Master.largeTest40
#print axioms Erdos151.Order67.Master.largeTest42
#print axioms Erdos151.Order67.Master.largeTest44
#print axioms Erdos151.Order67.Master.largeTest46
#print axioms Erdos151.Order67.Master.largeTest48
#print axioms Erdos151.Order67.Master.largeTest50
#print axioms Erdos151.Order67.Master.largeTest52
#print axioms Erdos151.Order67.Master.largeTest54
#print axioms Erdos151.Order67.Master.largeTest56
#print axioms Erdos151.Order67.Master.largeTest58
#print axioms Erdos151.Order67.Master.largeTest60
#print axioms Erdos151.Order67.Master.largeTest62
#print axioms Erdos151.Order67.Master.largeTest64
#print axioms Erdos151.Order67.Master.largeTest66
#print axioms Erdos151.Order67.Master.largeTest68
#print axioms Erdos151.Order67.Master.largeTest70
#print axioms Erdos151.Order67.Master.largeTest72
#print axioms Erdos151.Order67.Master.largeTest74
#print axioms Erdos151.Order67.Master.largeTest76
#print axioms Erdos151.Order67.Master.largeTest78
#print axioms Erdos151.Order67.Master.largeTest80
#print axioms Erdos151.Order67.Master.largeTest82
#print axioms Erdos151.Order67.Master.largeTest84
#print axioms Erdos151.Order67.Master.largeTest86
#print axioms Erdos151.Order67.Master.largeTest88
#print axioms Erdos151.Order67.Master.largeTest90
#print axioms Erdos151.Order67.Master.largeTest92
#print axioms Erdos151.Order67.Master.largeTest94
#print axioms Erdos151.Order67.Master.largeTest96
#print axioms Erdos151.Order67.Master.largeTest98
#print axioms Erdos151.Order67.Master.largeTest100
#print axioms Erdos151.Order67.Master.largeTest102
#print axioms Erdos151.Order67.Master.largeTest104
#print axioms Erdos151.Order67.Master.largeTest106
#print axioms Erdos151.Order67.Master.largeTest108
#print axioms Erdos151.Order67.Master.largeTest110
#print axioms Erdos151.Order67.Master.largeTest112
#print axioms Erdos151.Order67.Master.largeTest114
#print axioms Erdos151.Order67.Master.largeTest116
#print axioms Erdos151.Order67.Master.largeTest118
#print axioms Erdos151.Order67.Master.largeTest120
#print axioms Erdos151.Order67.Master.largeTest122
#print axioms Erdos151.Order67.Master.largeTest124
#print axioms Erdos151.Order67.Master.largeTest126
#print axioms Erdos151.Order67.Master.largeTest128
#print axioms Erdos151.Order67.Master.largeTest130
#print axioms Erdos151.Order67.Master.largeTest132
#print axioms Erdos151.Order67.Master.largeTest134
#print axioms Erdos151.Order67.Master.largeTest136
#print axioms Erdos151.Order67.Master.largeTest138
#print axioms Erdos151.Order67.Master.largeTest140
#print axioms Erdos151.Order67.Master.largeTest142
#print axioms Erdos151.Order67.Master.largeTest144
#print axioms Erdos151.Order67.Master.largeTest146
#print axioms Erdos151.Order67.Master.largeTest148
#print axioms Erdos151.Order67.Master.largeTest150
#print axioms Erdos151.Order67.Master.largeTest152
#print axioms Erdos151.Order67.Master.largeTest154
#print axioms Erdos151.Order67.Master.largeTest156
#print axioms Erdos151.Order67.Master.largeTest158
#print axioms Erdos151.Order67.Master.largeTest160
#print axioms Erdos151.Order67.Master.largeChecked
#print axioms Erdos151.Order67.Master.large_price
#print axioms Erdos151.Order67.Master.witness_eight
#print axioms Erdos151.Order67.Master.lost_subgraph
#print axioms Erdos151.Order67.Master.energy_contains
#print axioms Erdos151.Order67.Master.energy_min
#print axioms Erdos151.Order67.Master.energy_erase
#print axioms Erdos151.Order67.Master.proper_gain
#print axioms Erdos151.Order67.Master.facts
#print axioms Erdos151.Order67.Master.contact_inputs
#print axioms Erdos151.Order67.Master.trimming
#print axioms Erdos151.Order67.Master.terminal_floor
#print axioms Erdos151.Order67.Master.unweighted
#print axioms Erdos151.Order67.Master.price26
#print axioms Erdos151.Order67.Master.live26
#print axioms Erdos151.Order67.Master.fixed
#print axioms Erdos151.Order67.Master.lower33
#print axioms Erdos151.Order67.Master.of_upper
#print axioms Erdos151.Order67.Master.master67_of_reduced
#print axioms Erdos151.Order67.Master.master67
#print axioms Erdos151.Order67.Master.master67_of_safe25
#print axioms Erdos151.Order67.Master.bound53
#print axioms Erdos151.Order67.Master.noPure
#print axioms Erdos151.Order67.Master.mass_univ
#print axioms Erdos151.Order67.Master.pay_step
#print axioms Erdos151.Order67.Master.accounting
#print axioms Erdos151.Order67.Master.energy_nonneg
#print axioms Erdos151.Order67.Master.stop_exists
#print axioms Erdos151.Order67.Master.payment_floor
#print axioms Erdos151.Order67.Master.pure_three
#print axioms Erdos151.Order67.Master.heavy_residuals
#print axioms Erdos151.Order67.Master.pure_lifts
#print axioms Erdos151.Order67.Master.exhaust
#print axioms Erdos151.Order67.Master.exclude34
#print axioms Erdos151.Order67.Master.realize
#print axioms Erdos151.Order67.Master.verified
#print axioms Erdos151.Order67.Master.excludeLater
#print axioms Erdos151.Order67.Master.exchange
#print axioms Erdos151.Order67.Master.outside_load
#print axioms Erdos151.Order67.Master.lightest_free
#print axioms Erdos151.Order67.Master.small_exterior
#print axioms Erdos151.Order67.Master.room26
#print axioms Erdos151.Order67.Master.spare
#print axioms Erdos151.Order67.Master.exchange_limit
#print axioms Erdos151.Order67.Master.least_exterior
#print axioms Erdos151.Order67.Master.order27_of_support
#print axioms Erdos151.Order67.Master.low_spec
#print axioms Erdos151.Order67.Master.low_power
#print axioms Erdos151.Order67.Master.low_eq
#print axioms Erdos151.Order67.Master.drop_safe
#print axioms Erdos151.Order67.Master.empty_mask
#print axioms Erdos151.Order67.Master.pair_sound
#print axioms Erdos151.Order67.Master.search_sound
#print axioms Erdos151.Order67.Master.rows
#print axioms Erdos151.Order67.Master.fee_eq
#print axioms Erdos151.Order67.Master.saved_eq
#print axioms Erdos151.Order67.Master.savings
#print axioms Erdos151.Order67.Master.recovery_eq
#print axioms Erdos151.Order67.Master.margin_eq
#print axioms Erdos151.Order67.Master.score
#print axioms Erdos151.Order67.Master.select
#print axioms Erdos151.Order67.Master.sign_link
#print axioms Erdos151.Order67.Master.no_star
#print axioms Erdos151.Order67.Master.no_leaf
#print axioms Erdos151.Order67.Master.saving_zero
