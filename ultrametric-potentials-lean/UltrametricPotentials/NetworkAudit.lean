import SectionSeven

/-! Statements, model definitions and transitive axiom dependencies for Section 7. -/

open UltrametricPotentials UltrametricPotentials.Network

#check UltrametricPotentials.theorem11

#print UltrametricPotentials.Network.Group
#print UltrametricPotentials.Network.grid
#print UltrametricPotentials.Network.prev
#print UltrametricPotentials.Network.width
#print UltrametricPotentials.Network.areaSum
#print UltrametricPotentials.Network.classes
#print UltrametricPotentials.Network.heightSum
#print UltrametricPotentials.Network.Tree
#print UltrametricPotentials.Network.mst
#print UltrametricPotentials.Network.Spans
#print UltrametricPotentials.Network.length
#print UltrametricPotentials.Network.steiner
#print UltrametricPotentials.Network.linked
#print UltrametricPotentials.Network.M
#print UltrametricPotentials.Network.S
#print UltrametricPotentials.Network.siteDist
#print UltrametricPotentials.Network.bar
#print UltrametricPotentials.Network.wire
#print UltrametricPotentials.Network.wireLength
#print UltrametricPotentials.Network.tau
#print UltrametricPotentials.Network.price
#print UltrametricPotentials.Network.charge
#print UltrametricPotentials.Network.Law
#print UltrametricPotentials.Network.mix
#print UltrametricPotentials.Network.K
#print UltrametricPotentials.Network.delta
#print UltrametricPotentials.Network.gamma
#print UltrametricPotentials.Network.ForkData
#print UltrametricPotentials.Network.correction
#print UltrametricPotentials.Network.Bottleneck

#check UltrametricPotentials.Network.partition_time
#check UltrametricPotentials.Network.layer
#check UltrametricPotentials.Network.mst_threshold
#check UltrametricPotentials.Network.ultra_mst
#check UltrametricPotentials.Network.plane_mst
#check UltrametricPotentials.Network.signed_sum
#check UltrametricPotentials.Network.offset
#check UltrametricPotentials.Network.charge_branch
#check UltrametricPotentials.Network.norm_law
#check UltrametricPotentials.Network.Law.absolute
#check UltrametricPotentials.Network.Law.branch
#check UltrametricPotentials.Network.placed
#check UltrametricPotentials.Network.planar_law
#check UltrametricPotentials.Network.contact
#check UltrametricPotentials.Network.wire_contact
#check UltrametricPotentials.Network.planar_contact
#check UltrametricPotentials.Network.telescope
#check UltrametricPotentials.Network.network_with_slack
#check UltrametricPotentials.Network.junction
#check UltrametricPotentials.Network.junction_flat
#check UltrametricPotentials.Network.trivalent
#check UltrametricPotentials.Network.marked_edge
#check UltrametricPotentials.Network.representatives
#check UltrametricPotentials.Network.marked_charges
#check UltrametricPotentials.Network.marked_metric
#check UltrametricPotentials.Network.disk_marks
#check UltrametricPotentials.Network.network_bound
#check UltrametricPotentials.Network.paths_iff
#check UltrametricPotentials.Network.steiner_trees
#check UltrametricPotentials.Network.spanning_minimum
#check UltrametricPotentials.Network.geometric_eq
#check UltrametricPotentials.Network.gilbert_pollak
#check UltrametricPotentials.Network.geometric_gp
#check UltrametricPotentials.Network.sharp
#check UltrametricPotentials.Network.sharp_gilbert_pollak
#check UltrametricPotentials.Network.section7
#check UltrametricPotentials.Network.marked_segment
#check UltrametricPotentials.Network.correction_flat
#check UltrametricPotentials.Network.mst_positive
#check UltrametricPotentials.Network.steiner_ratio
#check UltrametricPotentials.Network.explicit_bound

#print axioms UltrametricPotentials.Network.Group
#print axioms UltrametricPotentials.Network.grid
#print axioms UltrametricPotentials.Network.grid_pos
#print axioms UltrametricPotentials.Network.on_grid
#print axioms UltrametricPotentials.Network.prev
#print axioms UltrametricPotentials.Network.width
#print axioms UltrametricPotentials.Network.prev_mem
#print axioms UltrametricPotentials.Network.prev_ge
#print axioms UltrametricPotentials.Network.prev_lt
#print axioms UltrametricPotentials.Network.width_pos
#print axioms UltrametricPotentials.Network.areaSum
#print axioms UltrametricPotentials.Network.prefix_sum
#print axioms UltrametricPotentials.Network.layer
#print axioms UltrametricPotentials.Network.ball
#print axioms UltrametricPotentials.Network.classes
#print axioms UltrametricPotentials.Network.in_ball
#print axioms UltrametricPotentials.Network.own
#print axioms UltrametricPotentials.Network.same_ball
#print axioms UltrametricPotentials.Network.own_iff
#print axioms UltrametricPotentials.Network.cell_interval
#print axioms UltrametricPotentials.Network.heightSum
#print axioms UltrametricPotentials.Network.Tree
#print axioms UltrametricPotentials.Network.Tree.some
#print axioms UltrametricPotentials.Network.mst
#print axioms UltrametricPotentials.Network.length
#print axioms UltrametricPotentials.Network.Spans
#print axioms UltrametricPotentials.Network.steiner
#print axioms UltrametricPotentials.Network.Spans.mono
#print axioms UltrametricPotentials.Network.steiner_lower
#print axioms UltrametricPotentials.Network.sweep
#print axioms UltrametricPotentials.Network.Spans.prune
#print axioms UltrametricPotentials.Network.height_one
#print axioms UltrametricPotentials.Network.height_insert
#print axioms UltrametricPotentials.Network.tree_lower
#print axioms UltrametricPotentials.Network.Greedy
#print axioms UltrametricPotentials.Network.prim
#print axioms UltrametricPotentials.Network.mst_eq
#print axioms UltrametricPotentials.Network.ultra_mst
#print axioms UltrametricPotentials.Network.siteDist
#print axioms UltrametricPotentials.Network.direct_le
#print axioms UltrametricPotentials.Network.plane_greedy
#print axioms UltrametricPotentials.Network.plane_mst
#print axioms UltrametricPotentials.Network.Record
#print axioms UltrametricPotentials.Network.records
#print axioms UltrametricPotentials.Network.closedCell
#print axioms UltrametricPotentials.Network.closed_same
#print axioms UltrametricPotentials.Network.record_threshold
#print axioms UltrametricPotentials.Network.mst_threshold
#print axioms UltrametricPotentials.Network.tau
#print axioms UltrametricPotentials.Network.tau_miss
#print axioms UltrametricPotentials.Network.tau_full
#print axioms UltrametricPotentials.Network.tau_unused
#print axioms UltrametricPotentials.Network.tau_branch
#print axioms UltrametricPotentials.Network.price
#print axioms UltrametricPotentials.Network.rate
#print axioms UltrametricPotentials.Network.charge
#print axioms UltrametricPotentials.Network.rate_eq
#print axioms UltrametricPotentials.Network.charge_empty
#print axioms UltrametricPotentials.Network.zero_inside
#print axioms UltrametricPotentials.Network.charge_all
#print axioms UltrametricPotentials.Network.charge_branch
#print axioms UltrametricPotentials.Network.first_mix
#print axioms UltrametricPotentials.Network.signed_sum
#print axioms UltrametricPotentials.Network.offset
#print axioms UltrametricPotentials.Network.K
#print axioms UltrametricPotentials.Network.Kpos
#print axioms UltrametricPotentials.Network.normalize
#print axioms UltrametricPotentials.Network.Law
#print axioms UltrametricPotentials.Network.mix
#print axioms UltrametricPotentials.Network.mix_vertex
#print axioms UltrametricPotentials.Network.mix_trace
#print axioms UltrametricPotentials.Network.mix_law
#print axioms UltrametricPotentials.Network.norm_law
#print axioms UltrametricPotentials.Network.Law.branch
#print axioms UltrametricPotentials.Network.kids
#print axioms UltrametricPotentials.Network.cost
#print axioms UltrametricPotentials.Network.balance
#print axioms UltrametricPotentials.Network.telescope
#print axioms UltrametricPotentials.Network.network_with_slack
#print axioms UltrametricPotentials.Network.triple
#print axioms UltrametricPotentials.Network.tau_defect
#print axioms UltrametricPotentials.Network.charge_defect
#print axioms UltrametricPotentials.Network.gamma
#print axioms UltrametricPotentials.Network.junction
#print axioms UltrametricPotentials.Network.junction_flat
#print axioms UltrametricPotentials.Network.tree_contact
#print axioms UltrametricPotentials.Network.contact
#print axioms UltrametricPotentials.Network.e_nonneg
#print axioms UltrametricPotentials.Network.e_symm
#print axioms UltrametricPotentials.Network.restriction
#print axioms UltrametricPotentials.Network.restricted_law
#print axioms UltrametricPotentials.Network.one_placed
#print axioms UltrametricPotentials.Network.planar_law
#print axioms UltrametricPotentials.Network.planar_contact
#print axioms UltrametricPotentials.Network.M
#print axioms UltrametricPotentials.Network.S
#print axioms UltrametricPotentials.Network.singleton_cover
#print axioms UltrametricPotentials.Network.network_bound
#print axioms UltrametricPotentials.Network.gilbert_pollak
#print axioms UltrametricPotentials.Network.linked
#print axioms UltrametricPotentials.Network.paths_iff
#print axioms UltrametricPotentials.Network.realize_tree
#print axioms UltrametricPotentials.Network.steiner_trees
#print axioms UltrametricPotentials.Network.spanning_minimum
#print axioms UltrametricPotentials.Network.others
#print axioms UltrametricPotentials.Network.delta
#print axioms UltrametricPotentials.Network.closest
#print axioms UltrametricPotentials.Network.single_charge
#print axioms UltrametricPotentials.Network.marked
#print axioms UltrametricPotentials.Network.move_one
#print axioms UltrametricPotentials.Network.fraction
#print axioms UltrametricPotentials.Network.marked_edge
#print axioms UltrametricPotentials.Network.triangle
#print axioms UltrametricPotentials.Network.center
#print axioms UltrametricPotentials.Network.side_one
#print axioms UltrametricPotentials.Network.triangle_inj
#print axioms UltrametricPotentials.Network.spokes
#print axioms UltrametricPotentials.Network.mst_two
#print axioms UltrametricPotentials.Network.star
#print axioms UltrametricPotentials.Network.steiner_le
#print axioms UltrametricPotentials.Network.sharp
#print axioms UltrametricPotentials.Network.fiber
#print axioms UltrametricPotentials.Network.representatives
#print axioms UltrametricPotentials.Network.price_count
#print axioms UltrametricPotentials.Network.marked_charges
#print axioms UltrametricPotentials.Network.marked_metric
#print axioms UltrametricPotentials.Network.chain
#print axioms UltrametricPotentials.Network.Bottleneck
#print axioms UltrametricPotentials.Network.intrinsic_table
#print axioms UltrametricPotentials.Network.point
#print axioms UltrametricPotentials.Network.intrinsic
#print axioms UltrametricPotentials.Network.disk_marks
#print axioms UltrametricPotentials.Network.complementary
#print axioms UltrametricPotentials.Network.ForkData
#print axioms UltrametricPotentials.Network.correction
#print axioms UltrametricPotentials.Network.trivalent
#print axioms UltrametricPotentials.Network.Edges
#print axioms UltrametricPotentials.Network.follows
#print axioms UltrametricPotentials.Network.backwards
#print axioms UltrametricPotentials.Network.union_cost
#print axioms UltrametricPotentials.Network.split_line
#print axioms UltrametricPotentials.Network.bar
#print axioms UltrametricPotentials.Network.wire
#print axioms UltrametricPotentials.Network.split_all
#print axioms UltrametricPotentials.Network.distribute
#print axioms UltrametricPotentials.Network.segments_bound
#print axioms UltrametricPotentials.Network.wireLength
#print axioms UltrametricPotentials.Network.geometric_tree
#print axioms UltrametricPotentials.Network.geometric_eq
#print axioms UltrametricPotentials.Network.geometric_gp
#print axioms UltrametricPotentials.Network.partition_time
#print axioms UltrametricPotentials.Network.Law.absolute
#print axioms UltrametricPotentials.Network.placed
#print axioms UltrametricPotentials.Network.wire_contact
#print axioms UltrametricPotentials.Network.sharp_gilbert_pollak
#print axioms UltrametricPotentials.Network.section7
#print axioms UltrametricPotentials.Network.marked_segment
#print axioms UltrametricPotentials.Network.correction_flat
#print axioms UltrametricPotentials.Network.mst_positive
#print axioms UltrametricPotentials.Network.steiner_ratio
#print axioms UltrametricPotentials.Network.explicit_bound
