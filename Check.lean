import Unicyclic

/-! Human-readable signatures and individual axiom reports. The separate
Replay.lean audits all declarations, including auxiliary and private proofs. -/

#print LAT.IsUnicyclic
#print LAT.DiamLE
#print LAT.ThreeChromatic
#print LAT.copies
#print LAT.Legal
#print LAT.wt
#print LAT.Proper
#print LAT.colors
#print LAT.Exact
#print LAT.OrdinaryUnicyclic
#print LAT.UnboundedAt
#print LAT.Triangle.Certificate
#print LAT.Uniform
#print LAT.Balanced

-- Semantics
#check LAT.Legal.exhausts
#print axioms LAT.Legal.exhausts
#check LAT.Exact.attained
#print axioms LAT.Exact.attained
#check LAT.Exact.unique
#print axioms LAT.Exact.unique
#check LAT.wt_terms
#print axioms LAT.wt_terms
#check LAT.proper_iff_adjacent
#print axioms LAT.proper_iff_adjacent
#check LAT.weight_as_neighbor_sum
#print axioms LAT.weight_as_neighbor_sum
#check LAT.ordinary_unicyclic_iff
#print axioms LAT.ordinary_unicyclic_iff
#check LAT.ordinary_diam_iff
#print axioms LAT.ordinary_diam_iff
#check LAT.exact_orientation_iff
#print axioms LAT.exact_orientation_iff
#check LAT.single
#print axioms LAT.single

-- A-C
#check LAT.Triangle.T_structure
#print axioms LAT.Triangle.T_structure
#check LAT.Triangle.reindex_graph
#print axioms LAT.Triangle.reindex_graph
#check LAT.Triangle.classification
#print axioms LAT.Triangle.classification
#check LAT.Triangle.exact_T
#print axioms LAT.Triangle.exact_T
#check LAT.Triangle.example_12
#print axioms LAT.Triangle.example_12
#check LAT.Triangle.example_13
#print axioms LAT.Triangle.example_13
#check LAT.Triangle.leaf_sum_13
#print axioms LAT.Triangle.leaf_sum_13
#check LAT.Triangle.obstruction_13
#print axioms LAT.Triangle.obstruction_13
#check LAT.Triangle.conjecture_3_1_false
#print axioms LAT.Triangle.conjecture_3_1_false
#check LAT.Triangle.conjecture_unions_false
#print axioms LAT.Triangle.conjecture_unions_false
#check LAT.Triangle.first_two
#print axioms LAT.Triangle.first_two
#check LAT.Triangle.two_lower
#print axioms LAT.Triangle.two_lower
#check LAT.Triangle.at_least_four
#print axioms LAT.Triangle.at_least_four
#check LAT.Triangle.four_certificate
#print axioms LAT.Triangle.four_certificate
#check LAT.Triangle.small_10
#print axioms LAT.Triangle.small_10
#check LAT.Triangle.small_11
#print axioms LAT.Triangle.small_11
#check LAT.Triangle.small_20
#print axioms LAT.Triangle.small_20
#check LAT.Triangle.small_21
#print axioms LAT.Triangle.small_21

-- D
#check LAT.Triangle.copy_legal
#print axioms LAT.Triangle.copy_legal
#check LAT.Triangle.copy_weight
#print axioms LAT.Triangle.copy_weight
#check LAT.Triangle.exact_copies
#print axioms LAT.Triangle.exact_copies

-- E
#check LAT.Family.terms_product
#print axioms LAT.Family.terms_product
#check LAT.Family.geom
#print axioms LAT.Family.geom
#check LAT.Family.room
#print axioms LAT.Family.room
#check LAT.Family.tri_terms
#print axioms LAT.Family.tri_terms
#check LAT.Family.hub_terms
#print axioms LAT.Family.hub_terms
#check LAT.Family.size
#print axioms LAT.Family.size
#check LAT.Family.N_eq
#print axioms LAT.Family.N_eq
#check LAT.parent_triangle_cycle
#print axioms LAT.parent_triangle_cycle
#check LAT.parent_periodic_iff
#print axioms LAT.parent_periodic_iff
#check LAT.parent_three_chromatic
#print axioms LAT.parent_three_chromatic
#check LAT.parent_radius_two
#print axioms LAT.parent_radius_two

-- F
#check LAT.sum_lower
#print axioms LAT.sum_lower
#check LAT.average
#print axioms LAT.average
#check LAT.Family.sep
#print axioms LAT.Family.sep
#check LAT.Family.group_high
#print axioms LAT.Family.group_high
#check LAT.Family.core_high
#print axioms LAT.Family.core_high
#check LAT.Family.leaf_low
#print axioms LAT.Family.leaf_low
#check LAT.Family.representatives
#print axioms LAT.Family.representatives
#check LAT.Family.lower
#print axioms LAT.Family.lower

-- G
#check LAT.Interval.ordered_blocks
#print axioms LAT.Interval.ordered_blocks
#check LAT.Interval.blocks_total
#print axioms LAT.Interval.blocks_total
#check LAT.Interval.group_pair
#print axioms LAT.Interval.group_pair
#check LAT.Interval.group_covers
#print axioms LAT.Interval.group_covers
#check LAT.Interval.triangle_leaf
#print axioms LAT.Interval.triangle_leaf
#check LAT.Interval.hub_leaf
#print axioms LAT.Interval.hub_leaf
#check LAT.Interval.spoke_pair
#print axioms LAT.Interval.spoke_pair
#check LAT.Interval.triangle_range
#print axioms LAT.Interval.triangle_range
#check LAT.Interval.assignment_legal
#print axioms LAT.Interval.assignment_legal
#check LAT.Interval.assignment_uniform
#print axioms LAT.Interval.assignment_uniform
#check LAT.Upper.balanced
#print axioms LAT.Upper.balanced
#check LAT.interval_upper
#print axioms LAT.interval_upper
#check LAT.legal_expand
#print axioms LAT.legal_expand
#check LAT.wt_lift
#print axioms LAT.wt_lift
#check LAT.Family.realize
#print axioms LAT.Family.realize
#check LAT.Family.all_copies
#print axioms LAT.Family.all_copies

-- H
#check LAT.Family.exact
#print axioms LAT.Family.exact
#check LAT.Family.graph
#print axioms LAT.Family.graph
#check LAT.spectrum
#print axioms LAT.spectrum
#check LAT.refute_for_each_count
#print axioms LAT.refute_for_each_count
#check LAT.unbounded_diameter_four
#print axioms LAT.unbounded_diameter_four

-- I
#check LAT.Family.size_bounds
#print axioms LAT.Family.size_bounds
#check LAT.growth
#print axioms LAT.growth
#check LAT.Family.limits
#print axioms LAT.Family.limits
#check LAT.Family.attained_limits
#print axioms LAT.Family.attained_limits

-- J
#check LAT.parent_hub_leaves_distance
#print axioms LAT.parent_hub_leaves_distance
#check LAT.parent_not_diam_le_three
#print axioms LAT.parent_not_diam_le_three
#check LAT.cycle_length_le_seven
#print axioms LAT.cycle_length_le_seven
#check LAT.depth_one_of_long_cycle
#print axioms LAT.depth_one_of_long_cycle
#check LAT.depth_at_most_two
#print axioms LAT.depth_at_most_two
#check LAT.unique_offcycle_nonleaf
#print axioms LAT.unique_offcycle_nonleaf
#check LAT.ordinary_nonleaves_le_seven
#print axioms LAT.ordinary_nonleaves_le_seven
#check LAT.labeling_le_nonleaves_succ
#print axioms LAT.labeling_le_nonleaves_succ
#check LAT.ordinary_diameter_three_upper
#print axioms LAT.ordinary_diameter_three_upper
#check LAT.diameter_threshold
#print axioms LAT.diameter_threshold

-- The unrestricted disjoint-union quantifier and auxiliary counts
#print LAT.unionParent
#check LAT.general_union_false
#print axioms LAT.general_union_false
#check LAT.Triangle.T_cycle
#print axioms LAT.Triangle.T_cycle
#check LAT.Family.nonleaf_count
#print axioms LAT.Family.nonleaf_count
#check LAT.Family.label_count
#print axioms LAT.Family.label_count
#check LAT.Family.R_bigO
#print axioms LAT.Family.R_bigO
