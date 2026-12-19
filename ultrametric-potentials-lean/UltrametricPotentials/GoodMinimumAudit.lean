import EquilateralMinimum
open UltrametricPotentials UltrametricPotentials.Moments

-- Exact induction hypothesis, selection and fixed traces
#print Flip.SmallerCoordinates
#print Present.Winner
#print Present.Preferred
#print Flip.Good
#print PositiveWeights

-- The triangle and positive polygon branches
#check Flip.SelectedTriangle.tight
#check Flip.SelectedTriangle.on_disk
#check Flip.SelectedTriangle.coordinates
#check Flip.positive_winner_solution

-- The reduction distinguishes original size and strict decrease
#check Flip.restore_reduced
#check Flip.reduced_same_table
#check Flip.reduced_winner
#check Flip.route_solution_iff
#check Flip.smaller_metric_cases
#check Flip.shorter_disks
#print Flip.winner_solution
#check Flip.winner_good
#print Flip.task_B_good_minimizer
#check Flip.goodSquares_nonempty

-- Vector formulation and extension to the closed positive orthant
#print Flip.PairVector
#print Flip.coefficientTable
#check Flip.objective_dot
#check Flip.winner_dot_le
#check Flip.task_B_vector
#check Flip.good_support_positive
#check Flip.good_minimum_nonneg
#check Flip.good_support_nonneg

-- Three-corner checks without an induction hypothesis
#check Flip.triangle_good_minimum
#check Flip.MinimumCheck.folded_winner
#check Flip.MinimumCheck.folded_good
#check Flip.MinimumCheck.no_positive_winner
#check Flip.MinimumCheck.equilateral_winner
#check Flip.MinimumCheck.equilateral_coordinates

-- WinnerTriangle.lean
#print axioms Moments.Flip.SelectedTriangle.site
#print axioms Moments.Flip.SelectedTriangle.side
#print axioms Moments.Flip.SelectedTriangle.tight
#print axioms Moments.Flip.SelectedTriangle.full_tile
#print axioms Moments.Flip.SelectedTriangle.inside
#print axioms Moments.Flip.SelectedTriangle.on_disk
#print axioms Moments.Flip.SelectedTriangle.coordinates
#print axioms Moments.Flip.positive_winner_solution

-- WinnerRoute.lean
#print axioms Moments.Flip.Recut.toRoute
#print axioms Moments.Flip.restore_reduced
#print axioms Moments.Flip.reduced_same_table
#print axioms Moments.Flip.reduced_winner

-- WinnerTransfer.lean
#print axioms Moments.Flip.rim_incidence
#print axioms Moments.Flip.solution_to_outer
#print axioms Moments.Flip.outer_to_solution
#print axioms Moments.Flip.route_solution_iff

-- ShorterDisks.lean
#print axioms Moments.Flip.admissible_costs
#print axioms Moments.Flip.cost_span
#print axioms Moments.Flip.reference_data
#print axioms Moments.Flip.smaller_metric_cases
#print axioms Moments.Flip.shorter_disks

-- GoodMinimum.lean
#print axioms Moments.Flip.winner_solution
#print axioms Moments.Flip.winner_good
#print axioms Moments.Flip.input_admissible
#print axioms Moments.Flip.task_B_good_minimizer
#print axioms Moments.Flip.goodSquares_nonempty

-- PositiveCoefficients.lean
#print axioms Moments.Flip.PairVector
#print axioms Moments.Flip.coefficientTable
#print axioms Moments.Flip.coefficient_entry
#print axioms Moments.Flip.positive_coefficients
#print axioms Moments.Flip.objective_dot
#print axioms Moments.Flip.winner_dot_le
#print axioms Moments.Flip.task_B_vector
#print axioms Moments.Flip.good_support_positive

-- NonnegativeCoefficients.lean
#print axioms Moments.Flip.continuous_pair_dot
#print axioms Moments.Flip.perturb_dot_le
#print axioms Moments.Flip.perturb_dot_limit
#print axioms Moments.Flip.good_minimum_nonneg
#print axioms Moments.Flip.good_support_nonneg

-- MinimumChecks.lean
#print axioms Moments.Flip.smaller_triangle
#print axioms Moments.Flip.triangle_good_minimum
#print axioms Moments.Flip.MinimumCheck.tight_winner
#print axioms Moments.Flip.MinimumCheck.foldPoint
#print axioms Moments.Flip.MinimumCheck.folded_lengths
#print axioms Moments.Flip.MinimumCheck.folded_winner
#print axioms Moments.Flip.MinimumCheck.folded_good
#print axioms Moments.Flip.MinimumCheck.no_positive_winner

-- EquilateralMinimum.lean
#print axioms Moments.Flip.MinimumCheck.discreteThree
#print axioms Moments.Flip.MinimumCheck.equilateral
#print axioms Moments.Flip.MinimumCheck.strict_equilateral
#print axioms Moments.Flip.MinimumCheck.unit_sides
#print axioms Moments.Flip.MinimumCheck.equilateralDisk
#print axioms Moments.Flip.MinimumCheck.equilateral_winner
#print axioms Moments.Flip.MinimumCheck.equilateral_coordinates
