import HullChecks
open UltrametricPotentials

-- Exact hypotheses and conclusions of Task E5
#print Hull.Disk
#print Hull.Family
#print Hull.Glues
#print Hull.region
#print Hull.OnHull
#check Hull.Family.glue
#check Hull.Family.compatible
#check Hull.task_E5
#check Hull.noncollinear_hull

-- Geometry, gluing and global estimates
#check Hull.Disk.same_point
#check Hull.Disk.bound
#check Hull.Disk.seam
#check Hull.Disk.trace
#check Hull.overlap
#check Hull.Family.edge_agreement
#check Hull.Family.agree
#check Hull.Glues.disk
#check Hull.Glues.unique
#check Hull.propagate
#check Hull.segment_bound
#check Hull.Glues.onHull
#check Hull.OnHull.continuous
#check Hull.OnHull.cut_bound

-- Conditional plane interface and two geometric examples
#print Hull.Retraction
#check Hull.OnHull.extend
#check Hull.noncollinear_of_retraction
#check Hull.square_glued
#check Hull.spoke_glued

-- HullRead.lean
#print axioms Hull.Disk
#print axioms Hull.Disk.Lift
#print axioms Hull.Disk.lift_exists
#print axioms Hull.Disk.same_point
#print axioms Hull.Disk.read
#print axioms Hull.Disk.read_lift
#print axioms Hull.Disk.probability
#print axioms Hull.Disk.bound

-- HullTraces.lean
#print axioms Hull.reverse_parameter
#print axioms Hull.reverse_line
#print axioms Hull.Disk.site
#print axioms Hull.Disk.edge
#print axioms Hull.Disk.directed_trace
#print axioms Hull.Disk.trace
#print axioms Hull.Disk.seam

-- HullFamily.lean
#print axioms Hull.Family
#print axioms Hull.family_exists
#print axioms Hull.part
#print axioms Hull.belongs
#print axioms Hull.Family.face
#print axioms Hull.Family.from_disk
#print axioms Hull.Family.site
#print axioms Hull.Family.trace
#print axioms Hull.Family.seam
#print axioms Hull.Family.probability
#print axioms Hull.Family.bound

-- HullAgreement.lean
#print axioms Hull.overlap
#print axioms Hull.Family.edge_agreement
#print axioms Hull.Family.agree
#print axioms Hull.Glues
#print axioms Hull.Family.paste
#print axioms Hull.Family.paste_face
#print axioms Hull.Family.glues
#print axioms Hull.Glues.face
#print axioms Hull.Glues.unique
#print axioms Hull.Glues.disk

-- HullSegments.lean
#print axioms Hull.touching_member
#print axioms Hull.propagate
#print axioms Hull.parameter_length
#print axioms Hull.continuous_parameter
#print axioms Hull.segment_bound

-- HullBounds.lean
#print axioms Hull.region
#print axioms Hull.site_mem
#print axioms Hull.between
#print axioms Hull.edge_mem
#print axioms Hull.OnHull
#print axioms Hull.cover
#print axioms Hull.size_of_face
#print axioms Hull.Glues.probability
#print axioms Hull.Glues.site
#print axioms Hull.Glues.trace
#print axioms Hull.Glues.hull_bound
#print axioms Hull.Glues.onHull

-- HullContinuity.lean
#print axioms Hull.OnHull.potential_bound
#print axioms Hull.OnHull.cut_bound
#print axioms Hull.OnHull.coordinate_bound
#print axioms Hull.OnHull.modulus
#print axioms Hull.OnHull.continuous

-- HullGluing.lean
#print axioms Hull.Family.glue
#print axioms Hull.Family.compatible
#print axioms Hull.span_size
#print axioms Hull.task_E5
#print axioms Hull.noncollinear_hull

-- HullTransfer.lean
#print axioms Hull.Retraction
#print axioms Hull.OnHull.extend
#print axioms Hull.noncollinear_of_retraction

-- HullChecks.lean
#print axioms Hull.square_glued
#print axioms Hull.isolated_hub_face
#print axioms Hull.spoke_glued
