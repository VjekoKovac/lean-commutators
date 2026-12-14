module
import Solution

/-! Inspect the exported theorem statements and their transitive axiom dependencies. -/

#check Commutators.witness_bound
#print axioms Commutators.witness_bound

#check Commutators.upper_bound
#print axioms Commutators.upper_bound

/- Additional checks following the main steps of the proof. -/
#print axioms Commutators.exists_cuntzFamily_fin
#print axioms Commutators.exists_cuntzPair_of_not_module_finite
#print axioms Commutators.exists_amplification
#print axioms Commutators.delay
#print axioms Commutators.Model.nil
#print axioms Commutators.Model.rec_x
#print axioms Commutators.Model.rec_y
#print axioms Commutators.stabilize
#print axioms Commutators.Model.eigen
#print axioms Commutators.Model.retract
#print axioms Commutators.Model.stable
#print axioms Commutators.Model.left_eigen
#print axioms Commutators.Model.bounds
#print axioms Commutators.Model.equivariance
#print axioms Commutators.exists_companion
#print axioms Commutators.rota
#print axioms Commutators.deflate
#print axioms Commutators.fixed
#print axioms Commutators.Trade.endpoint_norms
#print axioms Commutators.Trade.sim_norms
#print axioms Commutators.trade
#print axioms Commutators.endpoints
#print axioms Commutators.interpolate
#print axioms Commutators.cyclic
#print axioms Commutators.from_path
#print axioms Commutators.explicit_choice
#print axioms Commutators.at_scale
#print axioms Commutators.upperConstant_pos
#print axioms Commutators.witnesses
#print axioms Commutators.m_le
