import SignalBoundary.Consequences
import SignalBoundary.Collapse
import SignalBoundary.Measures
import SignalBoundary.WeakNonlinearity
import SignalBoundary.Silent
import SignalBoundary.Pointer
import SignalBoundary.PilotWave
import SignalBoundary.PilotWaveBell

/-! Axioms of the main theorems; expected: `propext`, `Classical.choice`, `Quot.sound` only. -/

-- T1-T6: general boundary
#print axioms SignalBoundary.steering
#print axioms SignalBoundary.duality
#print axioms SignalBoundary.exact_boundary
#print axioms SignalBoundary.max_signal_eq
#print axioms SignalBoundary.signal_of_nonlinear
#print axioms SignalBoundary.no_signalling_iff_born
#print axioms SignalBoundary.near_effect_of_weak_signal
#print axioms SignalBoundary.effect_constant_sharp
#print axioms SignalBoundary.evolution_silent_iff_born
#print axioms SignalBoundary.HadamardPair.device_signal_le
#print axioms SignalBoundary.HadamardPair.device_far
#print axioms SignalBoundary.no_dimension_free_bound
#print axioms SignalBoundary.multi_outcome_upper
#print axioms SignalBoundary.multi_outcome_lower
#print axioms SignalBoundary.aliceProb_physical
#print axioms SignalBoundary.exists_protocol
#print axioms SignalBoundary.HVModel.sum_flip_ge
#print axioms SignalBoundary.HVModel.nonequilibrium_signals
#print axioms SignalBoundary.HVModel.signal_le
#print axioms SignalBoundary.HVModel.immune_iff_local
#print axioms SignalBoundary.quantum_chsh
#print axioms SignalBoundary.quantum_nonequilibrium_signals
#print axioms SignalBoundary.toy_model

-- B1, B2: every nonequilibrium measure; exact curve; optimal threshold
#print axioms SignalBoundary.HVModel.signal_le_measure
#print axioms SignalBoundary.HVModel.immune_all_iff
#print axioms SignalBoundary.HVModel.max_signal_curve
#print axioms SignalBoundary.threshold_optimal

-- B3: de Broglie-Bohm
#print axioms SignalBoundary.Packet.cdf_conserved
#print axioms SignalBoundary.Packet.outcome
#print axioms SignalBoundary.Packet.exists_guided
#print axioms SignalBoundary.impulsive_schrodinger
#print axioms SignalBoundary.impulsive_dens
#print axioms SignalBoundary.Packet.joint_wave
#print axioms SignalBoundary.joint_schrodinger
#print axioms SignalBoundary.Packet.run_outcome
#print axioms SignalBoundary.Packet.exists_run
#print axioms SignalBoundary.Packet.ae_run
#print axioms SignalBoundary.Packet.born_table
#print axioms SignalBoundary.bohm_born
#print axioms SignalBoundary.bohm_equilibrium_silent
#print axioms SignalBoundary.bohmBell_chsh
#print axioms SignalBoundary.bohmBell_up
#print axioms SignalBoundary.bohm_signal_curve
#print axioms SignalBoundary.bohmBell_other_silent
#print axioms SignalBoundary.bohm_trajectory_signal

-- B4: arbitrarily weak nonlinearity
#print axioms SignalBoundary.signal_le_of_near_isometry
#print axioms SignalBoundary.kerr_signal_le
#print axioms SignalBoundary.kerr_signal
#print axioms SignalBoundary.kerr_signal_pos

-- B5, B6: silent nonlinearities
#print axioms SignalBoundary.reduced_device_silent
#print axioms SignalBoundary.collapse_model_silent
#print axioms SignalBoundary.dp_prob
#print axioms SignalBoundary.dp_silent

-- B7: structure of silent evolutions
#print axioms SignalBoundary.silent_structure
