import SignalBoundary
open SignalBoundary
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.numericTypes true
set_option pp.coercions.types true
#check @exact_boundary
#check @max_signal_eq
#check @near_effect_of_weak_signal
#check @effect_constant_sharp
#check @no_signalling_iff_born
#check @evolution_silent_iff_born
#check @no_dimension_free_bound
#check @multi_outcome_upper
#check @HadamardPair.device_signal_le
#check @HadamardPair.device_far
#check @HVModel.nonequilibrium_signals
#check @HVModel.signal_le
#check @quantum_nonequilibrium_signals
#check @HVModel.immune_iff_local
#check @toy_model
-- instances actually used for `0 ≤ F`, `‖Ψ‖` and the star on operators
set_option pp.explicit true in
#check @no_signalling_iff_born
set_option pp.all true in
#check @near_effect_of_weak_signal
set_option pp.all true in
#print SignalBoundary.Protocol
