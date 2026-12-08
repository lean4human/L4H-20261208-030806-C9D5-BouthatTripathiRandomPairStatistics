-- trureturing-ref: 65cf0e2d1df66bdf789024cdae335d32b34f6b94
import Target
import D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw

open D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
open D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  refine ⟨gcdPowerPartition_finPartition, gcdPeriodInversion_eq_periodCount,
    gcdPeriodInversion_spec, result n⟩
