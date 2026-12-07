import Formulation.WilsonChangeOfCoordinates
import YangMills.Construction.ClusterExpansionOfAStep.UnitQuaternionsAreTheMatrixGroupProof

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace YangMills.Wilson
open Construction Construction.ClusterExpansionOfAStep

/-- Quaternion coordinates used by the SU(2) construction. -/
def su2Model : GaugeModel where
  Carrier := BlockAverages.UnitQuaternion
  normalizedRealTrace u := (u : ℍ[ℝ]).re
  lieDim := 3
  adjointCasimir := 8

/-- The matrix and quaternion coordinates give the same continuum proposition. -/
theorem continuum_matrix_iff_quaternion :
    ContinuumLimitFor (specialUnitary 2) ↔ ContinuumLimitFor su2Model := by
  apply continuumLimitFor_congr (G := su2Model) (H := specialUnitary 2)
    unitQuaternionEquivSpecialUnitary
  · intro q
    let u : BlockAverages.UnitQuaternion := q
    change (Matrices.ComplexMatrix2.fullTrace
      (unitQuaternionEquivSpecialUnitary u : Matrices.ComplexMatrix2)).re / 2 = (u : ℍ[ℝ]).re
    rw [(unitQuaternionHaarTraceNorm_holds.2.1 u).1]
    ring
  · decide
  · change 2 * (2 : ℝ)^2 = 8
    norm_num

/-- info: 'YangMills.Wilson.continuum_matrix_iff_quaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuum_matrix_iff_quaternion

end YangMills.Wilson
end
