import Formulation.WilsonChangeOfCoordinates
import YangMills.Construction.ClusterExpansionOfAStep.UnitQuaternionsAreTheMatrixGroupProof

/-! # The Wilson model in quaternion coordinates

The real part of a unit quaternion is the normalized real trace of its SU(2) matrix.
Both models have Lie dimension 3 and adjoint Casimir 8, so the coordinate-change theorem
identifies their continuum statements.
-/

noncomputable section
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
  · change ∀ u : BlockAverages.UnitQuaternion,
      (Matrices.ComplexMatrix2.fullTrace (unitQuaternionEquivSpecialUnitary u)).re / 2 =
        (u : ℍ[ℝ]).re
    intro u
    simpa only [div_eq_inv_mul, mul_one] using (unitQuaternionHaarTraceNorm_holds.2.1 u).1.symm
  · decide
  · change 2 * (2 : ℝ)^2 = 8
    norm_num

end YangMills.Wilson
end
