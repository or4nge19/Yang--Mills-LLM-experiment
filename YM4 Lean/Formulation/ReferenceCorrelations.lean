import Formulation.GibbsCalibration
import Formulation.WilsonGibbsIntegrals
import YangMills.Construction.Continuum.SchwingerFunctions
import YangMills.Construction.Conventions.StandingParameters
import YangMills.Construction.Lattice.WilsonWeightGaugeInvarianceProof
import YangMills.Construction.Lattice.ObservableGeneratingFunctionAndConnectedFunctionsProof
import YangMills.Construction.Cumulants.Covariance
import YangMills.Construction.Lattice.WilsonActionAsAPlaquetteSumAndSymmetriesOfProductHaarProof

/-! # The connected two-point function at one cutoff

The reference observable is the covariance of two smeared plaquette energies under the periodic
Wilson law. It is continuous in the inverse temperature and tends to zero as the lattice freezes.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section

namespace YangMills
open Construction Construction.PeriodicLattice Construction.Matrices

namespace ReferenceCalibration
open TorusBound.ObservableCumulants

variable (s : Conventions.StandingParameters) (K : ℕ+)
local notation "Link" => PositivelyOrientedBond s.L s.m ((K : ℕ) : ℤ)
local notation "MatrixField" => Bond s.L s.m ((K : ℕ) : ℤ) → ComplexMatrix2
local notation "LinkConfig" => Link → ComplexMatrix2.specialUnitary

private local instance : Fintype (Plaquette s.L s.m ((K : ℕ) : ℤ)) :=
  @Fintype.ofFinite _ (WilsonPlaquetteSum.finite_plaquette (by have := s.isAdmissible.2; omega) K)

private theorem cost_nonneg (v : LinkConfig) (p : Plaquette s.L s.m ((K : ℕ) : ℤ)) :
    0 ≤ plaquetteCost (gaugeFieldOfPositive v) p := by
  apply (WilsonWeightGaugeInvariance.plaquetteEnergy_mem_Icc _ p).1
  apply WilsonWeightGaugeInvariance.gaugeFieldOfPositive_mem _ v
  exact fun _ => Counting.not_isPositivelyOriented_opposite
    (by have := s.isAdmissible.2; omega) (by have := K.pos; have := s.m.pos; omega)

private theorem energy_at_min (f : FourTorus s.L s.m → ℝ) (v : LinkConfig)
    (hv : wilsonAction (gaugeFieldOfPositive v) = 0) :
    smearedObservable f (gaugeFieldOfPositive v) = 0 := by
  rw [wilsonAction_eq_sum] at hv
  rw [smearedObservable_eq_sum]
  exact Finset.sum_eq_zero fun p hp => by
    rw [(Finset.sum_eq_zero_iff_of_nonneg (fun q _ => cost_nonneg s K v q)).mp hv p hp, zero_smul]

private theorem action_one : wilsonAction (gaugeFieldOfPositive (1 : LinkConfig)) = 0 := by
  have hfield : gaugeFieldOfPositive (1 : LinkConfig) = 1 := by
    funext b
    simp [gaugeFieldOfPositive]
  rw [hfield, wilsonAction_eq_sum]
  apply Finset.sum_eq_zero
  intro p _
  simp [plaquetteCost, plaquetteHolonomy, pathHolonomy, Plaquette.boundaryBonds,
    ComplexMatrix2.fullTrace, Matrix.trace]

private theorem expectation_continuous (F : MatrixField → ℝ) (hF : Continuous F) :
    Continuous (fun β : ℝ => ∫ U, F U ∂wilsonGibbsMeasure s.L s.m K β) := by
  simp_rw [integral_wilsonGibbsMeasure_eq_smul, partitionFunction_eq_integral_gaugeFieldHaar,
    smul_eq_mul, ← div_eq_inv_mul, mul_comm (boltzmannWeight _ _) _]
  let μ := gaugeFieldHaar s.L s.m ((K : ℕ) : ℤ)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have ha : Continuous (wilsonAction ∘ gaugeFieldOfPositive : LinkConfig → ℝ) :=
    continuous_wilsonAction.comp HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive
  have hw : Continuous (fun z : ℝ × LinkConfig =>
      Real.exp (-z.1 * wilsonAction (gaugeFieldOfPositive z.2))) :=
    Real.continuous_exp.comp (continuous_fst.neg.mul (ha.comp continuous_snd))
  have param {u : ℝ → LinkConfig → ℝ} (hu : Continuous u.uncurry) :
      Continuous (fun b => ∫ v, u b v ∂μ) := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) hu
      (isCompact_univ (X := LinkConfig))
  apply Continuous.div
  · apply param
    exact (((hF.comp HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive).comp continuous_snd).mul hw)
  · apply param
    exact hw
  · intro β
    apply ne_of_gt
    exact integral_exp_pos ((Real.continuous_exp.comp (continuous_const.mul ha)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem expectation_cold (F : MatrixField → ℝ) (hF : Continuous F)
    (hf : ∀ v, wilsonAction (gaugeFieldOfPositive v) = 0 → F (gaugeFieldOfPositive v) = 0) :
    Tendsto (fun β : ℝ => ∫ U, F U ∂wilsonGibbsMeasure s.L s.m K β) atTop (𝓝 0) := by
  simp_rw [integral_wilsonGibbsMeasure_eq_smul, partitionFunction_eq_integral_gaugeFieldHaar,
    smul_eq_mul, ← div_eq_inv_mul, mul_comm (boltzmannWeight _ _) _]
  let : Finite Link := by
    have := Counting.bond_finite (L := s.L) (m := (s.m : ℕ)) (j := ((K : ℕ) : ℤ))
      (by have := s.isAdmissible.2; omega) (by have := s.m.pos; omega)
    exact Subtype.finite
  let μ := gaugeFieldHaar s.L s.m ((K : ℕ) : ℤ)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let : Fintype Link := Fintype.ofFinite Link
  let : μ.IsOpenPosMeasure := by
    change (Measure.infinitePi (fun _ : Link => ComplexMatrix2.haarProb)).IsOpenPosMeasure
    rw [Measure.infinitePi_eq_pi]
    let : ComplexMatrix2.haarProb.IsOpenPosMeasure :=
      inferInstanceAs (Measure.haarMeasure ⊤).IsOpenPosMeasure
    infer_instance
  apply Formulation.cold_gibbs_expectation μ (wilsonAction ∘ gaugeFieldOfPositive)
    (F ∘ gaugeFieldOfPositive)
    (continuous_wilsonAction.comp HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive)
    (hF.comp HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive) _ 1 (action_one s K) hf
  intro v
  rw [Function.comp_apply, wilsonAction_eq_sum]
  exact Finset.sum_nonneg fun p _ => cost_nonneg s K v p

/-- The mixed second moment minus the product of the first moments of the two test energies. -/
def energyCovariance (f : Fin 2 → FourTorus s.L s.m → ℝ) (β : ℝ) :=
  let μ := wilsonGibbsMeasure s.L s.m K β
  (∫ U, smearedObservable (f 0) U * smearedObservable (f 1) U ∂μ) -
    (∫ U, smearedObservable (f 0) U ∂μ) * (∫ U, smearedObservable (f 1) U ∂μ)

/-- The mixed-moment formula is the centered covariance for every real inverse temperature. -/
theorem energyCovariance_eq_covariance (f : Fin 2 → FourTorus s.L s.m → ℝ) (β : ℝ) :
    energyCovariance s K f β = cov[smearedObservable (f 0), smearedObservable (f 1);
      wilsonGibbsMeasure s.L s.m K β] := by
  let : IsProbabilityMeasure (wilsonGibbsMeasure s.L s.m K β) :=
    (WilsonWeightGaugeInvariance.statement_holds s.L s.m K β
      (by have := s.isAdmissible.2; omega) s.m.pos K.pos).2.2.2.2.2.2.2.1
  have hmem (i : Fin 2) : MemLp (smearedObservable (f i)) 2 (wilsonGibbsMeasure s.L s.m K β) :=
    memLp_wilsonGibbsMeasure_of_continuous_comp
      ((continuous_smearedObservable (f i)).comp
        HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive) β 2
  exact (covariance_eq_sub (hmem 0) (hmem 1)).symm

/-- The complex connected two-point function is exactly the real covariance at every inverse
temperature. In particular its imaginary part vanishes. -/
theorem connectedSchwinger_two (f : Fin 2 → FourTorus s.L s.m → ℝ) (β : ℝ) :
    SchwingerFunctions.connectedSchwinger s.L s.m K β f =
      (cov[smearedObservable (f 0), smearedObservable (f 1);
        wilsonGibbsMeasure s.L s.m K β] : ℂ) := by
  let : IsProbabilityMeasure (wilsonGibbsMeasure s.L s.m K β) :=
    (WilsonWeightGaugeInvariance.statement_holds s.L s.m K β
      (by have := s.isAdmissible.2; omega) s.m.pos K.pos).2.2.2.2.2.2.2.1
  apply Cumulants.mixedCumulant_two_eq_covariance
  exact fun i => memLp_wilsonGibbsMeasure_of_continuous_comp (K := ↑K)
    ((continuous_smearedObservable (f i)).comp
      HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive) β ∞

theorem covariance_continuous (f : Fin 2 → FourTorus s.L s.m → ℝ) :
    Continuous (energyCovariance s K f) :=
  (expectation_continuous s K _ ((continuous_smearedObservable (f 0)).mul
    (continuous_smearedObservable (f 1)))).sub ((expectation_continuous s K _
    (continuous_smearedObservable (f 0))).mul (expectation_continuous s K _ (continuous_smearedObservable (f 1))))

theorem covariance_cold (f : Fin 2 → FourTorus s.L s.m → ℝ) :
    Tendsto (energyCovariance s K f) atTop (𝓝 0) := by
  have h (i : Fin 2) := expectation_cold s K _ (continuous_smearedObservable (f i))
    (energy_at_min s K (f i))
  have hp := expectation_cold s K _ ((continuous_smearedObservable (f 0)).mul
    (continuous_smearedObservable (f 1))) (fun v hv => by
      change smearedObservable (f 0) (gaugeFieldOfPositive v) *
        smearedObservable (f 1) (gaugeFieldOfPositive v) = 0
      rw [energy_at_min s K (f 0) v hv, zero_mul])
  have hcov := hp.sub ((h 0).mul (h 1))
  rw [mul_zero, sub_zero] at hcov
  exact hcov

/-- The raw-moment formula at positive inverse temperature. The complex identity
`connectedSchwinger_two` holds for every real inverse temperature. -/
theorem reference_covariance_eq (f : Fin 2 → FourTorus s.L s.m → ℝ) {β : ℝ} (hβ : 0 < β) :
    (SchwingerFunctions.connectedSchwinger s.L s.m K β f).re = energyCovariance s K f β := by
  have onPositive : EqOn (fun b => (SchwingerFunctions.connectedSchwinger s.L s.m K b f).re)
      (energyCovariance s K f) (Ioi 0) := fun b _ =>
    (congrArg Complex.re (connectedSchwinger_two s K f b)).trans
      (energyCovariance_eq_covariance s K f b).symm
  exact onPositive hβ

end ReferenceCalibration

/-- At positive inverse temperature the real part of the order-two connected Schwinger function
is the mixed second moment minus the product of the first moments. -/
theorem connectedSchwinger_two_eq_covariance (s : Conventions.StandingParameters)
    (β : ℝ) (hβ : 0 < β) (f : Fin 2 → s.Torus → ℝ) :
    (SchwingerFunctions.connectedSchwinger s.L s.m s.K β f).re =
    (∫ U, smearedObservable (f 0) U * smearedObservable (f 1) U ∂wilsonGibbsMeasure s.L s.m s.K β) -
      (∫ U, smearedObservable (f 0) U ∂wilsonGibbsMeasure s.L s.m s.K β) *
      ∫ U, smearedObservable (f 1) U ∂wilsonGibbsMeasure s.L s.m s.K β :=
  ReferenceCalibration.reference_covariance_eq s s.K f hβ

end YangMills
end
