import YangMills.Construction.Lattice.HaarAndGaugeInvarianceProof

/-! # Integrals under the periodic Wilson law

Independent positive links carry product Haar measure. Their compact configuration space
bounds every continuous observable on the support of the Wilson law.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace YangMills.Construction.PeriodicLattice
open Matrices

/-- The partition function is Haar integration of the Boltzmann weight over the positive links. -/
theorem partitionFunction_eq_integral_gaugeFieldHaar (L m K : ℕ) (β : ℝ) :
    partitionFunction L m K β =
      ∫ v, boltzmannWeight β (gaugeFieldOfPositive v) ∂gaugeFieldHaar L m (K : ℤ) :=
  HaarWilsonInvarianceProof.measurableEmbedding_gaugeFieldOfPositive.integral_map _

variable {L m K : ℕ}

/-- The normalized Wilson integral in independent positive-link coordinates, for observables
valued in a real normed space. For real observables this specializes to
`HaarWilsonInvarianceProof.integral_wilsonGibbsMeasure`. -/
theorem integral_wilsonGibbsMeasure_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite (Plaquette L m (K : ℤ))] (β : ℝ) (F : (Bond L m (K : ℤ) → ComplexMatrix2) → E) :
    (∫ U, F U ∂wilsonGibbsMeasure L m K β) =
      (partitionFunction L m K β)⁻¹ • ∫ v, boltzmannWeight β (gaugeFieldOfPositive v) •
        F (gaugeFieldOfPositive v) ∂gaugeFieldHaar L m (K : ℤ) := by
  let : SecondCountableTopology ComplexMatrix2 :=
    HaarWilsonInvarianceProof.secondCountableTopology_complexMatrix2
  have hw : Measurable fun U : Bond L m (K : ℤ) → ComplexMatrix2 =>
      ENNReal.ofReal (boltzmannWeight β U) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp
        (continuous_const.mul HaarWilsonInvarianceProof.continuous_wilsonAction)).measurable
  have hZ : 0 ≤ partitionFunction L m K β := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [wilsonGibbsMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ,
    integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun _ => ENNReal.ofReal_lt_top),
    productHaarMeasure,
    HaarWilsonInvarianceProof.measurableEmbedding_gaugeFieldOfPositive.integral_map]
  simp only [boltzmannWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Continuity in the independent positive links gives every moment under a finite Wilson law.
The observable can take arbitrary values outside the image of the link parametrization. -/
theorem memLp_wilsonGibbsMeasure_of_continuous_comp {E : Type*} [NormedAddCommGroup E]
    {F : (Bond L m (K : ℤ) → ComplexMatrix2) → E} (hF : Continuous (F ∘ gaugeFieldOfPositive))
    (β : ℝ) [IsFiniteMeasure (wilsonGibbsMeasure L m K β)] (p : ℝ≥0∞) :
    MemLp F p (wilsonGibbsMeasure L m K β) := by
  let : SecondCountableTopology ComplexMatrix2.specialUnitary :=
    HaarWilsonInvarianceProof.secondCountableTopology_specialUnitary
  have he := HaarWilsonInvarianceProof.measurableEmbedding_gaugeFieldOfPositive
    (L := L) (m := m) (j := (K : ℤ))
  have hμ : wilsonGibbsMeasure L m K β ≪ productHaarMeasure L m (K : ℤ) := by
    intro S hS
    rw [wilsonGibbsMeasure, Measure.smul_apply, withDensity_absolutelyContinuous _ _ hS, smul_zero]
  have hm : AEStronglyMeasurable F (productHaarMeasure L m (K : ℤ)) :=
    he.aestronglyMeasurable_map_iff.2 hF.aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have h : ∀ᵐ U ∂productHaarMeasure L m (K : ℤ), ‖F U‖ ≤ C :=
    he.ae_map_iff.2 (.of_forall fun v => hC v (mem_univ v))
  exact MemLp.of_bound (hm.mono_ac hμ) C (hμ.ae_le h)

end YangMills.Construction.PeriodicLattice
