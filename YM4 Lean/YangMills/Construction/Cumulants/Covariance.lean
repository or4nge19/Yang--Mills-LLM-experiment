import YangMills.Construction.Cumulants.MomentGeneratingFunctionRegularityProof
import YangMills.Construction.ReflectionPositivity.CentredMomentsAreSumsOfCumulantsProof

/-! # The second mixed cumulant

For essentially bounded real observables, the mixed derivative of the logarithm of their
joint moment-generating function at the origin equals their centered covariance.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YangMills.Construction.Cumulants

/-- The order-two log-generating-function cumulant of essentially bounded real observables is
their centered covariance. Passing to bounded measurable representatives leaves all moments
and the generating function unchanged. -/
theorem mixedCumulant_two_eq_covariance {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 2 → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) ∞ μ) :
    mixedCumulant μ X = (cov[X 0, X 1; μ] : ℂ) := by
  have rep (i : Fin 2) : ∃ f, Probability.IsBoundedRealRV f ∧ X i =ᵐ[μ] f := by
    have hm := (hX i).aestronglyMeasurable
    have hbound : eLpNormEssSup (X i) μ < ∞ := by
      simpa (disch := assumption) only [eLpNorm_exponent_top] using (hX i).eLpNorm_lt_top
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hbound
    refine ⟨fun x => min (C : ℝ) (max (-C : ℝ) (hm.mk (X i) x)), ⟨?_, C, ?_⟩, ?_⟩
    · exact measurable_const.min (measurable_const.max hm.stronglyMeasurable_mk.measurable)
    · intro x
      exact abs_le.2 ⟨le_min (by linarith [C.property]) (le_max_left _ _), min_le_left _ _⟩
    · filter_upwards [hm.ae_eq_mk, hC] with x hx hxC
      have hb : |X i x| ≤ (C : ℝ) := NNReal.coe_le_coe.mpr hxC
      rw [← hx, max_eq_right (abs_le.mp hb).1, min_eq_right (abs_le.mp hb).2]
  choose Y hY hXY using rep
  have hprod : (fun x => X 0 x * X 1 x) =ᵐ[μ] (fun x => Y 0 x * Y 1 x) :=
    (hXY 0).mul (hXY 1)
  have hy : Y = ![Y 0, Y 1] := by funext i; fin_cases i <;> rfl
  calc
    _ = mixedCumulant μ Y :=
      ReflectionPositivity.CutoffMirrors.CentredMomentExpansion.mixedCumulant_congr_ae hXY
    _ = _ := by
      conv_lhs => rw [hy]
      rw [(momentGeneratingFunctionRegularity_holds _ μ).2 (Y 0) (Y 1)
        (hY 0).measurable (hY 1).measurable (hY 0).bounded (hY 1).bounded,
        covariance_eq_sub ((hX 0).mono_exponent le_top) ((hX 1).mono_exponent le_top)]
      exact congrArg Complex.ofReal (congrArg₂ (· - ·) (integral_congr_ae hprod).symm
        (congrArg₂ (· * ·) (integral_congr_ae (hXY 0)).symm (integral_congr_ae (hXY 1)).symm))

end YangMills.Construction.Cumulants
