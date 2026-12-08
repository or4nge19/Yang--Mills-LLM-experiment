import Formulation.WilsonDefinitions

/-! # Change of coordinates in the Wilson model

A trace-preserving homomorphism preserves the plaquette energy. A trace-preserving
continuous group isomorphism transports the Wilson measure and all centered moments.
Equal Lie dimensions and adjoint Casimirs then identify the two continuum statements.
-/

noncomputable section
open MeasureTheory
namespace YangMills.Wilson

variable {G H : GaugeModel}

/-- Plaquette energy is invariant under trace-preserving group homomorphisms. -/
theorem energy_map (φ : G.Carrier →* H.Carrier)
    (htrace : ∀ u, H.normalizedRealTrace (φ u) = G.normalizedRealTrace u)
    {N : ℕ} (U : Field G N) (p : Face N) :
    energy H (fun x μ => φ (U x μ)) p = energy G U p := by
  obtain ⟨⟨x, i, j⟩, _⟩ := p
  simp only [energy, ← map_inv φ, ← map_mul φ, htrace]

variable (e : G.Carrier ≃ₜ* H.Carrier)
variable (htrace : ∀ u, H.normalizedRealTrace (e u) = G.normalizedRealTrace u)

include htrace

/-- Applying the group isomorphism to every bond pushes forward the full Wilson measure. -/
theorem law_map (N : ℕ) [NeZero N] (β : ℝ) :
    (law G N β).map (fun U x μ => e (U x μ)) = law H N β := by
  let E : Field G N ≃ᵐ Field H N := MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.piCongrRight fun _ => e.toHomeomorph.toMeasurableEquiv
  let μ (A : GaugeModel) := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => haar A
  let (A : GaugeModel) : IsProbabilityMeasure (haar A) := ⟨Measure.haarMeasure_self⟩
  have he : MeasurePreserving e (haar G) (haar H) := by
    have hm : Measurable (e : G.Carrier → H.Carrier) := e.continuous.measurable
    let (A : GaugeModel) : (haar A).IsHaarMeasure := by
      dsimp only [haar]
      infer_instance
    let : ((haar G).map e).IsHaarMeasure := e.isHaarMeasure_map (haar G)
    let : IsProbabilityMeasure ((haar G).map e) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact ⟨hm, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..⟩
  have hμ : (μ G).map E = μ H :=
    (measurePreserving_pi _ _ fun _ : Site N =>
      measurePreserving_pi _ _ fun _ : Fin 4 => he).map_eq
  have hA (U : Field G N) : action H (E U) = action G U :=
    Finset.sum_congr rfl fun p _ => energy_map e.toMonoidHom htrace U p
  dsimp only [μ] at hμ
  dsimp only [law]
  change Measure.map E _ = _
  rw [← hμ]
  ext s hs
  rw [Measure.map_apply E.measurable hs,
    withDensity_apply _ (E.measurable hs), withDensity_apply _ hs,
    E.restrict_map, lintegral_map_equiv]
  simp only [integral_map_equiv, hA]

/-- Equality of every finite-volume centered moment, at the same lattice and coupling. -/
theorem centeredMoment_congr (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ}
    (f : Fin n → Point → ℝ) :
    centeredMoment H L m K β f = centeredMoment G L m K β f := by
  let N := siteCount L m K
  let E : Field G N ≃ᵐ Field H N := MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.piCongrRight fun _ => e.toHomeomorph.toMeasurableEquiv
  have hμ : (law G N β).map E = law H N β := law_map e htrace N β
  have hs (g : Point → ℝ) (U : Field G N) :
      smear H L m K g (E U) = smear G L m K g U := by
    dsimp only [smear]
    exact Finset.sum_congr rfl fun p _ => congrArg (· * _) (energy_map e.toMonoidHom htrace U p)
  dsimp only [centeredMoment]
  rw [← hμ]
  simp only [integral_map_equiv, hs, N]

/-- With the same calibration constants, a change of gauge-group coordinates preserves
the entire continuum statement, including its least-root prescription. -/
theorem continuumLimitFor_congr (hdim : H.lieDim = G.lieDim)
    (hcas : H.adjointCasimir = G.adjointCasimir) : ContinuumLimitFor H ↔ ContinuumLimitFor G := by
  simp only [ContinuumLimitFor, bareCoupling, couplingsAt, referenceResponse, fixedPhysicalLevel,
    centeredMoment_congr e htrace, hdim, hcas]

end YangMills.Wilson
end
