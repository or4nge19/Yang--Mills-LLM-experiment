import Formulation.WilsonDefinitions

/-! # Change of coordinates in the Wilson model

A continuous group isomorphism matching the normalized real traces preserves the finite
Wilson law and all centered moments. The Lie dimension and adjoint Casimir enter only
in the calibration and asymptotic coefficient of the continuum statement.
-/

noncomputable section
open MeasureTheory
namespace YangMills.Wilson

variable {G H : GaugeModel} (e : G.Carrier ≃ₜ* H.Carrier)
variable (htrace : ∀ u, H.normalizedRealTrace (e u) = G.normalizedRealTrace u)

private def fieldEquiv (N : ℕ) : Field G N ≃ᵐ Field H N :=
  MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.piCongrRight fun _ => e.toHomeomorph.toMeasurableEquiv

include htrace in
private theorem energy_fieldEquiv {N : ℕ} (U : Field G N) (p : Face N) :
    energy H (fieldEquiv e N U) p = energy G U p := by
  obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p
  unfold energy
  dsimp only
  change 1 - H.normalizedRealTrace (e _ * e _ * (e _)⁻¹ * (e _)⁻¹) = _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, htrace]

private abbrev fieldMeasure (G : GaugeModel) (N : ℕ) [NeZero N] : Measure (Field G N) :=
  Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => haar G

private theorem fieldMeasure_map (N : ℕ) [NeZero N] :
    (fieldMeasure G N).map (fieldEquiv e N) = fieldMeasure H N := by
  let : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩
  let : IsProbabilityMeasure (haar H) := ⟨Measure.haarMeasure_self⟩
  let (A : GaugeModel) : (haar A).IsHaarMeasure := by unfold haar; infer_instance
  let : ((haar G).map e).IsHaarMeasure := e.isHaarMeasure_map (haar G)
  let : IsProbabilityMeasure ((haar G).map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have he : MeasurePreserving e (haar G) (haar H) :=
    ⟨e.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..⟩
  have h₁ := measurePreserving_pi (fun _ : Fin 4 => haar G) (fun _ => haar H) (fun _ => he)
  exact (measurePreserving_pi (fun _ : Site N => Measure.pi fun _ : Fin 4 => haar G)
    (fun _ => Measure.pi fun _ : Fin 4 => haar H) (fun _ => h₁)).map_eq

private theorem wilsonLaw_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) (hμ : μ.map e = ν)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x, b (e x) = a x) (β : ℝ) :
    (μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp (-β * a x) / ∫ z, Real.exp (-β * a z) ∂μ))).map e =
    ν.withDensity (fun y => ENNReal.ofReal
      (Real.exp (-β * b y) / ∫ z, Real.exp (-β * b z) ∂ν)) := by
  subst ν
  have hZ : (∫ z, Real.exp (-β * b z) ∂μ.map e) = ∫ x, Real.exp (-β * a x) ∂μ := by
    rw [integral_map_equiv]
    simp only [ha]
  rw [hZ]
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.restrict_map, lintegral_map_equiv]
  simp only [ha]


include htrace

/-- Applying the group isomorphism to every bond pushes forward the full Wilson measure. -/
theorem law_map (N : ℕ) [NeZero N] (β : ℝ) :
    (law G N β).map (fun U x μ => e (U x μ)) = law H N β := by
  apply wilsonLaw_map (fieldEquiv e N) _ _ (fieldMeasure_map e N) _ _ _ β
  intro U
  simp only [action, energy_fieldEquiv e htrace]

private theorem smear_fieldEquiv (L m K : ℕ) [NeZero L] (f : Point → ℝ)
    (U : Field G (siteCount L m K)) :
    smear H L m K f (fieldEquiv e _ U) = smear G L m K f U := by
  simp only [smear, energy_fieldEquiv e htrace]

/-- Equality of every finite-volume centered moment, at the same lattice and coupling. -/
theorem centeredMoment_congr (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ}
    (f : Fin n → Point → ℝ) :
    centeredMoment H L m K β f = centeredMoment G L m K β f := by
  let N := siteCount L m K
  have hμ : (law G N β).map (fieldEquiv e N) = law H N β := law_map e htrace N β
  unfold centeredMoment
  change (∫ U, ∏ i, (smear H L m K (f i) U -
      ∫ V, smear H L m K (f i) V ∂law H N β) ∂law H N β) = _
  rw [← hμ]
  simp only [N, integral_map_equiv, smear_fieldEquiv e htrace]

/-- With the same calibration constants, a change of gauge-group coordinates preserves
the entire continuum statement, including its least-root prescription. -/
theorem continuumLimitFor_congr (hdim : H.lieDim = G.lieDim)
    (hcas : H.adjointCasimir = G.adjointCasimir) : ContinuumLimitFor H ↔ ContinuumLimitFor G := by
  simp only [ContinuumLimitFor, bareCoupling, couplingsAt, referenceResponse, fixedPhysicalLevel,
    centeredMoment_congr e htrace, hdim, hcas]

/-- info: 'YangMills.Wilson.law_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms law_map

/-- info: 'YangMills.Wilson.centeredMoment_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms centeredMoment_congr

/-- info: 'YangMills.Wilson.continuumLimitFor_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuumLimitFor_congr

end YangMills.Wilson
end
