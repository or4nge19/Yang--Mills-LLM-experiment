import Formulation.WilsonCumulants
import Formulation.WilsonSubsequence
import Reconstruction.FixedObservable
import Lean.Util.CollectAxioms

/-! # Checks for the Wilson theorems

Run `lake env lean test/WilsonAxioms.lean` from the Lean package to check the axiom dependencies of
the companion declarations and the Euclidean and scalar reconstruction theorems. The example
realizes any trace discrepancy as an energy discrepancy on a side-two lattice. The empty
partition fixes the value of the challenge’s connected function in degree zero.
-/

open Lean YangMills YangMills.Wilson in
run_cmd do
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``energy_map, ``law_map, ``centeredMoment_congr, ``continuumLimitFor_congr,
      ``su2Model, ``continuum_matrix_iff_quaternion, ``connected_eq_sum_finpartition,
      ``connected_four_of_centered, ``schwinger_four_sub_pairings, ``wilson_subsequence,
      ``su2_fixed_observable_continuum_limit, ``su2_fixed_observable_wightman_reconstruction] do
    let used ← collectAxioms decl
    unless used.all expected.contains && expected.all used.contains do
      throwError "{decl} depends on {used}; expected {expected}"

open YangMills.Wilson in
-- The four positively oriented bond values around this face are u, 1, 1, 1.
example {G H : GaugeModel} (φ : G.Carrier →* H.Carrier) (u : G.Carrier)
    (hu : H.normalizedRealTrace (φ u) ≠ G.normalizedRealTrace u) :
    ∃ (U : Field G 2) (p : Face 2), energy H (fun x μ => φ (U x μ)) p ≠ energy G U p := by
  classical
  let U : Field G 2 := fun x μ => if x 1 = 0 ∧ μ = 0 then u else 1
  let p : Face 2 := ⟨(0, 0, 1), by decide⟩
  refine ⟨U, p, ?_⟩
  simpa [U, p, energy, Pi.single_apply] using hu

open YangMills YangMills.Wilson Finset in
example (S : WilsonOS.Family) (f : Fin 0 → Point → ℝ) : connected S f = 1 := by
  classical
  have parts (π : Finpartition (⊥ : Finset (Fin 0))) : π.parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  rw [connected_eq_sum_finpartition, show (univ : Finset (Fin 0)) = ⊥ by decide,
    Fintype.sum_unique, parts]
  simp
