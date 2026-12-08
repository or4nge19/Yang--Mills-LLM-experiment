import Formulation.WilsonQuaternionModel
import Formulation.WilsonCumulants

/-! # Kernel interface of the Wilson companions

The snapshot records the level parameters and full kernel types of the public declarations.
It includes the defining expression of the quaternion model, which downstream code can reduce.
-/

open Lean YangMills.Wilson in
run_cmd do
  for decl in #[``law_map, ``centeredMoment_congr, ``continuumLimitFor_congr,
      ``connected_eq_sum_finpartition, ``connected_four_of_centered, ``schwinger_four_sub_pairings,
      ``su2Model, ``continuum_matrix_iff_quaternion] do
    let ci ← getConstInfo decl
    IO.println s!"{decl} {repr ci.levelParams} {repr ci.type}"
    if let .defnInfo d := ci then
      IO.println s!"body {decl} {repr d.value}"
  -- Earlier revisions predate the homomorphism theorem. Appending it preserves their exact prefix.
  if let some ci := (← getEnv).find? `YangMills.Wilson.energy_map then
    IO.println s!"{ci.name} {repr ci.levelParams} {repr ci.type}"
