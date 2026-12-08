# Verification

## December 8, 2026 reference calibration

At finite cutoff the complex connected two-point function equals the real covariance of the two smeared energies for every real inverse temperature. The result follows from the second mixed cumulant formula for essentially bounded real observables under a probability measure. The earlier raw-moment formula still holds by definition. The positive-link integration formula extends the existing real-valued identity to observables in a real normed space. Continuity on positive-link configurations gives membership in every `Lᵖ` under a finite Wilson law, including `L∞`. [Second cumulant](../YangMills/Construction/Cumulants/Covariance.lean) · [Calibration](../Formulation/ReferenceCorrelations.lean) · [Wilson integrals](../Formulation/WilsonGibbsIntegrals.lean)

Lean 4.33.1 compiled and replayed all 18 affected modules, including the Euclidean theorem, scalar reconstruction and cutoff limit. The second cumulant, Wilson integrals and reference calibration also compiled and replayed on Lean 4.34.1. Counting each module itself, the standalone cumulant theorem imports 42 project modules. The calibration module now imports 598, down from 7,356.

At the published pin, the 23 previous kernel types and the defining expression of the quaternion model are byte-identical. The snapshot adds six theorems. All 32 declarations in the release audit depend on precisely `propext`, `Classical.choice`, and `Quot.sound`. Removing choice from the expected set caused the audit to fail. Lean also checked that a doubled point mass separates the centered and raw covariance formulas, and that the bounded constant one has infinite first moment for counting measure on the natural numbers. The named declarations and snapshot digests are recorded with the module receipts. [Verification data](verification.json)

The native comparator checked the fresh two-root proof export against the frozen challenge, matching 6,088 declarations and 2,628 theorem types. It checked the axiom dependencies of 2,627 challenge helper proofs and found zero definition holes. The exporter flushes after writing both roots and exits before releasing its memoization table. The original and revised executables produced identical bytes on the natural addition and Mathlib covariance controls. [Comparator instructions](../scripts/comparator/README.md)

## December 8, 2026 sources

On Lean 4.33.1, the three Wilson companions, their three downstream modules through `Formulation.WilsonSubsequence`, and `Reconstruction.FixedObservable` compiled and passed kernel replay. The 12,591 Lean sources have fingerprint `ce3fe45c2bc7c400c9aab921f542da3810f9f65c2d5e24bb95419353a11883f5`.

The eight public declarations from December 7 have byte-identical elaborated types. The defining expression for `su2Model` also agrees. The earlier output is the identical 553,041-byte prefix of the current output, which appends the type of `energy_map`. The README at that revision gives the command for checking the nine-declaration snapshot at the published Lean and Mathlib pins. The eight-declaration prefix alone fails that check. [Interface check](https://github.com/or4nge19/Yang--Mills-LLM-experiment/blob/3d3bccd2e1cfcb2c30d0d76e5adc84d31197e3b4/YM4%20Lean/test/WilsonInterface.lean)

The axiom audit checked all nine companion declarations and the three Euclidean and reconstruction entry points. Each depends on precisely `propext`, `Classical.choice`, and `Quot.sound`. Removing `Classical.choice` from the expected set made the audit fail. It also checks that the challenge’s empty partition gives one in degree zero and that any element at which the traces disagree gives a side-two plaquette with different energies. [Axiom and hypothesis checks](https://github.com/or4nge19/Yang--Mills-LLM-experiment/blob/3d3bccd2e1cfcb2c30d0d76e5adc84d31197e3b4/YM4%20Lean/test/WilsonAxioms.lean)

The native comparator checked a fresh solution export against the independent challenge. It matched 6,088 scoped declarations, including 2,628 theorem types, and checked the axiom dependencies of 2,627 challenge helper proofs. It found zero definition holes. The three companion sources also passed kernel replay against the Lean 4.34.1 port with identical source bytes. The machine-readable record gives both pins, the seven 4.33.1 module hashes, the three port module hashes, and the export and comparison hashes. [Verification data](verification.json)

## December 7, 2026 sources

The December 7 sources have fingerprint `cf9eed175cb2fdabc7c242132a61ca3b7d1dd7be0a4007baadf0ac01490b968c` (12,591 files, same encoding as the November 20 record). They add `Formulation/WilsonChangeOfCoordinates.lean` and `Formulation/WilsonCumulants.lean` and change the proof of `Formulation/WilsonQuaternionModel.lean`; the statement of `continuum_matrix_iff_quaternion` is unchanged. Every other Lean source in the November 20 fingerprint is unchanged, including `Challenge.lean` and `Formulation/WilsonDefinitions.lean`. The verifier scripts also match the reference revision.

| Check | Result |
| --- | --- |
| Lean 4.33.1 | `Formulation.WilsonChangeOfCoordinates`, `Formulation.WilsonQuaternionModel`, `Formulation.WilsonModelProof`, `Formulation.WilsonVolume`, `Formulation.WilsonSubsequence`, `Formulation.WilsonCumulants` and `Reconstruction.FixedObservable` compiled and replayed against their imports. |
| Axioms | `law_map`, `centeredMoment_congr`, `continuumLimitFor_congr`, `continuum_matrix_iff_quaternion`, `connected_eq_sum_finpartition`, `connected_four_of_centered`, `schwinger_four_sub_pairings`, `wilson_subsequence` and `su2_fixed_observable_wightman_reconstruction` each depend on exactly `Classical.choice`, `Quot.sound`, `propext`. |
| Native adapter using upstream Comparator APIs | On a fresh solution export from these sources: matched 6,088 scoped declarations, including 2,628 theorem types; checked 2,627 challenge helper proofs for their axiom dependencies; no definition holes. A second run on the same export produced an identical transcript. |

The whole-package scan, Con Leche and Nanoda results below were not rerun for these sources; they apply to the November 20 fingerprint.

The public challenge states `YangMills.wilson_subsequence`. Its proof uses the stronger theorem `YangMills.su2_fixed_observable_continuum_limit`. The results below apply to the November 20, 2026 source fingerprint `3dcd01297c42277f2cf597ad84e6b3913c9e65186cc0277e94d73d77abc2a849`. [Challenge](../Challenge.lean) · [Public proof](../Formulation/WilsonSubsequence.lean) · [Detailed verification record](verification.json)

| Check | Result |
| --- | --- |
| Lean 4.33.1 | The public proof’s local dependency graph contains 12,435 modules. Lean recompiled 64, including both theorem entry points. The other 12,371 matched earlier build artifacts and source hashes. |
| Axioms | Lean reported exactly `Classical.choice`, `Quot.sound`, `propext` for each theorem. The proof environment excludes the challenge and Wightman reconstruction. |
| Con Leche, `--verified` | Accepted all 333,678 grouped declarations in the proof export, including proof values for both continuum theorems. |
| Native adapter using upstream Comparator APIs | Matched 6,088 scoped declarations, including 2,628 theorem types. Checked 2,627 challenge helper proofs for their axiom dependencies. No definition holes. All 13 controls passed. |
| Stock `lake comparator` on exports | Matched the configured public theorem and accepted the solution export with Lean’s default kernel. The CLI ran with sandboxing disabled. |
| Stock sandboxed rebuild | The Windows Lake invocation exited with status 2. Its Bubblewrap sandbox requires Linux namespaces. |

The independent challenge imports only Mathlib and has one intentional placeholder for the theorem being tested. Both Comparator runs target the public statement. The stock CLI used the same solution export with 546 bytes of additional Lean declarations appended. Con Leche also accepted all 333,680 grouped declarations in this longer export. The latest build of all project libraries is recorded under November 18 below. [Comparator instructions](../scripts/comparator/README.md)

## Whole-package scan

The dependency scan covered all 12,588 implementation modules, including optional reconstruction. All 229,207 distinct theorems had proof terms. None depended on the challenge placeholder or on a partial or unsafe declaration. The only axioms reached were `propext`, `Classical.choice` and `Quot.sound`. Lean generated 524 partial recursion helpers for execution. The proof export contained none of them.

Nanoda independently accepted all 342,294 expanded declarations in the same export accepted by Con Leche and stock Comparator. The native Comparator also matched all 6,088 scoped declarations on those exact bytes. [Machine-readable results](verification.json)

## Earlier snapshots

- **November 19, 2026** (`74402798afb1`). Lean compiled all 68 changed or added modules and the three entry modules. The interface check matched 2,069 public declaration types and 662 public definition or opaque bodies across the affected modules.
- **November 18, 2026** (`99eeece7f399`). The full incremental build passed for 12,612 project modules and 21,321 Lake jobs. The native Comparator, Nanoda and Con Leche passed for that snapshot. The detailed record preserves the results and artifact hashes for both earlier snapshots. [Verification data](verification.json)
