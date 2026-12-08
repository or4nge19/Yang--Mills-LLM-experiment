**Disclaimer** *This repository contains code written largely by LLM.* Except for this disclaimer and the next paragraph, this README was written by Codex.

This repository contains LEAN code containing a construction of "the" Yang--Mills_4 QFT (with gauge group SU(2)), including a verification of the Osterwalder-Schrader axioms and asymptotic freedom. This repository only verifies the OS axioms for the simplest observable field, the renormalized Lagrangian density. See [https://github.com/yang-mills-group/OpenAI-YM-20261028] for OAI's repository. The construction here was carried out independently of OAI's, along the lines of the informal manuscript posted in our repository previously (following Balaban's approach closely). 

The LEAN deviates from the informal manuscript in some places, but should be almost the same. The theorem statement is in Challenge.LEAN. It is a few hundred lines and only imports Mathlib. It contains a full description of the construction, using a simple normalization prescription for the coupling constant. 

We have more LEAN containing uniqueness in the UV and all possible gauge groups, and we are working on various extensions, in particular the continuum limit for other observables (which we should get shortly). We will post LEAN for a strengthened theorem soon.

[E: The code has been checked using several different implementations of the Lean kernel. The Challenge.LEAN statement was translated into LEAN from an informal statement I wrote. This is my first time using these tools, so hopefully I've used them right!]

# The four-dimensional SU(2) Wilson continuum limit and the Osterwalder–Schrader axioms

At each sufficiently fine lattice spacing, choose the least positive bare coupling that gives a prescribed two-point correlation on a reference torus. At those couplings, the centered Wilson plaquette energy has a nontrivial subsequential continuum limit on four-dimensional Euclidean space. Its moments are averages of components satisfying the full Osterwalder–Schrader axioms, including spatial clustering. [Informal theorem and axioms (PDF)](doc/Theorem.pdf) · [Mathlib-only statement](Challenge.lean#L235) · [Lean proof](Formulation/WilsonSubsequence.lean#L14)

## The theorem

For each sufficiently large odd blocking factor $L$, the theorem supplies a reference torus of side $2L^M$ and an interval $0<g_0<\delta$ of physical couplings. Use the fixed smooth radial bump $\chi$ supported in the ball of radius $1/8$ and its translate $\chi_0(x)=\chi(x-3e_1)$. Write $\Phi(f)$ for the centered plaquette energy smeared against $f$. One cutoff threshold works for every $0<g_0<\delta$. At each finer cutoff $K$, the bare coupling $g_K$ is the smallest positive solution of

$$
\mathbb E_{g_K}[\Phi(\chi)\Phi(\chi_0)]
=\frac{9g_0^4}{\pi^4}\int_{\mathbb R^4}\int_{\mathbb R^4}
\frac{\chi(x)\chi_0(y)}{|x-y|^8}\,dy\,dx .
$$

At fixed cutoff on the reference torus, the left-hand side is the covariance of the two uncentered smeared energies under the Wilson probability measure at $\beta=g_K^{-2}$. As a function of $\beta$, this covariance is continuous and tends to zero as $\beta\to+\infty$. [Finite-cutoff covariance](Formulation/ReferenceCorrelations.lean) · [Identification with the calibrated observable](Formulation/WilsonModelProof.lean)

One increasing subsequence of cutoffs $K_j$ gives all of the following conclusions. [Theorem statement](Challenge.lean#L235)

- **Infinite-volume continuum limit.** At each spacing $a_j=L^{-K_j}$ the torus grows along a selected sequence of sides $\ell_{j,t}\to\infty$. Sending $a_j$ to zero then gives the same centered moments as a single diagonal sequence of growing tori. These choices work at every order for all smooth, compactly supported tests with pairwise disjoint supports.
- **Asymptotic freedom.** The selected couplings obey $g_{K_j}^2\log(1/a_j)\to 3\pi^2/11$.
- **Nontriviality.** Some separated smooth pair has strictly positive covariance. On some separated smooth quadruple the fourth moment strictly exceeds the sum of its three pairwise covariance products. This difference is the fourth cumulant obtained in the lattice limit. [Centered fourth cumulant](Formulation/WilsonCumulants.lean#L37) · [Lattice-limit fourth-moment identity](Formulation/WilsonCumulants.lean#L54)
- **Osterwalder–Schrader axioms.** The limiting distributions act on Schwartz tests flat at collisions. They are normalized, continuous and complex linear, satisfy a factorial growth bound, are Euclidean and permutation invariant, and obey reflection reality and positivity. On separated tensors their values are integrals of component Schwinger distributions against a probability measure. Every component satisfies these axioms and spatial clustering. For almost every component there is a separated smooth quadruple with nonzero fourth cumulant. [Axioms](Challenge.lean#L170) · [Component decomposition](Challenge.lean#L216)

The construction identifies the inner limits as moments of infinite-volume lattice states and gives convergence of connected correlations on separated $C^1$ tests. The separate reconstruction theorem chooses a cutoff sequence and a continuum limit whose canonical components each admit a local Hermitian scalar field. Each field's joint energy–momentum spectrum lies in the closed forward cone, and its translation-invariant vectors form the vacuum line. [Euclidean construction](Formulation/FixedObservableContinuum.lean) · [Optional reconstruction](Reconstruction/FixedObservable.lean)

The manuscript’s Theorem 0 assumes uniform renormalization and short-distance estimates. Its continuum and component theorems also address first-passage tuning, short-distance two- and four-point bounds, a quantitative cluster rate, uniqueness of the decomposition, and the zero-energy space. The public Lean theorem proves the calibrated subsequential limit of one observable and the component axioms above, with the Wilson law as input. [Theorem 0](../YM4/YM4_1400.tex#L156) · [Continuum correlations](../YM4/YM4_1400.tex#L1748) · [Canonical components](../YM4/YM4_1400.tex#L1884)

## Repository layout

| Path | Contents |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Self-contained statement importing only Mathlib. The one `sorry` marks the challenge for Comparator. |
| [Formulation/WilsonSubsequence.lean](Formulation/WilsonSubsequence.lean#L14) | Proof of the SU(2) theorem. The public declaration `YangMills.wilson_subsequence` applies this proof. [Public theorem](Formulation/WilsonSubsequence.lean#L70) |
| [Formulation/](Formulation/) | Fixed-observable coupling, infinite-volume limits, and proof of the public statement. |
| [YangMills/](YangMills/) | Lattice construction, renormalization estimates, Euclidean symmetries, and component decomposition. |
| [Reconstruction/](Reconstruction/) | Optional scalar Wightman reconstruction, with the earlier combined theorems in [Legacy.lean](Reconstruction/Legacy.lean). |
| [doc/](doc/) | Informal theorem in [PDF](doc/Theorem.pdf) and [LaTeX](doc/Theorem.tex), plus the [verification record](doc/verification.md). |
| [comparator.json](comparator.json) and [scripts/comparator/](scripts/comparator/) | Public theorem target, permitted axioms, and tools for reproducing the native comparison. |

## Changing the gauge group

The challenge selects its model with `abbrev selectedGauge := specialUnitary 2`. Changing `2` to `3` gives the SU(3) statement using Mathlib’s matrix group. For SU($N$) in the defining representation, the reference coefficient is $3(N^2-1)$ and the asymptotic limit is $12\pi^2/(11N^2)$. For a different closed matrix subgroup, the caller supplies the real Lie algebra dimension and adjoint Casimir as data. The supplied proof establishes the SU(2) instance. Its passage from unit quaternions to matrices is a case of a general coordinate-change theorem. A trace-preserving continuous group isomorphism carries the full finite-volume Wilson law to its counterpart at every coupling. Matching the Lie dimension and adjoint Casimir then identifies the two calibrated continuum statements. [Wilson measure](Formulation/WilsonChangeOfCoordinates.lean#L30) · [Calibrated continuum statement](Formulation/WilsonChangeOfCoordinates.lean#L78) · [Quaternion specialization](Formulation/WilsonQuaternionModel.lean) · [Gauge selector](Challenge.lean#L77) · [Matrix subgroup constructor](Challenge.lean#L55) · [Solution-side definitions](Formulation/WilsonDefinitions.lean#L77)

## Build and verification

The project pins Lean 4.33.1 and its Mathlib revision. From the Git root run

```sh
cd "YM4 Lean"
lake exe cache get
lake build
```

This builds the Euclidean theorem and its independent challenge. Run `lake build Reconstruction` for the optional scalar-field reconstruction. To check every library explicitly, run

```sh
lake build YangMills Formulation Challenge Reconstruction
```

With the dependencies built, the public theorem, the fourth-moment identity, and the component reconstruction can be checked directly with

```sh
lake build +Formulation.WilsonSubsequence:olean +Formulation.WilsonCumulants:olean \
  +Reconstruction.FixedObservable:olean
```

The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. The verification record identifies the exact sources and proof exports covered by each check. [Verification record](doc/verification.md) · [Comparator instructions](scripts/comparator/README.md)


