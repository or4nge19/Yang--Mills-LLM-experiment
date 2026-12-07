import Formulation.WilsonOSProof
import YangMills.Construction.SummableBoundsOfTheFlow.ExplicitCumulantsOfMeansProof

/-! # Connected Schwinger functions on products of tests

In positive degree the partition sum in the challenge is the usual joint cumulant.
At order four, centering leaves the full moment and the three pairings.
-/

noncomputable section
namespace YangMills.Wilson
open Finset Construction.Cumulants

/-- On a product of tests, the connected function is the sum over Mathlib's
partitions of the test indices. Blocks inherit their increasing index order. -/
theorem connected_eq_sum_finpartition (S : WilsonOS.Family) {n : ℕ} (f : Fin n → Point → ℝ) :
    connected S f = ∑ π : Finpartition (univ : Finset (Fin n)),
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ π.parts, (S B.card (WilsonOS.tensor fun i => f (B.orderEmbOfFin rfl i))).re := by
  classical
  unfold connected
  symm
  apply sum_finpartition_eq_sum_partitionWeight
  · intro P hP
    obtain ⟨hne, hd, hc⟩ := (mem_filter.mp hP).2
    apply exists_finpartition_parts_eq P hne hd
    intro i
    have hi : i ∈ P.biUnion id := hc ▸ mem_univ i
    exact mem_biUnion.mp hi
  · intro π
    exact mem_filter.mpr ⟨mem_univ _, fun _ hB => π.nonempty_of_mem_parts hB,
      fun _ hB _ hC hBC => π.disjoint hB hC hBC, π.biUnion_parts⟩

/-- The fourth connected function on a centered tuple is its Wick pairing defect.
Only the four one-point evaluations on this tuple need vanish. -/
theorem connected_four_of_centered (S : WilsonOS.Family) (f : Fin 4 → Point → ℝ) :
    let m (B : Finset (Fin 4)) := (S B.card (WilsonOS.tensor fun i => f (B.orderEmbOfFin rfl i))).re
    (∀ i, m {i} = 0) →
      connected S f = m {0, 1, 2, 3} - m {0, 1} * m {2, 3} -
        m {0, 2} * m {1, 3} - m {0, 3} * m {1, 2} := by
  intro m h
  rw [connected_eq_sum_finpartition, sum_finpartition_eq_sum_partitionWeight partitionsFinFour
    (fun P hP => exists_finpartition_parts_eq P (partitionsFinFour_isPartition P hP).1
      (partitionsFinFour_isPartition P hP).2.1 (partitionsFinFour_isPartition P hP).2.2)
    parts_mem_partitionsFinFour m, sum_partitionsFinFour_partitionWeight]
  simp [h]

open Construction
open scoped ContDiff

/-- On the centered Schwinger representative supplied by the continuum construction,
the Wick pairing defect is exactly the lattice-limit fourth cumulant. -/
theorem schwinger_four_sub_pairings {C : LimitTheorem.CumulantFamily}
    {T : ConfigSpace.FlatSequence} (hT : SystemsWithFiveBounds.HasSchwingerSequence
      (LimitTheorem.centredOf C) T) (hC : LimitTheorem.HasCumulants (LimitTheorem.centredOf C) C)
    (X : TestSpaces.SepTupleOfCard 4) (hX : ∀ i, ContDiff ℝ ∞ (X.1 i)) :
    let S := WilsonOS.ofFlatSequence T
    let m (B : Finset (Fin 4)) := (S B.card (WilsonOS.tensor fun i => X.1 (B.orderEmbOfFin rfl i))).re
    m {0, 1, 2, 3} - m {0, 1} * m {2, 3} - m {0, 2} * m {1, 3} -
      m {0, 3} * m {1, 2} = C 4 (by decide) X := by
  intro S m
  have one {n : ℕ} (hn : n = 1) (Y : TestSpaces.SepTupleOfCard n)
      (hY : ∀ i, ContDiff ℝ ∞ (Y.1 i)) : S n (WilsonOS.tensor Y.1) = 0 := by
    subst n
    rw [show S = WilsonOS.ofFlatSequence T from rfl, WilsonOS.tensor_evaluation hT Y hY,
      TestSpaces.centredOfCumulants_single, Complex.ofReal_zero]
  have centered (i : Fin 4) : m {i} = 0 :=
    congrArg Complex.re (one (card_singleton i) (TestSpaces.sepRestrict X {i}) (fun j => hX _))
  rw [← connected_four_of_centered S X.1 centered, WilsonOS.connected_value hT X hX, hC]

/-- info: 'YangMills.Wilson.connected_eq_sum_finpartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms connected_eq_sum_finpartition

/-- info: 'YangMills.Wilson.connected_four_of_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms connected_four_of_centered

/-- info: 'YangMills.Wilson.schwinger_four_sub_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms schwinger_four_sub_pairings

end YangMills.Wilson
end
