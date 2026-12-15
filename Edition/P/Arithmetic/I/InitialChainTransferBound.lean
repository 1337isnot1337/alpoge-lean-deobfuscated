/- Reading edition
Proves equivariance and a scaled partition bound for the transfer sum, then establishes
the chain translation estimate with zero error.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.C.ControlledApproximationOfWeightedDigitSums

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace InitialChainTransfer
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem chainIndex (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) (i : Fin n) :
    EquivariantPolarFamily (fun A : SampleDomain → ZMod (p ^ n) => lowerScaleNN η l • (L.G (n - i)).up n A) ∧
      Le (fun A : SampleDomain → ZMod (p ^ n) => lowerScaleNN η l • (L.G (n - i)).up n A) fun A => lowerScaleNN η l • partitionValue W A := by
  obtain ⟨symmetric2, -, le, -⟩ := Good.up_properties h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, symmetric2.eqv g E hE], fun E hE => (symmetric2.outputNode E hE).smul _⟩, le.smul _⟩

theorem transfer_eqv (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) : Eqv (translatedCopiesValue L n) := fun g E hE => by
  rw [translatedCopiesValue, translatedCopiesValue, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => (chainIndex h L i).1.eqv g _ (((nondegenerate_family_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem translated_copies_linear_upper (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) : Le (translatedCopiesValue L n) fun E => lowerScaleNN η l • partitionValue W E :=
    fun E E' hE => by
  have input_bound_double_exp : Uniform2 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    Locality.nondegenerate_comp_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := (nondegenerate_family_iff (E := fun i ω => (E ω i, E' ω i))).1 input_bound_double_exp
  have one := fun i => nondegenerate_pair_iff.1 (exists_uniform_multiplier_of_lifts i)
  have maskedPushforward := fun i => TowerApproximation.shift (one i).1 (one i).2.2 (TowerApproximation.factors_through_self (fun ω => E' ω i))
  beta_reduce
  rw [partitionElement_eq_boxSum (W := W) (e := fun i ω => E' ω i) (nondegenerate_pair_iff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : SampleDomain → Fin n → ZMod (p ^ n), (∀ i, Uniform2 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      determinedBy (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      translatedCopiesValue L n A ⊞₂ lowerScaleNN η l • coneSum Finset.univ (fun i => partitionValue W fun ω => E' ω i) =
        coneSum Finset.univ fun i : Fin n => lowerScaleNN η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ lowerScaleNN η l • partitionValue W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (chainIndex h L i).1.eqv.perm_apply_eq_of_fixes_torsion (hA i).1
    have hV := fun i => partitionElement_fixedByStabilizer (W := W) (one i).2.1.1
    refine box_sum_add_smul_box_sum ind (fun i => ⟨(chainIndex h L i).1.outputNode _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨polar_partitionElement (one i).2.1.1, (hV i).mono (TowerApproximation.snd_factors_through_pair _ _)⟩) (fun i => ?_) _
    exact (invariantPart_and_polar_box_of_indep (hA i).2.1 ((chainIndex h L i).1.outputNode _ (hA i).1) (hx i) (hV i)).2 (polar_partitionElement (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(maskedPushforward i).1, (maskedPushforward i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, TowerApproximation.fst_factors_through_pair _ _⟩]
  exact finsetBoxSum_congr fun i _ => shift_eq_of_le_partition (chainIndex h L i).1.eqv (chainIndex h L i).2 (one i).1 (one i).2.2 id

end InitialChainTransfer

theorem initialize_box : InitialChainTransfer := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : determinedBy (fun ω (i : Fin n) => ch.X i ω) (restrictTo I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact shift_eq_of_le_partition (InitialChainTransfer.transfer_eqv h L) (InitialChainTransfer.translated_copies_linear_upper h L) hE (hind.mono (TowerApproximation.factors_through_self E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end ArithmeticCore.E.PreliminaryApproximation
