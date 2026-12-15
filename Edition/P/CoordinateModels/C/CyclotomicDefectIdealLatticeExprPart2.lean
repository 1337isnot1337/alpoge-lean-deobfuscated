/- Reading edition
Identifies polynomials with coordinate vectors, shows X^(p^m) − 1 lies in the (m+1)-th
power of the ideal (X − 1, p), and derives lattice expressions for related submodules.
-/

module

public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart3
import P.CoordinateModels.D.DoubledBlockLatticeExpressionsPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

private def polynomialLevelEquiv (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem polynomial_level_equiv_X_pow (l : ℕ) : polynomialLevelEquiv p m (Polynomial.X ^ l) = basisVector l := by
  simpa [polynomialLevelEquiv, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem polynomial_level_equiv_X_mul (f : (ZMod (p ^ (m + 1)))[X]) :
    polynomialLevelEquiv p m (Polynomial.X * f) = reindex2 p m (· + 1) (polynomialLevelEquiv p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, polynomial_level_equiv_X_pow, polynomial_level_equiv_X_pow, map_smul, reindex_basisVector]

private def augmentationModPrimeIdeal (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem X_sub_one_mem_E : Polynomial.X - 1 ∈ augmentationModPrimeIdeal p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem prime_mem_augmentation_mod_prime_ideal : (p : (ZMod (p ^ (m + 1)))[X]) ∈ augmentationModPrimeIdeal p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem X_pow_prime_power_sub_one_mem_E_pow : Polynomial.X ^ p ^ m - 1 ∈ augmentationModPrimeIdeal p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 X_sub_one_mem_E).pow_pow_add_one prime_mem_augmentation_mod_prime_ideal m)

omit [Fact p.Prime] in
private theorem eval_one_eq_zero_of_mem_E_pow {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ augmentationModPrimeIdeal p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (augmentationModPrimeIdeal p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [augmentationModPrimeIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem exists_lattice_expr_in_ideal_power (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ augmentationModPrimeIdeal p m ^ n) :
    ∃ G : Condition p m, X.LatticeExpr Nat.cast G ∧ polynomialLevelEquiv p m f ∈ G ∧
      ∀ v ∈ G, (polynomialLevelEquiv p m).symm v ∈ augmentationModPrimeIdeal p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨supportedOn p m (polynomialLevelEquiv p m f).support, TorusOrbits.LatticeExpr.supported_finset _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (augmentationModPrimeIdeal p m) n] at hf
    nth_rw 1 [augmentationModPrimeIdeal] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, hGGen, hGSpan⟩ := ih hy
    obtain ⟨G', hG', hGGenZ, hGSpanZ⟩ := ih hz
    have hSupMem : ∀ u ∈ G ⊔ G', (polynomialLevelEquiv p m).symm u ∈ augmentationModPrimeIdeal p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (hGSpan g hg) (hGSpanZ g' hg')
    have e₁ : ∀ s, polynomialLevelEquiv p m ((Polynomial.X - 1) * s) =
        (reindex2 p m (· + 1) - LinearMap.id : LevelVector p m →ₗ[_] _) (polynomialLevelEquiv p m s) := by
      simp [sub_mul, polynomial_level_equiv_X_mul]
    have e₂ : ∀ s, polynomialLevelEquiv p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] _)
          (polynomialLevelEquiv p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.sup2 hG').exists_power_series_correction, ?_, fun v hWitness => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left hGGen))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right hGGenZ))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hWitness
      rw [pow_succ' (augmentationModPrimeIdeal p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (polynomialLevelEquiv p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul X_sub_one_mem_E (hSupMem u hu)
      · rw [← (polynomialLevelEquiv p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul prime_mem_augmentation_mod_prime_ideal (hSupMem u' hu')

private theorem lattice_expr_prime_power_difference : X.LatticeExpr Nat.cast (toFamily2 (basisVector (p ^ m) - basisVector 0)) := by
  obtain ⟨G, hG, hf, hWitness⟩ := exists_lattice_expr_in_ideal_power X (m + 1) X_pow_prime_power_sub_one_mem_E_pow
  have hSymmMonomial : ∀ l, (polynomialLevelEquiv p m).symm (basisVector l) = Polynomial.X ^ l := fun l =>
    (polynomialLevelEquiv p m).symm_apply_eq.2 (polynomial_level_equiv_X_pow l).symm
  convert hG.cut2 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨hVMem, hVEq⟩ => ?_
  · rwa [map_sub, polynomial_level_equiv_X_pow, ← pow_zero Polynomial.X, polynomial_level_equiv_X_pow] at hf
  · exact sub_mem (basisVector_mem_supportedOn (by simp)) (basisVector_mem_supportedOn (by simp))
  rw [SetLike.mem_coe, supportedOn, Finsupp.supported_eq_span_single, Set.image_pair] at hVEq
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hVEq
  have h0 := eval_one_eq_zero_of_mem_E_pow (hWitness _ hVMem)
  simp only [map_add, map_smul, hSymmMonomial, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem TorusOrbits.single_weight_line_of_coord_eq_one {a : ℕ} {v : LevelVector p m} (h : v a = 1) : X.levelCompatible (Finsupp.single a 1) (toFamily2 v) := by
  refine TorusOrbits.levelCompatible.of_scalar m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
    (Finsupp.lapply (p ^ m)).smulRight (basisVector a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : respectsWeights f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => mem_supportedOn_iff.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (toFamily2 (basisVector (p ^ m) - basisVector 0)).map f = toFamily2 v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((lattice_expr_prime_power_difference X).map hf).base_of_self

end AuxiliaryTheory.CoordinateModels
