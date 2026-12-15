import RationalAbc.LocalEstimate.ParityLift
import RationalAbc.LocalEstimate.BasisOrbits
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.SModEq.Pow

/-!
# Normalized lines from the ideal (X − 1, p)

Archive P.M28054. Identify the module of coefficient vectors with the
polynomial ring over ℤ/p^(m+1)ℤ. A shift multiplies by X. Growth in
P.M01067 takes the sum of the images under X − 1 and p. This moves the
submodule one power deeper in I = (X − 1, p). The induction constructs a
finitely generated regular submodule around one chosen element of Iⁿ.

Now use the element X^(p^m) − 1. Every polynomial in I^(m+1)
vanishes at 1, so retaining just coordinates 0 and p^m cuts out precisely
the line spanned by e_(p^m) − e₀ in that submodule. Divide its weight by p^m
and map that difference to a vector with a specified coordinate equal to 1.

The argument keeps the level-zero estimate of P.M39982:66 explicit.
The final corollary reduces it to the binomial input of ParityLift.
-/

noncomputable section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule
variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops)
    (seed : X.RegularAt (Finsupp.single 0 1) (twoLevelSpan 0 0 1 (-1)))

private def monomialCoordinates (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] BlockVector p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem monomialCoordinates_X_pow (l : ℕ) : monomialCoordinates p m (Polynomial.X ^ l) = basisVector l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem monomialCoordinates_mul_X (f : (ZMod (p ^ (m + 1)))[X]) :
    monomialCoordinates p m (Polynomial.X * f) = reindexCoordinates p m (· + 1) (monomialCoordinates p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, monomialCoordinates_X_pow, reindexCoordinates_basis]

private def shiftIdeal (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem shift_mem : Polynomial.X - 1 ∈ shiftIdeal p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem prime_mem : (p : (ZMod (p ^ (m + 1)))[X]) ∈ shiftIdeal p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem power_shift_mem : Polynomial.X ^ p ^ m - 1 ∈ shiftIdeal p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one prime_mem (SModEq.sub_mem.2 shift_mem) m)

omit [Fact p.Prime] in
private theorem eval_one_zero {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ shiftIdeal p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (shiftIdeal p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [shiftIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

include seed in
private theorem regular_in_ideal_power (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ shiftIdeal p m ^ n) :
    ∃ G : BlockSubmodule p m, X.RegularWeight Nat.cast G ∧ monomialCoordinates p m f ∈ G ∧ ∀ v ∈ G, (monomialCoordinates p m).symm v ∈ shiftIdeal p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .finite_support (monomialCoordinates p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (reindexCoordinates p m (· + 1) - LinearMap.id : BlockVector p m →ₗ[_] _) (monomialCoordinates p m g) =
        monomialCoordinates p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, monomialCoordinates_mul_X]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (monomialCoordinates p m g) =
        monomialCoordinates p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (shiftIdeal p m)] at hf
    conv at hf => enter [1, 1]; rw [shiftIdeal, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, hyMem, hySub⟩ := ih hy
    obtain ⟨G', hG', hzMem, hzSub⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (monomialCoordinates p m).symm v ∈ shiftIdeal p m ^ n := fun v hv => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hv
      exact map_add (monomialCoordinates p m).symm u u' ▸ add_mem (hySub u hu) (hzSub u' hu')
    refine ⟨_, (hG.sup hG').grow seed, ?_, fun v hv => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left hyMem, rfl⟩ ⟨_, Submodule.mem_sup_right hzMem, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
      rw [← (monomialCoordinates p m).apply_symm_apply u, ← (monomialCoordinates p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (shiftIdeal p m)]
      exact add_mem (Ideal.mul_mem_mul shift_mem (sub u hu)) (Ideal.mul_mem_mul prime_mem (sub u' hu'))

include seed in
private theorem regular_difference : X.RegularWeight Nat.cast (vectorSpan (basisVector (p ^ m) - basisVector 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (monomialCoordinates p m).symm (basisVector 0) = 1 := by rw [← monomialCoordinates_X_pow, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (monomialCoordinates p m).symm (basisVector (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← monomialCoordinates_X_pow, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := regular_in_ideal_power X seed (m + 1) power_shift_mem
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.inter_coordinateSupport {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (basisVector_mem_support (by simp)) (basisVector_mem_support (by simp))⟩) fun v hv => ?_
  obtain ⟨hv, hs⟩ := hv
  rw [coordinateSupport, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_one_zero (sub _ hv)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

include seed in
theorem WeightedFrame.regular_normalized_line {a : ℕ} {v : BlockVector p m} (h : v a = 1) : X.RegularAt (Finsupp.single a 1) (vectorSpan v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.RegularAt (Finsupp.single (p ^ m) 1) (vectorSpan (basisVector (p ^ m) - basisVector 0)) := by
    refine .of_prime_pow m ((regular_difference X seed).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact basisVector_mem_support (by simp)
    · exact basisVector_mem_support (by simp [hq.symm])
  let f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m :=
    (Finsupp.lapply (p ^ m)).smulRight (basisVector a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have apply_f : ∀ u, f u = u (p ^ m) • basisVector a - u 0 • v.erase a := fun _ => rfl
  have hf : PreservesWeights f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [apply_f]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using basisVector_mem_support (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine mem_coordinateSupport.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra hne
        exact hl' (by simp [hl, hne])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (basisVector (p ^ m) - basisVector 0) = v := by
    rw [apply_f]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((RegularWeight.of_regularAt (Submodule.fg_span_singleton _) h₁).map hf).regularAt
  rwa [Submodule.map_span, Set.image_singleton, e] at key

/-- Feed the two-coordinate estimate into the input to the basis-word argument. -/
theorem WeightedFrame.normalizedLines_of_binomial (input : X.AxisBinomial) : X.NormalizedLines :=
  fun h => X.regular_normalized_line (X.regular_axis_of_binomial input isUnit_one.neg) h

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
