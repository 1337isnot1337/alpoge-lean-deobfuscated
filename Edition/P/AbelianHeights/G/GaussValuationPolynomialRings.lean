/- Reading edition
Defines the subring of polynomials with w-integral coefficients and proves membership,
nonvanishing and a Gauss lemma for primitive polynomials evaluated at independent
generators, giving integral monic relations.
-/

module
public import P.AbelianHeights.D.DerivationChartComponentStatements
public import P.AbelianHeights.D.DerivationDenominatorScaling
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled.boundedDerivationChartExists

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

def integralCoeffPolys (w : HeightOneSpectrum (𝓞 L)) (g : ℕ) :
    Subring (MvPolynomial (Fin g) L) where
  carrier := {P | ∀ d, w.valuation L (P.coeff d) ≤ 1}
  mul_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_mul]
    refine Valuation.map_sum_le _ fun x _ => ?_
    rw [map_mul]; exact mul_le_one' (ha _) (hb _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (ha d) (hb d))
  zero_mem' d := by simp
  neg_mem' {a} ha d := by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact ha d

theorem mem_integralCoeffPolys_iff (w : HeightOneSpectrum (𝓞 L)) {P : MvPolynomial (Fin g) L} :
    P ∈ integralCoeffPolys w g ↔ ∀ d, w.valuation L (P.coeff d) ≤ 1 := Iff.rfl

section Spread

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {m : ℕ} (s : K) (b : Fin m → K)

theorem algebraMap_mem_closure {c : L} (hc : w.valuation L c ≤ 1) :
    algebraMap L K c ∈ chartRing4 w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))

theorem generator_mem_closure2 (i : Fin g) : u i ∈ chartRing4 w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem inv_denom_mem_closure : s⁻¹ ∈ chartRing4 w u s b :=
  Subring.subset_closure (Or.inl (Or.inr rfl))

theorem extra_mem_closure (k : Fin m) : b k ∈ chartRing4 w u s b :=
  Subring.subset_closure (Or.inr ⟨k, rfl⟩)

theorem aeval_mem_closure2 {P : MvPolynomial (Fin g) L} (hP : P ∈ integralCoeffPolys w g) :
    MvPolynomial.aeval u P ∈ chartRing4 w u s b :=
  aeval_mem_of_integral_coeffs w u _ (fun _ hc => algebraMap_mem_closure w u s b hc)
    (generator_mem_closure2 w u s b) P hP

theorem inv_aeval_mem_closure_of_mul (S T : MvPolynomial (Fin g) L) (hT : T ∈ integralCoeffPolys w g)
    (hSizeNonneg2 : MvPolynomial.aeval u T ≠ 0) :
    (MvPolynomial.aeval u S)⁻¹ ∈ chartRing4 w u (MvPolynomial.aeval u (S * T)) b := by
  have e : (MvPolynomial.aeval u S)⁻¹ =
      (MvPolynomial.aeval u (S * T))⁻¹ * MvPolynomial.aeval u T := by
    rw [map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hSizeNonneg2, mul_one]
  rw [e]
  exact mul_mem (inv_denom_mem_closure w u _ b) (aeval_mem_closure2 w u _ b hT)

end Spread

section Fraction

def IsFractionOf (A : Subring K) (x : K) : Prop := ∃ r ∈ A, ∃ s ∈ A, s ≠ 0 ∧ x * s = r

variable {A : Subring K}

theorem IsFractionOf.of_mem3 {x : K} (hx : x ∈ A) : IsFractionOf A x :=
  ⟨x, hx, 1, one_mem _, one_ne_zero, mul_one x⟩

theorem IsFractionOf.add {x y : K} (hx : IsFractionOf A x) (hy : IsFractionOf A y) :
    IsFractionOf A (x + y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hsNe4, hBoundE2⟩ := hy
  refine ⟨r * s' + r' * s, add_mem (mul_mem hr hs') (mul_mem hr' hs), s * s', mul_mem hs hs',
    mul_ne_zero hs0 hsNe4, ?_⟩
  rw [← hxs, ← hBoundE2]; ring

theorem IsFractionOf.mul {x y : K} (hx : IsFractionOf A x) (hy : IsFractionOf A y) :
    IsFractionOf A (x * y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hsNe4, hBoundE2⟩ := hy
  refine ⟨r * r', mul_mem hr hr', s * s', mul_mem hs hs', mul_ne_zero hs0 hsNe4, ?_⟩
  rw [← hxs, ← hBoundE2]; ring

theorem IsFractionOf.inv2 {x : K} (hx : IsFractionOf A x) : IsFractionOf A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]; exact IsFractionOf.of_mem3 (zero_mem _)
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  have hr0 : r ≠ 0 := by rw [← hxs]; exact mul_ne_zero hx0 hs0
  refine ⟨s, hs, r, hr, hr0, ?_⟩
  rw [← hxs]; field_simp

theorem IsFractionOf.sum2 {ι : Type} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, IsFractionOf A (f i)) :
    IsFractionOf A (∑ i ∈ t, f i) :=
  Finset.sum_induction f (IsFractionOf A) (fun _ _ => IsFractionOf.add)
    (IsFractionOf.of_mem3 (zero_mem _)) hf

end Fraction

section Primitive

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (O : ValuationSubring K)

theorem aeval_ne_zero_of_primitive (hu : AlgebraicIndependent L u) {P : MvPolynomial (Fin g) L}
    (hP1 : ∃ d, w.valuation L (P.coeff d) = 1) : MvPolynomial.aeval u P ≠ 0 := by
  intro h
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.mp hu (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := hP1
  simp [hP0] at hd

theorem primitive_of_inv_aeval_mem (hO : integralAtPlace w u O)
    (hIntegralIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) {P : MvPolynomial (Fin g) L}
    (hP : P ∈ integralCoeffPolys w g) (hP0 : MvPolynomial.aeval u P ≠ 0)
    (hinv : (MvPolynomial.aeval u P)⁻¹ ∈ O) : ∃ d, w.valuation L (P.coeff d) = 1 := by
  by_contra hNonzero
  push_neg at hNonzero
  have hQ : MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) ∈ O := by
    rw [hO]; intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, hπ]
    have hle := le_exp_neg_one_of_lt_one (lt_of_le_of_ne (hP d) (hNonzero d))
    calc (WithZero.exp (-1 : ℤ))⁻¹ * w.valuation L (P.coeff d)
        ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := mul_le_mul_right hle _
      _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  have hmem : (algebraMap L K π)⁻¹ ∈ O := by
    have e : (algebraMap L K π)⁻¹ = MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) *
        (MvPolynomial.aeval u P)⁻¹ := by
      rw [map_mul, MvPolynomial.aeval_C, map_inv₀, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [e]; exact mul_mem hQ hinv
  rw [← map_inv₀, hIntegralIff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem primitive_mul_of_primitive (hO : integralAtPlace w u O)
    (hIntegralIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {P Q : MvPolynomial (Fin g) L}
    (hP : P ∈ integralCoeffPolys w g) (hP1 : ∃ d, w.valuation L (P.coeff d) = 1)
    (hQ : Q ∈ integralCoeffPolys w g) (hQPrimitive : ∃ d, w.valuation L (Q.coeff d) = 1) :
    ∃ d, w.valuation L ((P * Q).coeff d) = 1 := by
  have hPiNe : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hPiLt : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine primitive_of_inv_aeval_mem w u O hO hIntegralIff hπ (mul_mem hP hQ) ?_ ?_
  · rw [map_mul]
    exact mul_ne_zero (aeval_ne_zero_of_primitive w u hu hP1) (aeval_ne_zero_of_primitive w u hu hQPrimitive)
  · rw [map_mul, mul_inv]
    exact mul_mem (inv_aeval_primitive_mem u w π O hO hPiNe hPiLt hrank P hP hP1)
      (inv_aeval_primitive_mem u w π O hO hPiNe hPiLt hrank Q hQ hQPrimitive)

theorem primitive_prod (hO : integralAtPlace w u O)
    (hIntegralIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin g) L)
    (hf : ∀ i ∈ t, f i ∈ integralCoeffPolys w g ∧ ∃ d, w.valuation L ((f i).coeff d) = 1) :
    (∏ i ∈ t, f i) ∈ integralCoeffPolys w g ∧
      ∃ d, w.valuation L ((∏ i ∈ t, f i).coeff d) = 1 :=
  Finset.prod_induction f
    (fun P => P ∈ integralCoeffPolys w g ∧ ∃ d, w.valuation L (P.coeff d) = 1)
    (fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      primitive_mul_of_primitive w u O hO hIntegralIff hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩)
    ⟨one_mem _, ⟨0, by simp⟩⟩ hf

theorem exists_primitive_denominator2 (hO : integralAtPlace w u O) (hu : AlgebraicIndependent L u)
    {y : K} (hy : y ∈ IntermediateField.adjoin L (Set.range u)) (hyO : y ∈ O) :
    ∃ S p : MvPolynomial (Fin g) L, S ∈ integralCoeffPolys w g ∧
      (∃ d, w.valuation L (S.coeff d) = 1) ∧ p ∈ integralCoeffPolys w g ∧
      y * MvPolynomial.aeval u S = MvPolynomial.aeval u p := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) L) a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hAevalNe : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  obtain ⟨c, s₀, hc, rfl, hs₀, hs₁⟩ := exists_primitive_factorization3 w s hs0
  have hCMapNe : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [map_mul, MvPolynomial.aeval_C] at hAevalNe hy'
  have hS0Ne : MvPolynomial.aeval u s₀ ≠ 0 := right_ne_zero_of_mul hAevalNe
  have he : y * MvPolynomial.aeval u s₀ = MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) := by
    rw [hy', map_mul, MvPolynomial.aeval_C, map_inv₀]; field_simp
  refine ⟨s₀, _, hs₀, hs₁, ?_, he⟩
  have hmem : MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) ∈ O := by
    rw [← he]; exact mul_mem hyO ((hO s₀).2 hs₀)
  exact (hO _).1 hmem

theorem exists_integral_monic_relation (hO : integralAtPlace w u O)
    (hIntegralIff : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) (f : Polynomial K) (hf : f.Monic)
    (hfc : ∀ i, f.coeff i ∈ IntermediateField.adjoin L (Set.range u) ∧ f.coeff i ∈ O) {x : K}
    (hx : f.eval x = 0) :
    ∃ (S : MvPolynomial (Fin g) L) (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ integralCoeffPolys w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧
      P.Monic ∧ (∀ i, P.coeff i ∈ integralCoeffPolys w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * x) = 0 := by
  classical
  set n := f.natDegree
  choose s p hs hs1 hp he using fun i : Fin n =>
    exists_primitive_denominator2 w u O hO hu (hfc i).1 (hfc i).2
  obtain ⟨hS, hS1⟩ := primitive_prod w u O hO hIntegralIff hπ hrank hu Finset.univ s
    (fun i _ => ⟨hs i, hs1 i⟩)
  let Q : Fin n → MvPolynomial (Fin g) L :=
    fun i => p i * (∏ j ∈ Finset.univ.erase i, s j) * (∏ j, s j) ^ (n - i - 1)
  have hQ : ∀ i, Q i ∈ integralCoeffPolys w g := fun i =>
    mul_mem (mul_mem (hp i) (prod_mem fun j _ => hs j)) (pow_mem hS _)
  have hQe : ∀ i : Fin n,
      MvPolynomial.aeval u (Q i) = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
    intro i
    have hi := i.2
    have hni : n - (i : ℕ) = (n - i - 1) + 1 := by omega
    have hProdSplit : MvPolynomial.aeval u (∏ j, s j) =
        MvPolynomial.aeval u (s i) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j) := by
      rw [map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval u (s j))
        (Finset.mem_univ i)).symm
    calc MvPolynomial.aeval u (Q i)
        = MvPolynomial.aeval u (p i) * (∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by
          simp only [Q, map_mul, map_pow, map_prod]
      _ = f.coeff i * (MvPolynomial.aeval u (s i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by rw [← he i]; ring
      _ = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
          rw [← hProdSplit]; conv_rhs => rw [hni, pow_succ]
          ring
  let T := integralCoeffPolys w g
  let P₁ : Polynomial T :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨Q i, hQ i⟩ : T) * Polynomial.X ^ (i : ℕ)
  have hP₁ : P₁.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  refine ⟨∏ j, s j, P₁.map T.subtype, hS, hS1, hP₁.map _, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (P₁.coeff i).2
  have hfx : f.eval x = x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, add_comm,
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i)]
  rw [Polynomial.map_map, Polynomial.eval_map]
  simp only [P₁, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hc : ∀ i : Fin n, ((MvPolynomial.aeval u).toRingHom.comp T.subtype) ⟨Q i, hQ i⟩ =
      MvPolynomial.aeval u (Q i) := fun i => rfl
  simp only [hc, hQe]
  generalize MvPolynomial.aeval u (∏ j, s j) = σ
  calc (σ * x) ^ n + ∑ i : Fin n, f.coeff i * σ ^ (n - i) * (σ * x) ^ (i : ℕ)
      = σ ^ n * (x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum, mul_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : σ ^ n = σ ^ (n - i) * σ ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel i.2.le]
        rw [h, mul_pow]; ring
    _ = 0 := by rw [← hfx, hx, mul_zero]

end Primitive

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled.boundedDerivationChartExists
