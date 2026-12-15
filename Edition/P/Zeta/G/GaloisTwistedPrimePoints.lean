/- Reading edition
Defines the Galois twist of a rational point by an automorphism of L over ℚ, identifies
its prime ideal and residue cardinality, and extracts bounded coset representatives or a
separating element.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.R.ResidueRepresentativesAndFrobenius
public import P.ZeroEstimates.G.GaloisConjugateBasisBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisTwist

def frobeniusRootMatrix (p : Place2 L) (τ : L ≃ₐ[ℚ] L) : Place2 L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem galoisTwist_apply (p : Place2 L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (frobeniusRootMatrix p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem galoisTwist_prime_eq_ker (p : Place2 L) (τ : L ≃ₐ[ℚ] L) :
    (frobeniusRootMatrix p τ).1.kernelIdeal2 = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem card_quotient_twist_eq (p : Place2 L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (frobeniusRootMatrix p τ).1.kernelIdeal2) := by
  have hr : (frobeniusRootMatrix p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [galoisTwist_apply, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (frobeniusRootMatrix p τ).1.ι.range := (congrArg (fun S : Subring (algClosureZMod (frobeniusRootMatrix p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (frobeniusRootMatrix p τ).1.kernelIdeal2) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (frobeniusRootMatrix p τ).1.ι).toEquiv).symm

theorem smul_ne_neg_int (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have hSmulIntCast : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← hSmulIntCast] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem twist_eq_of_ker_eq (p : Place2 L) {τ τ' : L ≃ₐ[ℚ] L}
    (hKernelEq : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← hKernelEq] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem absNorm_twist_le_bound (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (frobeniusRootMatrix E.p τ).1.kernelIdeal2 : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := Quantitative2.LowerBound.absNorm_eq_pow_and_degree_bounds (frobeniusRootMatrix E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ residueDegree2 L (frobeniusRootMatrix E.p τ).1.P (frobeniusRootMatrix E.p τ).1.kernelIdeal2
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem residue_char_le_bound (E : ZeroDensityData2 L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have hOneLeCardD : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 hOneLeCardD
    _ ≤ E.Z := E.pow_le

theorem pow_class_le_bound (E : ZeroDensityData2 L) {k : ℕ} (hk : k ≤ 10) : E.w.supportedSet ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.supportedSet := (BoxEstimates.conjugate_basis_bound E.w.growthBound4 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.scale_le_S

theorem one_le_bound_and_le_scale (E : ZeroDensityData2 L) (hE : E.withinBounds 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.hundred_le, ?_⟩
  simpa using hE.2.1

theorem exists_congruent_house_le_cube {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : IntegralBasisBounds2 b c)
    (hCubeLe11 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (hNeBot4 : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, hRepSpec⟩ := hb.exists_measurable_rep hNeBot4
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hOneLeCardDCast : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 hNeBot4
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hNormRootLeZSq : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact hOneLeCardDCast
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * maxCoordAbs b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.house_le_maxCoordAbs _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (hRepSpec _).trans (mul_le_mul_of_nonneg_left hNormRootLeZSq (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end GaloisTwist

open GaloisTwist

theorem exists_labelled_coset_system : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' hKernelEq => ?_⟩
  have hb := BoxEstimates.conjugate_basis_bound E.w.growthBound4 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, hLiftAux, hneg⟩ := Quantitative2.LowerBound.exists_bounded_residue_reps _ hb (frobeniusRootMatrix E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨hOneLeZ, hZT⟩ := one_le_bound_and_le_scale E hE
  have hOneLeT5 : 1 ≤ E.sc.T := le_trans hOneLeZ hZT
  let updatedLift : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (frobeniusRootMatrix E.p τ).1.ι (updatedLift v) = (frobeniusRootMatrix E.p τ).1.ι (ul v) := by
    intro v
    by_cases hWitness : v = v₁
    · subst hWitness
      simp only [updatedLift, Function.update_self, hv₁, map_one]
    · simp only [updatedLift, Function.update_of_ne hWitness]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have hTwistedLiftInj : Function.Injective (fun v => E.p.1.ι (τ • updatedLift v)) := by
    intro v w hvw
    have h' : (frobeniusRootMatrix E.p τ).1.ι (updatedLift v) = (frobeniusRootMatrix E.p τ).1.ι (updatedLift w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), updatedLift v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases hWitness : v = v₁
    · subst hWitness
      simp only [updatedLift, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [updatedLift, Function.update_of_ne hWitness] at hn
      exact hneg v n hn
  have hCardCLeZ : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact absNorm_twist_le_bound E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, updatedLift, ?_, ?_, ?_, le_trans hCardCLeZ hZT, hTwistedLiftInj, ?_, ?_, ?_, ?_⟩
  · simp only [updatedLift, Function.update_of_ne hc₀, h0]
  · simp only [updatedLift, Function.update_self]
  · rw [card_quotient_twist_eq E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact hTwistedLiftInj (twist_eq_of_ker_eq E.p hKernelEq hvw)
  · exact fun v n hn => smul_ne_neg_int τ (hnn v) n hn
  · exact fun v n hn => smul_ne_neg_int τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
    by_cases hWitness : v = v₁
    · subst hWitness
      simp only [updatedLift, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ hOneLeT5
    · simp only [updatedLift, Function.update_of_ne hWitness]
      calc NumberField.house (ul v : L) ≤ E.w.supportedSet ^ 5 * ((E.p.1.P : ℕ) : ℝ) := hLiftAux v
        _ ≤ E.Z * E.Z := mul_le_mul (pow_class_le_bound E (by norm_num)) (residue_char_le_bound E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem exists_separating_element5 : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' hKernelEq => ?_⟩
  have hb := BoxEstimates.conjugate_basis_bound E.w.growthBound4 1
  obtain ⟨hOneLeZ, hZT⟩ := one_le_bound_and_le_scale E hE
  have hOneLeT5 : 1 ≤ E.sc.T := le_trans hOneLeZ hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (frobeniusRootMatrix E.p σ).1.kernelIdeal2.IsMaximal := fun σ =>
    (ker_isMaximal_and_liesOver_prime ((frobeniusRootMatrix E.p σ).1.P : ℕ) (frobeniusRootMatrix E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (frobeniusRootMatrix E.p σ).1.kernelIdeal2 ≠ ⊥ := by
    intro σ h
    have hmem : (((frobeniusRootMatrix E.p σ).1.P : ℕ) : 𝓞 L) ∈ (frobeniusRootMatrix E.p σ).1.kernelIdeal2 := natCast_mem_ker _
    rw [h, Ideal.mem_bot] at hmem
    exact (frobeniusRootMatrix E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have hEmbeddingPrimesNe : (frobeniusRootMatrix E.p τ).1.kernelIdeal2 ≠ (frobeniusRootMatrix E.p τ').1.kernelIdeal2 := by
    rw [galoisTwist_prime_eq_ker, galoisTwist_prime_eq_ker]; exact hKernelEq
  have htop := (hmax τ).coprime_of_ne (hmax τ') hEmbeddingPrimesNe
  have hOneMemSup : (1 : 𝓞 L) ∈ (frobeniusRootMatrix E.p τ).1.kernelIdeal2 ⊔ (frobeniusRootMatrix E.p τ').1.kernelIdeal2 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 hOneMemSup
  have hIdealMulNeBot : (frobeniusRootMatrix E.p τ).1.kernelIdeal2 * (frobeniusRootMatrix E.p τ').1.kernelIdeal2 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((frobeniusRootMatrix E.p τ).1.kernelIdeal2 * (frobeniusRootMatrix E.p τ').1.kernelIdeal2) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (absNorm_twist_le_bound E τ) (absNorm_twist_le_bound E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := exists_congruent_house_le_cube _ hb (pow_class_le_bound E (by norm_num)) hIdealMulNeBot hN a
  have hProdLeLeftPrime : (frobeniusRootMatrix E.p τ).1.kernelIdeal2 * (frobeniusRootMatrix E.p τ').1.kernelIdeal2 ≤ (frobeniusRootMatrix E.p τ).1.kernelIdeal2 :=
    Ideal.mul_le_inf.trans inf_le_left
  have hProdLeRightPrime : (frobeniusRootMatrix E.p τ).1.kernelIdeal2 * (frobeniusRootMatrix E.p τ').1.kernelIdeal2 ≤ (frobeniusRootMatrix E.p τ').1.kernelIdeal2 :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (frobeniusRootMatrix E.p τ).1.kernelIdeal2 := hProdLeLeftPrime hya
  have hy2 : y - a ∈ (frobeniusRootMatrix E.p τ').1.kernelIdeal2 := hProdLeRightPrime hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have hYMemKer : y ∈ RingHom.ker (frobeniusRootMatrix E.p τ).1.ι := by
      have h := (frobeniusRootMatrix E.p τ).1.kernelIdeal2.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← galoisTwist_apply]
    exact RingHom.mem_ker.1 hYMemKer
  · have hImageBZero : (frobeniusRootMatrix E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (frobeniusRootMatrix E.p τ').1.ι from hb')
    have hImageYEqA : (frobeniusRootMatrix E.p τ').1.ι y = (frobeniusRootMatrix E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (frobeniusRootMatrix E.p τ').1.ι).1 hy2
    have hab' := congrArg (frobeniusRootMatrix E.p τ').1.ι hab
    rw [map_add, hImageBZero, add_zero, map_one] at hab'
    exact (galoisTwist_apply E.p τ' y).symm.trans (hImageYEqA.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ hOneLeT5 (by norm_num)

end ZetaTheory.ZeroDensityData2

end
