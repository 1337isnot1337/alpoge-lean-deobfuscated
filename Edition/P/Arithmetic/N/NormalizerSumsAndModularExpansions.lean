/- Reading edition
Combines conjugation of Cartan normalizer representatives, integrality of Weil
coefficients, and power series identities to control modular expansions of weighted tensor
sums.
-/

module
public import P.Arithmetic.T.ThetaLeadingCoefficientUnitCriteria
public import P.Consequences.M.ModularValueBoundsViaSymmetricTranslates
public import P.Arithmetic.A.AnisotropicSl2SumNonvanishing
public import P.Consequences.H.HeightAndPrimeBoundsFromRadicalAlternative

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace NormalizerModularFormConstruction

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem tensor_action_mul2 (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    tensorAction ρ (g * h) φ = tensorAction ρ g (tensorAction ρ h φ) := by
  funext x
  simp only [tensorAction, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem tensor_action_one2 (φ : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ 1 φ = φ := by
  funext x
  simp only [tensorAction, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem tensor_action_sum2 {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : tensorAction ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, tensorAction ρ g (φ i) := by
  funext x
  simp only [tensorAction, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem tensor_action_mul_const (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    tensorAction ρ g (fun y => φ y * c) = fun x => tensorAction ρ g φ x * c := by
  funext x
  simp only [tensorAction, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def weightedTensorFunctional (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * sumOverRepresentatives ρ R (tensorAction ρ h φ) x
  map_add' φ ψ := by
    simp only [sumOverRepresentatives, tensorAction, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [sumOverRepresentatives, tensorAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def weightedTensorCoeff (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  weightedTensorFunctional ρ l R h fun w => if z = w then 1 else 0

theorem weighted_tensor_functional_eq_sum (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : weightedTensorFunctional ρ l R h φ = ∑ z, weightedTensorCoeff ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (weightedTensorFunctional ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem weighted_tensor_coeff_mem (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    weightedTensorCoeff ρ l R h z ∈ A := by
  simp only [weightedTensorCoeff, weightedTensorFunctional, LinearMap.coe_mk, AddHom.coe_mk, sumOverRepresentatives, tensorAction,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def conjugateMatrix (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem val_mul_inv_val (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem conjugate_matrix_inv (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    conjugateMatrix (conjugateMatrix J h) h⁻¹ = J := by
  simp only [conjugateMatrix, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [val_mul_inv_val, Matrix.one_mul, Matrix.mul_one]

theorem conjugate_mem_cartan_normalizer {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ cartanNormalizer J) :
    h⁻¹ * g * h ∈ cartanNormalizer (conjugateMatrix J h) := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have hConjMulLeft : (h⁻¹ * g * h).1 * conjugateMatrix J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [val_mul_inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hConjMulRight : conjugateMatrix J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [val_mul_inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [hConjMulLeft, hConjMulRight, hg])
  · exact Or.inr (by rw [hConjMulLeft, hConjMulRight, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem neg_mem_cartan_normalizer2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) : -g ∈ cartanNormalizer J := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem sign_transversal_conjugate {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : IsNormalizerSignTransversal J R) (h : SL(2, ZMod p)) :
    IsNormalizerSignTransversal (conjugateMatrix J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact conjugate_mem_cartan_normalizer h (hR.1 hg)
  · have hc := conjugate_mem_cartan_normalizer h⁻¹ hg'
    rw [conjugate_matrix_inv, inv_inv] at hc
    rcases hR.2.1 _ hc with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, by group⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨_, h1, ?_⟩)
      simp only [mul_neg, neg_mul, neg_inj]
      group
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨g₂, hg₂, e⟩ := Finset.mem_image.1 hneg
    have : g₂ = -g := by
      have e' := congrArg (fun x => h * x * h⁻¹) e
      simp only [mul_neg, neg_mul] at e'
      simpa [mul_assoc] using e'
    exact hR.2.2 g hg (this ▸ hg₂)

theorem anisotropic_traceless_conjugate {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) (h : SL(2, ZMod p)) :
    IsAnisotropicTraceless (conjugateMatrix J h) := by
  have ht : (conjugateMatrix J h).trace = J.trace := by
    rw [conjugateMatrix, Matrix.trace_mul_cycle, val_mul_inv_val, Matrix.one_mul]
  have hd : (conjugateMatrix J h).det = J.det := by
    rw [conjugateMatrix, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ hIndexJ.1, fun a => hd ▸ hIndexJ.2 a⟩

theorem ne_neg_of_two_lt_prime (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have hEntry00 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at hEntry00
  simp only [Matrix.one_apply_eq] at hEntry00
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hEntry00
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem exists_normalizer_sign_transversal (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, IsNormalizerSignTransversal J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(cartanNormalizer J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have hNonzero : e g ≠ e (-g) := fun h => ne_neg_of_two_lt_prime hp g (e.injective h)
    rcases lt_or_gt_of_ne hNonzero with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨neg_mem_cartan_normalizer2 hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem normalizer_sum_eq_twice_rep_sum {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : IsNormalizerSignTransversal J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : tensorAction ρ (-1) φ = φ) :
    averageOverNormalizer ρ J φ = sumOverRepresentatives ρ R φ + sumOverRepresentatives ρ R φ := by
  classical
  have hN : cartanNormalizer J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact neg_mem_cartan_normalizer2 (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [averageOverNormalizer, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, tensor_action_mul2, hφ]

theorem rep_sum_tensor_action_conjugate (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    sumOverRepresentatives ρ R (tensorAction ρ h φ) = tensorAction ρ h (sumOverRepresentatives ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [sumOverRepresentatives, sumOverRepresentatives, tensor_action_sum2, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← tensor_action_mul2, ← tensor_action_mul2]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (hWitness : IsNonarchimedean v)

theorem std_add_char_one_mem_valuation_ring (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ ModularValueBoundOfExpansion.embeddedValuationRing hWitness := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have hCharPow : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using hCharPow)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem weil_entry_mem_valuation_ring (hW : IsWeilRepresentation ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (hvP : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ ModularValueBoundOfExpansion.embeddedValuationRing hWitness := by
  have hc : cyclotomicIntegers p ≤ ModularValueBoundOfExpansion.embeddedValuationRing hWitness :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (std_add_char_one_mem_valuation_ring hWitness hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := hvP _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def powerSeriesSubring (A : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hP _) (hQ _)
  one_mem' i := by
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' {P Q} hP hQ i := by
    rw [map_add]
    exact A.add_mem (hP i) (hQ i)
  zero_mem' i := by
    rw [map_zero]
    exact A.zero_mem
  neg_mem' {P} hP i := by
    rw [map_neg]
    exact A.neg_mem (hP i)

theorem coeff_pow_weighted_sum_mem (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ powerSeriesSubring A := by
    refine (powerSeriesSubring A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (powerSeriesSubring A).pow_mem hmem n i

theorem coeff_pow_at_mul_and_below (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem slash_weighted_sum {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem slash_pow_mul_weight (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem slash_neg_one_of_even (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem weighted_functional_one_tensor_action (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : weightedTensorFunctional ρ l R 1 (tensorAction ρ h φ) = weightedTensorFunctional ρ l R h φ := by
  simp only [weightedTensorFunctional, LinearMap.coe_mk, AddHom.coe_mk, tensor_action_one2]

omit [Fact p.Prime] in
theorem level_mem_strict_periods_gamma : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem qExpansion_weighted_sum {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh level_mem_strict_periods_gamma, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh level_mem_strict_periods_gamma]

end NormalizerModularFormConstruction

open NormalizerModularFormConstruction in
theorem normalizer_modular_form_of_inputs : NormalizerModularFormConstruction := by
  intro hTLower hAuxThm hLocalIdeal hInput25 hA hSeparate p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW hIndexJ hj hw hwp hsum
  have hp20 : 20 ≤ p := by
    have h := ArithmeticResults.ConsequencesOfRadicalAlternative.two_pow_two_hundred_le_of_huge hp
    have hp20Real : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast hp20Real
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have hTLowerApp := hTLower p n s (2 * m) κ ρ hp20 hT hS hW
  have hfix : ∀ τ', tensorAction ρ (-1) (etaTwist κ s τ') = etaTwist κ s τ' := by
    intro τ'
    funext x
    have h := hTLowerApp.1 (-1 : SL(2, ℤ)) τ' x
    rw [slash_neg_one_of_even _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have hMapNegOne : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [hMapNegOne] at h
    exact h.symm
  obtain ⟨R, hR⟩ := exists_normalizer_sign_transversal hp2 J
  have hVanish : ∀ x, sumOverRepresentatives ρ R (etaTwist κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (normalizer_sum_eq_twice_rep_sum ρ hR _ (hfix τ)) x
    have h2 : averageOverNormalizer ρ J (etaTwist κ s τ) x = 0 := by
      have e : etaTwist (p := p) κ s τ = fun y => thetaComponent κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [averageOverNormalizer, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, averageOverNormalizer, Finset.sum_apply]
      simp only [tensor_action_mul_const, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, hWitness, hInjective, hζ, hjNe, hvP, S, hCardS, hSSpec10⟩ := hA F φ j w p (p ^ 7) hwp hw
  have hRestrictAux := weil_entry_mem_valuation_ring ρ hWitness hW hζ hvP
  have hConjInput := fun h : SL(2, ZMod p) =>
    hInput25 p n s (2 * m) κ ρ (conjugateMatrix J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (anisotropic_traceless_conjugate hIndexJ h).1 (det_ne_zero_and_lower_entry_ne_zero (anisotropic_traceless_conjugate hIndexJ h)).1
      (det_ne_zero_and_lower_entry_ne_zero (anisotropic_traceless_conjugate hIndexJ h)).2
      (sign_transversal_conjugate hR h) hWitness hζ hvP
  choose coeffFn hLogLeL using fun h x => (hConjInput h).1 x
  have hCardSL : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, hLamBound, hDimComparison⟩ := hSeparate L v (Fin 3 → ZMod p) (Finset.univ.image coeffFn) hWitness
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (hLogLeL h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (hConjInput h).2
      exact ⟨x, by rwa [show coeffFn h x = a from Subtype.ext ((hLogLeL h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image coeffFn).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans hCardSL) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) hCardS, hSSpec10⟩
  choose f hf1 hf2 hDerivEq9 hDecomp11 using hAuxThm p n s (2 * m) κ ρ hp20 hT hS hW
  set coeffVec : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with hCastNe
  have hDCMem : ∀ x, coeffVec x ∈ ModularValueBoundOfExpansion.embeddedValuationRing hWitness := fun x => ⟨l x, rfl, hLamBound x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, weightedTensorCoeff ρ coeffVec R h z • f z
  have hVEq4 : ∀ h τ', V h τ' = weightedTensorFunctional ρ coeffVec R h (etaTwist κ s τ') := by
    intro h τ'
    rw [weighted_tensor_functional_eq_sum]
    simp [V, hf1]
  have hSlash : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, weightedTensorCoeff ρ coeffVec R 1 z * (fun τ'' => etaTwist κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, slash_weighted_sum]
    funext τ'
    rw [hVEq4]
    simp only [hTLowerApp.1 γ τ']
    rw [← weighted_tensor_functional_eq_sum, weighted_functional_one_tensor_action]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hWeightEq : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast hWeightEq ((V 1).pow 6)
  have hGPow : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [hGPow, ← hWeightEq, slash_pow_mul_weight, hSlash, ModularForm.coe_pow]
  have hQExpSlash : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, weightedTensorCoeff ρ coeffVec R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh level_mem_strict_periods_gamma, qExpansion_weighted_sum]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ ModularValueBoundOfExpansion.embeddedValuationRing hWitness := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [hQExpSlash]
    obtain ⟨a, ha, hva⟩ := coeff_pow_weighted_sum_mem _ _ _
      (weighted_tensor_coeff_mem ρ _ coeffVec R _ hDCMem hRestrictAux) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [hQExpSlash]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, weightedTensorCoeff ρ coeffVec R h z • qExpansion p (f z) with hP
    have hCoeff : ∀ i, P.coeff i = ∑ z, weightedTensorCoeff ρ coeffVec R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [hCoeff]
      simp [hDerivEq9 _ _ hi]
    have hCoeffEval : P.coeff ((n + s * p) / 24) = ((∑ x, l x * coeffFn h x : L) : ℂ) := by
      rw [hCoeff]
      simp only [hDecomp11]
      change ∑ z, weightedTensorCoeff ρ coeffVec R h z * thetaShellSum n κ z = _
      rw [← weighted_tensor_functional_eq_sum]
      simp only [weightedTensorFunctional, LinearMap.coe_mk, AddHom.coe_mk, rep_sum_tensor_action_conjugate]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(hLogLeL h x).1]
    obtain ⟨hCoeffAt, hCoeffBelow⟩ := coeff_pow_at_mul_and_below P _ 6 hP0
    have hunit : v (∑ x, l x * coeffFn h x) = 1 := hDimComparison _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * coeffFn h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, hCoeffBelow⟩
    rw [hCoeffAt, hCoeffEval]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have hNonzero := (hLocalIdeal p m G L v τ μ ⟨φ j, hInjective j⟩ 1 (by omega) hWitness hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact hjNe _ rfl) hlead
  apply hNonzero
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [hGPow]
    rfl
  rw [e1, hVEq4]
  simp [weightedTensorFunctional, tensor_action_one2, hVanish]

end ArithmeticCore.ExtendedVars.HasNormalizerImage
