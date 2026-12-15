/- Reading edition
Proves a homogeneous decomposition of powers of bivariate linear-form products, lifts them
to seven-slot Witt coordinate polynomials, establishes weight bounds and nonvanishing at
integer points, and bounds products against vanishing spaces.
-/

module
public import P.CoordinateModels.S.SignatureVanishingSpaceEmbeddings
import P.CoordinateModels.H.HomogeneousBinaryFormDivision
import P.CoordinateModels.P.PairDifferenceDegreeBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def ratio_scalar_descends (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem is_homogeneous_linear_form (v : Fin 3) : (ratio_scalar_descends K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem linear_form_prod_pow_is_homogeneous (G' : ℕ) : ((ratio_scalar_descends K 1 * ratio_scalar_descends K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((is_homogeneous_linear_form (K := K) 1).mul (is_homogeneous_linear_form 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem forms2 {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (hWitness : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (ratio_scalar_descends K 1 * ratio_scalar_descends K 2) ^ G' = h * q₁ + ratio_scalar_descends K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl hWitness
  · exact WeightBounds.decompose_with_Y h0 hh h1 h2
  · exact WeightBounds.decompose_with_X_add_Y h0 hh h1 h2

variable (p K m) in
def liftedProductPower (G' : ℕ) : CoordPolynomial K (sevenSlotDepth (m + 1)) := copyIndex p K m (wittFrobeniusSubstitution p _ K ((ratio_scalar_descends K 1 * ratio_scalar_descends K 2) ^ G'))

theorem first_stage_value_mem_weight_at_most (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    liftedProductPower p K m G' ∈ weightAtMost p _ K ω (τ * (2 * G')) := by
  have h := WeightBounds.copyIndex_homogeneous_mem_weightAtMost (p := p) (m := m) (linear_form_prod_pow_is_homogeneous (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem ev_first_stage_value_ne_zero [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (integerWittPoint p K z) (liftedProductPower p K m G') ≠ 0 := by
  have hPowNe : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : CoordinateFamily p (Fin 7) K)).comp ((translateWitt _ K (integerWittPoint p K z)).comp ((copyIndex p K m).comp (wittFrobeniusSubstitution p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, WeightBounds.copyIndex_frobeniusLift_X,
      WeightBounds.translateWitt_X_base_pow, ev_zero4, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow hPowNe, add_zero]
  have hEvEq : ev K _ (integerWittPoint p K z) (liftedProductPower p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((ratio_scalar_descends K 1 * ratio_scalar_descends K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ev_translate_witt, CoordinateFamily.map_integer_family, add_zero]
    rfl
  rw [hEvEq]
  have hZOneNe : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero hZOneNe hz2)

theorem first_stage_value_mul_mem_sup [CharP K p] {v : Fin 3} (hWitness : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (CoordPolynomial K (constantDepth 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ weightAtMost p _ K 1 μ)
    (hc : wittFrobeniusSubstitution p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weightAtMost p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ weightAtMost p _ K 1 (2 * G' + θ) → R ∈ weightBelow p _ K (indicatorWeight2 {4, 5, 6}) θ →
      R ∈ weightAtMost p _ K (indicatorWeight2 {0, 1}) (4 * θ) → copyIndex p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : CoordPolynomial K (sevenSlotDepth (m + 1))} (hQ : Q ∈ weightBelow p _ K 1 θ) :
    liftedProductPower p K m G' * Q ∈ 𝒦 ⊔ (pairSignatureVanishingSpace p K m v (3 * θ) ⊓ truncatedSpace p _ K N) ⊔ (weightAbove p _ K (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := forms2 h0 hh hWitness h1 h2
  have hsplit : liftedProductPower p K m G' * Q =
      copyIndex p K m (wittFrobeniusSubstitution p _ K h * wittFrobeniusSubstitution p _ K q₁) * Q + copyIndex p K m (wittFrobeniusSubstitution p _ K (ratio_scalar_descends K v)) ^ G * (copyIndex p K m (wittFrobeniusSubstitution p _ K q₂) * Q) := by
    rw [liftedProductPower, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have hFrobWeightOne : wittFrobeniusSubstitution p _ K q₁ ∈ weightAtMost p (constantDepth 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weightAtMost p _ K 1 (δ : ℝ), x = P * A},
        copyIndex p K m (x * wittFrobeniusSubstitution p _ K q₁) * Q ∈ 𝒦 ⊔ (pairSignatureVanishingSpace p K m v (3 * θ) ⊓ truncatedSpace p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * wittFrobeniusSubstitution p _ K q₁ ∈ weightAtMost p (constantDepth 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ mul_mem_weightAtMost hA hFrobWeightOne
        rw [mul_assoc]
        exact WeightBounds.copyIndex_mul_mul_mem_sup v (hμ hP) hA' (fun R hR₁ hR₂ hRCond => hK P hP R hR₁ hR₂ hRCond) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have hFrobWeightTwo : copyIndex p K m (wittFrobeniusSubstitution p _ K q₂) ∈ weightAtMost p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      WeightBounds.copyIndex_homogeneous_mem_weightAtMost hq₂ le_rfl le_rfl
    have hW := mul_mem_weight_lt_of_le_lt hFrobWeightTwo hQ
    have hSumLeN : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := WeightBounds.copyIndex_pow_mul_mem_split (m := m) v hg hSumLeN hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end AuxiliaryTheory.CoordinateModels.WittPolynomials
