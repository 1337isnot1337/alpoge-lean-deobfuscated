/- Reading edition
Develops polynomially bounded functions and dyadic bounds, and proves Vandermonde-type
valuation estimates and linear independence of monomial times power families. These
combine with many inputs in a final assembly result.
-/

import P.Siegel.V.ValuationsAndDerivationsOverTranscendenceBases

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

def encodedChartWitness (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem encodedChartWitness.const (k : ℕ) : encodedChartWitness fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem encodedChartWitness.id2 : encodedChartWitness fun W => W := ⟨1, fun _ _ => by simp⟩
theorem encodedChartWitness.mul {f g : ℕ → ℕ} : encodedChartWitness f → encodedChartWitness g → encodedChartWitness fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem encodedChartWitness.pow {f : ℕ → ℕ} (k : ℕ) : encodedChartWitness f → encodedChartWitness fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem encodedChartWitness.add {f g : ℕ → ℕ} : encodedChartWitness f → encodedChartWitness g → encodedChartWitness fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def Control (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem Control.mul {x y : ℝ} {a b : ℕ} (h : Control x a) (h' : Control y b) : Control (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem Control.pow {x : ℝ} {a k m : ℕ} (h : Control x a) (hk : k ≤ m) : Control (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem Control.exists_aux_bound_of_ack_estimates {m Y : ℕ} (h : m ≤ Y) : Control m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem Control.htPos2 (Y : ℕ) : Control (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem Control.eq_zero_of_zsmul_eq_zero (Y : ℕ) : Control (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem Control.le {x : ℝ} {a b : ℕ} (h : Control x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem ratio_scalar_descends (sg : IntegerKernelVectorBound) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, polyEval2 y (G m t) = α t * c m t)
    (hF : ∀ m t, intPolyEval y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (b1 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (polyEval2 y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← eval_hom_apply, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B b1 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (intPolyEval y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem vandermonde_coefficient_valuation_bound {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem linearIndependent_congr {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem coeff_eq_zero_of_lt_minpoly_degree {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem eq_zero_of_algebraicIndependent_sum {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (indexWeight T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    linearIndependent_congr (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (coeff_eq_zero_of_lt_minpoly_degree (K := baseKernel T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (var_mem_adjoin T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem transcendence_assembly_of_inputs (p1 : hMulBound6) (hStep16 : hErrorNonneg2) (sg : IntegerKernelVectorBound) (refl : InverseVariableReflection) (ext : ResiduePowerLifting) (h4 : HeightBoundStatement4) (h6 : EqualizerValuationBound) (prim : SmallPrimitiveElement)
    (additional_joint_input_proof : OrderDiscriminantBound) (exists_derivation_of_transcendence_basis3 : derivationExtends) (integral_bound_of_theta_dependence : DerivationDiscriminantBound) : AuxiliaryElementExists := by
  intro n
  obtain ⟨c₀, integral_bound_of_theta_dependence⟩ := integral_bound_of_theta_dependence
  let cubicBound : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (cubicBound W + 1) * cubicBound W * (2 * cubicBound W) + cubicBound W ^ c₀
  let f2 : ℕ → ℕ := fun W => cubicBound W + (cubicBound W + (f1 W + 1) * cubicBound W)
  let powBound : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let combinedBound : ℕ → ℕ := fun W => powBound W + ((powBound W + f2 W) * powBound W + cubicBound W * cubicBound W) + (cubicBound W + 1) * cubicBound W
  have hXFamilyEnc : encodedChartWitness cubicBound := (encodedChartWitness.const _).mul (encodedChartWitness.id2.pow 3)
  have b1 : encodedChartWitness f1 := (((hXFamilyEnc.add (encodedChartWitness.const 1)).mul hXFamilyEnc).mul ((encodedChartWitness.const 2).mul hXFamilyEnc)).add (hXFamilyEnc.pow c₀)
  have hf2Enc : encodedChartWitness f2 := hXFamilyEnc.add (hXFamilyEnc.add ((b1.add (encodedChartWitness.const 1)).mul hXFamilyEnc))
  have hPowBoundEnc : encodedChartWitness powBound := (encodedChartWitness.id2.pow _).mul encodedChartWitness.id2
  obtain ⟨c, hc⟩ : encodedChartWitness combinedBound := (hPowBoundEnc.add (((hPowBoundEnc.add hf2Enc).mul hPowBoundEnc).add (hXFamilyEnc.mul hXFamilyEnc))).add ((hXFamilyEnc.add (encodedChartWitness.const 1)).mul hXFamilyEnc)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O intermediateField B hFieldAux hN hκ hx hXSpec hC hS hO hB hIndependent
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (baseKernel T) L κ x
  rw [← hFieldAux] at he hu
  set u := ∑ i, (e i : L) * x i with huAux2
  have hi : IsIntegral (baseKernel T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (baseKernel T) intermediateField := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : indexWeight T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have hUMemField : u ∈ intermediateField := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have hTMemField : ∀ i, T i ∈ intermediateField := fun i => intermediateField.algebraMap_mem ⟨T i, var_mem_adjoin T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = cubicBound W := ⟨_, rfl⟩
  have hLinearLeX : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have hTripleProdLeX : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have hFourWLeX : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans hLinearLeX
  have hDegreeSumLeX : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have hOneLeTwoPow : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have hUBound : diagonalEqualizer T u X₂ (2 ^ X) := (diagonalEqualizer.sum2 Finset.univ fun i _ => (((diagonalEqualizer.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((Control.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((Control.exists_aux_bound_of_ack_estimates le_rfl).pow le_rfl).mul (Control.htPos2 X₂))).le (by omega))
  obtain ⟨sd, Δ, hDelta, -, ⟨b, hBCondition, hb⟩, -⟩ := additional_joint_input_proof _ L T hT u X₂ _ (hOneLeTwoPow X) hUBound
  rw [hN'] at sd hBCondition
  obtain ⟨a, Δ', rfl, hXNotDvdDelta⟩ := (hStep16 _ Δ 0 0 0).2.2 hDelta
  obtain ⟨δ, hδ⟩ := exists_derivation_of_transcendence_basis3 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using exists_algEquiv_extending intermediateField
  have hCardBLeN : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (baseKernel T) intermediateField L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (indexWeight T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have hMonMemField : ∀ m, mon m ∈ intermediateField := fun m => mul_mem (prod_mem fun i _ => pow_mem (hTMemField i) _) (pow_mem hUMemField _)
  have sp : ∀ k ≤ N, diagonalEqualizer T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (hUBound.pow k).mono (Nat.mul_le_mul_right _ hk) ((Control.htPos2 X).pow (by omega)).2
  have hMonBound : ∀ m, diagonalEqualizer T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (diagonalEqualizer.abelianProd Finset.univ fun i _ => ((diagonalEqualizer.coord3 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => exists_kernel_factorization δ ext refl h4 h6 hT d0 d1 hN hXSpec hC hS hO hB g hg
    (Δ' ^ (2 * (logBalancedWordCount N t.1).card)) (mul_mem (hMonMemField m) (pow_mem hUMemField t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (logBalancedWordCount N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (logBalancedWordCount N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (hOneLeTwoPow _) (hOneLeTwoPow _)) (hOneLeTwoPow (f1 W))
    (((hMonBound m).mul (sp t.2 (t.2.2.le.trans hCardBLeN))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (logBalancedWordCount N t.1).card ≤ X := (card_log_balanced_le N t.1).trans (hTripleProdLeX _ _ _ (by omega) (by omega) (by omega))
      have hq : HasPermutationExpansion ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have hProdNormLe : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have hNoneNormLe : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bound_mono8 (B := 1) (by positivity) ?_ r1 hDegreeSumLeX (hOneLeTwoPow X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul hProdNormLe hNoneNormLe (by positivity) (by positivity)
      have s1 := integral_bound_of_theta_dependence _ L T hT δ 0 d0 d1 u X _ (logBalancedWordCount N t.1) (by omega) (hUBound.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, hBoundedDef, hScalarsFormula⟩ := (mem_log_balanced_iff (e := p.1) (m := p.2)).1 hp
          have := hTripleProdLeX 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((hBCondition.pow (2 * (logBalancedWordCount N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((Control.eq_zero_of_zsmul_eq_zero X).pow (m := X) (by have := hTripleProdLeX 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (Control.htPos2 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l hLe28 hChoice8 hInput28 binaryField using main
  have hκ' := has_small_quotient_adjoin (algebraicIndependent_tail hT.1)
  have hCardMuEq : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have hCardMuLe : Fintype.card μ ≤ powBound W := by
    rw [hCardMuEq, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, hZRelation⟩ := ratio_scalar_descends sg (algebraicIndependent_tail hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.discriminant_ne_zero_of_adjoint (specialize_first_ne_zero hXSpec)))
    (fun t => hκ'.discriminant_ne_zero_of_adjoint (by rw [map_pow]; exact pow_ne_zero _ (specialize_first_ne_zero hXNotDvdDelta))) hChoice8 binaryField
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (hLe28 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (hInput28 m t)).2 s).trans (((Control.exists_aux_bound_of_ack_estimates (Y := X) (by omega)).mul ((Control.exists_aux_bound_of_ack_estimates (Y := X) (by omega)).mul
        ((Control.eq_zero_of_zsmul_eq_zero _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [hCardMuEq]; simpa using hIndependent)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have hPsiMemField : Ψ ∈ intermediateField := sum_mem fun m _ => mul_mem (intCast_mem _ _) (hMonMemField m)
  have hEvalMem : biquadratic_eval_difference_bounds T u ∈ intermediateField := by
    rw [biquadratic_eval_difference_bounds, aeval_eq_sum]; exact sum_mem fun i _ => mul_mem (intermediateField.algebraMap_mem _) (pow_mem hUMemField i)
  have hPsiNeZero : Ψ ≠ 0 := fun e => z0 (eq_zero_of_algebraicIndependent_sum hT.1 u D₀ z e)
  have hPsiBound := diagonalEqualizer.sum2 Finset.univ fun m _ => ((diagonalEqualizer.diagonalEqualizer_intCast (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast hZRelation m)).mul (hMonBound m)
  refine ⟨⟨Ψ * biquadratic_eval_difference_bounds T u, mul_mem hPsiMemField hEvalMem⟩, fun e => mul_ne_zero hPsiNeZero (aeval_derivative_minpoly_ne_zero3 u) (congrArg Subtype.val e),
    (hPsiBound.mul sd).mono (le_of_eq (by ring)) ((((Control.exists_aux_bound_of_ack_estimates hCardMuLe).mul ((((Control.exists_aux_bound_of_ack_estimates hCardMuLe).mul (Control.htPos2 _)).pow hCardMuLe).mul (Control.htPos2 _))).mul
      ((Control.eq_zero_of_zsmul_eq_zero X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := discrete_of_over_var hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.derivation_valuation_le δ hT.1 d0 d1
  have hValuationLeOne : ∀ (g : L ≃ₐ[baseKernel T] L), ∀ a ∈ integralHull T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.integralHull (integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) ha))
  have hValuationEstimate := vandermonde_coefficient_valuation_bound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => hValuationLeOne _ _ hUBound.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ integralHull T := mul_mem hPsiBound.1 (pow_mem hUBound.1 i)
      obtain ⟨b, hb⟩ := d.embed2 hB M ⟨_, mul_mem hPsiMemField (pow_mem hUMemField i)⟩ fun σ => hO.integralHull (embedding_mem_integral_hull σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.valuation_le_pow_of_approx δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => hValuationLeOne _ _ m1) hb fun k hk => ?_
      have e1 : productOperator δ (logBalancedWordCount N k) (Ψ * u ^ i) = ∑ m, (z m : L) * productOperator δ (logBalancedWordCount N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, diff_op_const_mul δ (δ.map_intCast _)]
      have e2 : productOperator δ (logBalancedWordCount N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (productOperator δ (logBalancedWordCount N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [diff_op_comm_alg_equiv δ _ (derivation_commutes_algEquiv δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.scaled_adjoint_product_nonneg k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_intCast_le_one10 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, hSCondition, hs⟩ := aeval_derivative_minpoly_eq_prod (K := baseKernel T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at hSCondition
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), hSCondition, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans hValuationEstimate
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (hValuationLeOne _ _ hUBound.1)) ((O.valuation_le_one_iff _).1 (hValuationLeOne (g' * g ι) _ hUBound.1))

end Siegel2.FrobeniusProjectiveFiltration
