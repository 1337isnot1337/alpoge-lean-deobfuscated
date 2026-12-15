/- Reading edition
Defines the Eisenstein series summed over integer vectors in a fixed residue class mod N
and proves it is a holomorphic modular form for Γ(N) of weight k ≥ 3.
-/

module
public import P.Arithmetic.L.LevelPEisensteinQExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace CongruenceEisensteinModular

variable {N : ℕ}

def congruenceClass (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def residueVecMul (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma vecMul_mem_congruenceClass {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (hWitness : v ∈ congruenceClass N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ congruenceClass N (residueVecMul a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := hWitness
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma residueVecMul_mul (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    residueVecMul (residueVecMul a M) M' = residueVecMul a (M * M') := by
  simp only [residueVecMul, vecMul_vecMul, Matrix.map_mul]

lemma residueVecMul_one (a : Fin 2 → ZMod N) : residueVecMul a 1 = a := by
  simp [residueVecMul]

lemma residueVecMul_of_mem_Gamma (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    residueVecMul a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨hZeroAux, hPair2, hAux2, hEleven⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hZeroAux, hPair2, hAux2, hEleven]
  rw [residueVecMul, h, vecMul_one]

lemma coe_mul_coe_inv (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma coe_inv_mul_coe (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def congruenceClassEquiv (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    congruenceClass N a ≃ congruenceClass N (residueVecMul a γ) where
  toFun v := ⟨v.1 ᵥ* γ, vecMul_mem_congruenceClass v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := vecMul_mem_congruenceClass v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [residueVecMul_mul, coe_mul_coe_inv, residueVecMul_one] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, coe_mul_coe_inv, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, coe_inv_mul_coe, vecMul_one]

lemma congruenceClassEquiv_apply (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : congruenceClass N a) :
    (congruenceClassEquiv a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def congruenceEisensteinSum (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : congruenceClass N a, eisSummand k x z

lemma congruenceEisensteinSum_slash (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    congruenceEisensteinSum a k ∣[k] γ = congruenceEisensteinSum (residueVecMul a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    congruenceEisensteinSum, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (congruenceClassEquiv a γ).tsum_eq (eisSummand k · z)]
  simp only [congruenceClassEquiv_apply]

noncomputable def congruenceEisensteinSIF (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := congruenceEisensteinSum a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, congruenceEisensteinSum_slash, residueVecMul_of_mem_Gamma a hA]

lemma congruenceEisensteinSIF_apply (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    congruenceEisensteinSIF a k z = congruenceEisensteinSum a k z := rfl

lemma tendstoLocallyUniformly_partialSums {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (congruenceClass N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (congruenceEisensteinSum a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have primrecRel_interleave : Summable fun x : congruenceClass N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ congruenceClass N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, congruenceEisensteinSum]
  intro K hK
  obtain ⟨A, B, hB, hStrip⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := primrecRel_interleave.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono hStrip
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma tendstoLocallyUniformlyOn_partialSums {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (congruenceClass N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(congruenceEisensteinSIF a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact tendstoLocallyUniformly_partialSums hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem congruenceEisenstein_mdifferentiable {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (congruenceEisensteinSIF a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕcongruenceEisensteinSIF a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (congruenceEisensteinSIF a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (tendstoLocallyUniformlyOn_partialSums hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma norm_congruenceEisenstein_le (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖congruenceEisensteinSum a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem congruenceEisenstein_bounded_at_infty [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (congruenceEisensteinSIF a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, congruenceEisensteinSIF] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, congruenceEisensteinSum_slash, ← congruenceEisensteinSIF_apply,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (congruenceEisensteinSIF (residueVecMul a A) k) z]
  apply le_trans (norm_congruenceEisenstein_le (residueVecMul a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def congruenceEisensteinForm [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := congruenceEisensteinSIF a k
  slash_action_eq' := (congruenceEisensteinSIF a k).slash_action_eq'
  holo' := congruenceEisenstein_mdifferentiable hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ congruenceEisenstein_bounded_at_infty a hk γ

end CongruenceEisensteinModular

open CongruenceEisensteinModular in
theorem congruence_eisenstein_is_modular : CongruenceEisensteinModular := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • congruenceEisensteinForm hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : congruenceClass p a, eisSummand k x τ = _
  rw [tsum_subtype (congruenceClass p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases hWitness : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ congruenceClass p a from hWitness), hWitness]
  · simp [Set.indicator_of_notMem (show v ∉ congruenceClass p a from hWitness), hWitness]

end ArithmeticCore.ExtendedVars.RationalPlaces
