/- Reading edition
Proves that scaled periods and adapted bases give weighted differential bases with
multiplicity bounds, using products of weighted forms and Wronskian-type expressions φ dψ
− ψ dφ.
-/

import P.SurfaceInequalities.C.ChartSystemsAndGeneratorStatements
import P.SurfaceInequalities.M.ModelDataReductionViaAdaptedBases

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K}

theorem exists_common_representation (d : Derivation F K K) (W : ValuationSubring K) {z z' : K} (hz : z ∈ W) (hz' : z' ∈ W) :
    ∃ y ∈ W, ∃ u ∈ W, ∃ u' ∈ W, d z = u * d y ∧ d z' = u' * d y := by
  by_cases h : d z = 0
  · exact ⟨z', hz', 0, zero_mem _, 1, one_mem _, by simp [h], by simp⟩
  by_cases h' : d z' = 0
  · exact ⟨z, hz, 1, one_mem _, 0, zero_mem _, by simp, by simp [h']⟩
  rcases W.mem_or_inv_mem (d z / d z') with e | e
  · exact ⟨z', hz', _, e, 1, one_mem _, by field_simp, by simp⟩
  · exact ⟨z, hz, 1, one_mem _, _, e, by simp, by field_simp⟩

theorem wronskian_mul_right (d : Derivation F K K) (f g τ : K) : f * τ * d (g * τ) - g * τ * d (f * τ) = τ ^ 2 * (f * d g - g * d f) := by
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem IsRegular3.mul {w w' : ℕ} {φ ψ : K} (h : IsRegular3 d w φ) (h' : IsRegular3 d w' ψ) : IsRegular3 d (w + w') (φ * ψ) := fun W hW => by
  obtain ⟨z, hz, c, hc, rfl⟩ := h W hW
  obtain ⟨z', hz', c', hc', rfl⟩ := h' W hW
  obtain ⟨y, hy, u, hu, u', hu', e, e'⟩ := exists_common_representation d W hz hz'
  exact ⟨y, hy, _, mul_mem (mul_mem hc (pow_mem hu w)) (mul_mem hc' (pow_mem hu' w')), by rw [e, e']; ring⟩

theorem IsRegular3.wronskian7 {w : ℕ} {φ ψ : K} (h : IsRegular3 d w φ) (h' : IsRegular3 d w ψ) : IsRegular3 d (2 * w + 1) (φ * d ψ - ψ * d φ) :=
  fun W hW => by
  obtain ⟨z, hz, c, hc, rfl⟩ := h W hW
  obtain ⟨z', hz', c', hc', rfl⟩ := h' W hW
  obtain ⟨y, hy, u, hu, u', hu', e, e'⟩ := exists_common_representation d W hz hz'
  have f1 := mul_mem hc (pow_mem hu w)
  have f2 := mul_mem hc' (pow_mem hu' w)
  obtain ⟨y', hy', a, ha, a', ha', e1, e2⟩ := exists_common_representation d W f1 f2
  obtain ⟨x, hx, b, hb, b', hb', hDualBound, hAlgProjection⟩ := exists_common_representation d W hy hy'
  refine ⟨x, hx, _, mul_mem (mul_mem (pow_mem hb (2 * w)) hb') (sub_mem (mul_mem f1 ha') (mul_mem f2 ha)), ?_⟩
  rw [e, e', mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, wronskian_mul_right, e1, e2, hDualBound, hAlgProjection]
  ring

variable {O : ValuationSubring F} {n : ℕ} {B : Fin n → Subalgebra O K} {θ : Fin n → K} {w N : ℕ} {G : Fin N → K}

theorem coe_sum_smul_apply_eq_div {g : Fin N → ∀ i, B i} (hg : ∀ k i, (g k i : K) = G k / θ i ^ w) (x : Fin N → O) (i : Fin n) :
    ((∑ k, x k • g k) i : K) = (∑ k, (x k : F) • G k) / θ i ^ w := by
  simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_smul, hg, Finset.sum_div,
    smul_div_assoc]
  rfl

theorem IsSectionBasis.generator_mem_weight_space (h : IsSectionBasis O d B θ w G) (j : Fin N) : IsRegular3 d w (G j) := (h.2.1 _).2 (Submodule.subset_span ⟨j, rfl⟩)

theorem IsSectionBasis.exists_common_expansion_coefficients (h : IsSectionBasis O d B θ w G) {g : Fin N → ∀ i, B i} (hg : ∀ k i, (g k i : K) = G k / θ i ^ w) {w' : ℕ}
    {φ : K} (h1 : IsRegular3 d w' φ) (e : w' = w) (f : ∀ i, B i) (h2 : ∀ i, (f i : K) = φ / θ i ^ w') :
    ∃ y : Fin N → O, φ = ∑ j, (y j : F) • G j ∧ f = ∑ j, y j • g j := by
  subst e
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ((h.2.1 φ).1 h1)
  exact ⟨fun j => ⟨a j, (h.2.2 a).2 (fun i => h2 i ▸ (f i).2) j⟩, rfl, funext fun i => Subtype.ext
    (by rw [coe_sum_smul_apply_eq_div hg, h2])⟩

end

theorem weighted_basis_vanishing_proof : SectionLatticeExistence → ExistsInvertibleMatrixWithTailRows → WeightedBasisVanishingStatement := by
  intro hL hA F K _ _ _ _ hAlgClosed O d hO hd _ n B θ ch s N ⟨a1, a2, P, _, ev, m, h, hSpec⟩ he
  have pi : ∀ {ν N : ℕ} {p : Fin ν → P} {g : Fin N → ∀ i, B i}, (LinearIndependent (AlgebraicClosure (ResidueField O))
    fun j k => ev (p j) (g k)) → Function.Injective p := fun hl _ _ e => hl.injective (by simp only [e])
  have hAdmissible : IsEtaleAtlas O d B θ ch (Nat.card P) := ⟨a1, a2, fun x hx => by
    obtain ⟨ν, p, p1, γ, hFamilyRank, hFamilyProp4⟩ := h.exists_residue_data hA fun k i => ⟨x k i, hx k i⟩
    refine ⟨γ (Fin.last _), by_contra fun hu => (mem_maximalIdeal _).1 ?_ hFamilyRank, ?_⟩
    · rw [Matrix.det_succ_row γ (Fin.last _)]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ fun h => hu ⟨k, h⟩)
    · convert hSpec _ (hFamilyProp4 (Fin.last _) (by simpa using Nat.card_le_card_of_injective p (pi p1))) using 1
      exact funext fun i => by simp⟩
  have hBasisExists : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      IsSectionBasis O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := hL F K hAlgClosed O d hO hd n _ B θ ch hAdmissible w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, model_data_reduction_proof.basis_div_pow_mem O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G₀ g₀ hBasisExists using hBasisExists
  obtain ⟨ν, p, p1, γ₂, p2, hGamma⟩ := h.exists_residue_data hA (g₀ 2)
  have ind : ∀ e, LinearIndependent (AlgebraicClosure (ResidueField O)) fun j k => ev (p j) (g₀ (2 * e + 2) k) :=
    fun e => by
      induction e with
      | zero => exact p1
      | succ e ih =>
        refine h.linear_independent_eval_of_mul_span p1 ih fun i l => ((hBasisExists _ (by omega)).1.exists_common_expansion_coefficients (hBasisExists _ (by omega)).2
          (((hBasisExists 2 le_rfl).1.generator_mem_weight_space i).mul ((hBasisExists _ (by omega)).1.generator_mem_weight_space l)) (by ring) _ fun k => ?_).imp fun _ h => h.2
        rw [Pi.mul_apply, Subalgebra.coe_mul, (hBasisExists 2 le_rfl).2, (hBasisExists _ (by omega)).2, div_mul_div_comm, ← pow_add]
  have hUnimodular : ∀ w, ∃ γ : Matrix (Fin (N w)) (Fin (N w)) O, IsUnit γ.det ∧
      (w = 2 → ∀ j : Fin (N w), ν ≤ j → ∀ p, ev p (∑ k, γ j k • g₀ w k) = 0) ∧ ∀ e, w = 2 * (e + 1) + 2 →
        ∀ (y : Fin (N w) → O) (j : Fin (N w)) (hj : j < ν), (∑ i, y i • ∑ k, γ i k • g₀ w k ∈ base_scale_input O d B θ →
          y j ∈ maximalIdeal O ^ m (p ⟨j, hj⟩)) ∧
          ((∀ p, ev p (∑ i, y i • ∑ k, γ i k • g₀ w k) = 0) → y j ∈ maximalIdeal O) := fun w => by
    by_cases hw : ∃ e, w = 2 * (e + 1) + 2
    · obtain ⟨e, rfl⟩ := hw
      obtain ⟨γ, hFamilyRank, hFamilyProp4⟩ := h.exists_unimodular_eval_adapted_matrix (ind (e + 1))
      exact ⟨γ, hFamilyRank, fun h => by omega, fun _ _ => hFamilyProp4⟩
    rcases eq_or_ne w 2 with rfl | h2
    exacts [⟨γ₂, p2, fun _ => hGamma, fun e h => absurd ⟨e, h⟩ hw⟩, ⟨1, by simp, fun h => absurd h h2, fun e h => absurd ⟨e, h⟩ hw⟩]
  choose γ hFamilyRank hFamilyProp4 hStable18 using hUnimodular
  have c1 := fun w hw => model_data_reduction_proof.weightedBasis_unimodular_transform O d B θ (hBasisExists w hw).1 (γ w) (hFamilyRank w)
  have c2 := fun w hw j => coe_sum_smul_apply_eq_div (hBasisExists w hw).2 (γ w j)
  refine ⟨ν, fun j => if h : j < ν then m (p ⟨j, h⟩) else 1, _, by simpa using p1.fintype_card_le_finrank, fun j => ?_, ?_,
    c1, fun j hj => ?_, fun n₀ n₁ h₀ h₁ ⟨e, he⟩ => ⟨fun i i' l => ?_, fun i l => ?_⟩⟩
  · dsimp only
    split_ifs
    exacts [h.pos _, one_pos]
  · simpa [Finset.sum_range] using h.count (Finset.univ.map ⟨p, pi p1⟩)
  · simpa only [c2 2 le_rfl] using hSpec _ (hFamilyProp4 2 rfl j hj)
  · obtain ⟨f, hf⟩ : ∃ f : Fin (N n₀) → ∀ i, B i, f = fun j => ∑ k, γ n₀ j k • g₀ n₀ k := ⟨_, rfl⟩
    let δ : Fin (N n₀) → ∀ i, B i := fun j k => ⟨_, (a1 k).stability_of_bounds _ (f j k).2⟩
    have hδ : ∀ j, δ j ∈ base_scale_input O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f j k).2, rfl⟩
    obtain ⟨y, hyMem41, y2⟩ := (c1 (2 * n₀ + n₁ + 1) (by omega)).exists_common_expansion_coefficients (c2 _ (by omega))
      ((((c1 _ h₀).generator_mem_weight_space i).wronskian7 ((c1 _ h₀).generator_mem_weight_space i')).mul ((c1 _ h₁).generator_mem_weight_space l)) (by ring)
      ((f i * δ i' - f i' * δ i) * ∑ k, γ n₁ l k • g₀ n₁ k) fun k => by
        have t0 := (a1 k).ne
        have u : ∀ j, ∑ x, (γ n₀ j x : F) • G₀ n₀ x = f j k * θ k ^ n₀ := fun j => by
          rw [hf, c2 _ h₀, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
        simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, c2 _ h₁, u, wronskian_mul_right, δ]
        field_simp
        ring
    refine ⟨y, hyMem41, fun j hj => ?_⟩
    simp only [dif_pos hj]
    exact (hStable18 _ (n₀ + e - 1) (by omega) y j hj).1 (y2 ▸ Ideal.mul_mem_right _ _
      (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · obtain ⟨y, hyMem41, y2⟩ := (c1 (2 * n₀ + n₁ + 1) (by omega)).exists_common_expansion_coefficients (c2 _ (by omega))
      (((c1 2 le_rfl).generator_mem_weight_space i).mul ((c1 (2 * n₀ + n₁ - 1) (by omega)).generator_mem_weight_space l)) (by omega)
      ((∑ k, γ 2 i k • g₀ 2 k) * ∑ k, γ _ l k • g₀ _ k) fun k => by
        rw [Pi.mul_apply, Subalgebra.coe_mul, c2 2 le_rfl, c2 _ (by omega), div_mul_div_comm, ← pow_add]
    exact ⟨y, hyMem41, fun j hi hj => (hStable18 _ (n₀ + e - 1) (by omega) y j hj).2 fun p => by
      rw [← y2, map_mul, hFamilyProp4 2 rfl i hi, zero_mul]⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
