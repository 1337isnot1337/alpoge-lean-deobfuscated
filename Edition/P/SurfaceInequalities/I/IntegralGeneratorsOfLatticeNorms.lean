/- Reading edition
Combines finite orthonormal frames, Galois transport of orthonormality and power-sum
height growth to show that lattice norms on a subspace admit finite integral generating
sets bounded by powers of the height.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace integral_generators_exist

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem exists_norm_eq_valuation {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : HasOrthogonalBasis b ν W)
    {p : V} (hp : p ∈ W) (h0 : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν p = b c := by
  obtain ⟨r, e, hs, he⟩ := hW
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of (e := e) p (hs ▸ hp)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (by simp) h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    fun j => b (a j)
  refine ⟨a i, fun hai => h0 ?_, by rw [he, hi]⟩
  have ha : ∀ j, a j = 0 := fun j => by
    have hj := Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
    rw [hi, hai, map_zero] at hj
    exact (Valuation.zero_iff b).mp (le_antisymm hj (by positivity))
  simp [ha]

theorem orthonormal_of_label_symmetry {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : IsGaloisEquivariantNormFamily N ν e) {g : Matrix (Fin r) (Fin r) Ω} (hg : ∀ i j, g i j ∈ N.1)
    {c : Fin r → Ω} {b b' : NormalizedPlace L t} (hb' : IsOrthonormal2 b'.1 (ν b') fun i => c i • ∑ j, g i j • e j)
    (γ : Ω ≃ₐ[N.1] Ω) (hm : b.IsPullbackBy γ b') :
    IsOrthonormal2 b.1 (ν b) fun i => γ (c i) • ∑ j, g i j • e j := by
  have key : ∀ x y : Fin r → Ω, ∑ i, x i • (y i • ∑ j, g i j • e j) =
      ∑ j, (∑ i, x i * (y i * g i j)) • e j := by
    intro x y
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hfix : ∀ i j, γ (g i j) = g i j := fun i j => by
    simpa using γ.commutes (⟨g i j, hg i j⟩ : N.1)
  intro a
  have hγ : ∀ j, ∑ i, a i * (γ (c i) * g i j) = γ (∑ i, γ.symm (a i) * (c i * g i j)) := by
    intro j
    simp [map_sum, map_mul, hfix]
  have h2 := hr γ b b' hm fun j => ∑ i, γ.symm (a i) * (c i * g i j)
  have h3 := hb' fun i => γ.symm (a i)
  show ν b (∑ i, a i • (γ (c i) • ∑ j, g i j • e j)) = _
  rw [key a (fun i => γ (c i))]
  simp_rw [hγ]
  rw [← h2, ← key (fun i => γ.symm (a i)) c]
  refine h3.trans ?_
  congr 1
  funext i
  exact (hm _).trans (congrArg b.1 (γ.apply_symm_apply _))

theorem span_eq_of_linearIndependent_finrank {W : Submodule Ω V} [FiniteDimensional Ω W] {f : Fin (finrank Ω W) → V}
    (hf : ∀ i, f i ∈ W) (hli : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hf)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem exists_finite_adapted_bases (hM : MeanValueAxioms L t) (hD : AdelicNormProperties L t V V V) (hLie5 : NormalizedPlace L t)
    {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} (hW : HasGaloisOrthonormalBasis ν W) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ℕ) (H : ι → Fin r → V), (∀ m i, H m i ∈ W ∧ H m i ≠ 0) ∧
      ∀ b : NormalizedPlace L t, ∃ m, ∃ d : Fin r → Ω, IsOrthonormal2 b.1 (ν b) (fun i => d i • H m i) ∧
        Submodule.span Ω (Set.range fun i => d i • H m i) = W := by
  have := (hW.1 hLie5).finite_dimensional2
  obtain ⟨hli, hSpanEq⟩ := linearIndependent_and_span_base W
  have hA : HasGaloisOrthonormalBasis ν (Submodule.span Ω (Set.range (base_proof W))) := by rw [hSpanEq]; exact hW
  obtain ⟨-, -, ⟨N, hN⟩, hon⟩ := hD.basis ν _ (base_proof W) hA hli
  obtain ⟨s, hs⟩ := hM.finite N _ hon
  have hMatrixExists : ∀ b' : s, ∃ (g : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω)
      (c : Fin (finrank Ω W) → Ω), (∀ i j, g i j ∈ N.1) ∧
        IsOrthonormal2 b'.1.1 (ν b'.1) fun i => c i • ∑ j, g i j • base_proof W j := by
    intro b'
    refine hD.exists_bounded_basis2 N ν _ (base_proof W) b'.1 hli hN ?_
    rw [hSpanEq]; exact hW.1 _
  choose g c hg hc using hMatrixExists
  let H : Option s → Fin (finrank Ω W) → V :=
    fun m => m.elim (base_proof W) fun b' i => ∑ j, g b' i j • base_proof W j
  have hHMem : ∀ m i, H m i ∈ W := by
    rintro (_ | b') i
    · exact basis_vector_mem W i
    · exact W.sum_mem fun j _ => W.smul_mem _ (basis_vector_mem W j)
  have hHNeZero : ∀ m i, H m i ≠ 0 := by
    rintro (_ | b') i h
    · exact hli.ne_zero i h
    · have h1 := (hc b').apply i
      change ∑ j, g b' i j • base_proof W j = 0 at h
      rw [h, smul_zero, (hc b').apply_zero2] at h1
      exact zero_ne_one h1
  refine ⟨Option s, inferInstance, _, H, fun m i => ⟨hHMem m i, hHNeZero m i⟩, fun b => ?_⟩
  have hCovSpec2 : ∀ m (d : Fin (finrank Ω W) → Ω), IsOrthonormal2 b.1 (ν b) (fun i => d i • H m i) →
      Submodule.span Ω (Set.range fun i => d i • H m i) = W := fun m d h =>
    span_eq_of_linearIndependent_finrank (fun i => W.smul_mem _ (hHMem m i)) h.linear_independent2
  rcases hs b with h | ⟨b', hb', hConjEq10⟩
  · have h' : IsOrthonormal2 b.1 (ν b) fun i => (1 : Fin (finrank Ω W) → Ω) i • H none i := by
      simpa [H] using h
    exact ⟨none, 1, h', hCovSpec2 _ _ h'⟩
  · obtain ⟨γ, hm⟩ := hM.conj N b b' hConjEq10
    have h := orthonormal_of_label_symmetry hN (hg ⟨b', hb'⟩) (hc ⟨b', hb'⟩) γ hm
    exact ⟨some ⟨b', hb'⟩, _, h, hCovSpec2 _ _ h⟩

theorem exists_finset_sup_eq_inv_norm (hM : MeanValueAxioms L t) (hD : AdelicNormProperties L t V V V)
    (hG : ∀ φ : NormalizedPlace L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → IsAdmissiblePlaceFunction (fun b => size2 (φ b)) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k)
    {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} (hW : HasGaloisOrthonormalBasis ν W) {p : V} (hp : p ∈ W)
    (h0 : p ≠ 0) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω,
      ∀ b : NormalizedPlace L t, A.sup b.1 = (ν b p)⁻¹ * max 1 (b.1 t) ^ k := by
  refine hG (fun b => (ν b p)⁻¹) ?_ ?_
  · intro b
    obtain ⟨c, hc, h⟩ := exists_norm_eq_valuation (hW.1 b) hp h0
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, map_inv₀]⟩
  · have h1 := (hD.line ν W p hW hp h0).1
    have h2 := hM.map₂ (fun x _ => -x) _ 0 (by simp) h1 hasFiniteDegreeSteps_zero
    simpa [neg_log_inv] using h2

end integral_generators_exist

theorem integral_generators_exist : IntegralGeneratorsReduction := by
  intro k hG L Ω _ _ _ t h V _ _ ν W hW
  have hM := k.hMoment3 h
  have hD := k.degreeSub.degree L Ω t h V V V
  obtain ⟨hLie5⟩ := k.nonempty_scaled_point h
  obtain ⟨ι, _, r, H, hH, hcov⟩ := integral_generators_exist.exists_finite_adapted_bases hM hD hLie5 hW
  have hNuSmul : ∀ b : NormalizedPlace L t, ∀ (c : Ω), ∀ p ∈ W, ν b (c • p) = b.1 c * ν b p := by
    intro b c p hp
    obtain ⟨r', e', hs', hBasis⟩ := hW.1 b
    exact hBasis.smul c (hs' ▸ hp)
  have hl : ∀ x : ι × Fin r, ∃ k₀ : ℕ, ∀ n ≥ k₀, ∃ A : Finset Ω,
      ∀ b : NormalizedPlace L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => integral_generators_exist.exists_finset_sup_eq_inv_norm hM hD (hG L Ω t h).2.2 hW (hH x.1 x.2).1 (hH x.1 x.2).2
  choose k₀ hk₀ using hl
  refine ⟨Finset.univ.sup k₀, fun n hn => ?_⟩
  have hA : ∀ x : ι × Fin r, ∃ A : Finset Ω,
      ∀ b : NormalizedPlace L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => hk₀ x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  choose A hA using hA
  refine ⟨Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2, fun b => ⟨?_, ?_⟩⟩
  · intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨x, a, ha, rfl⟩ := hq
    refine ⟨W.smul_mem a (hH x.1 x.2).1, ?_⟩
    have hle : b.1 a ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n := by
      rw [← hA x b]; exact Finset.le_sup ha
    obtain ⟨c, hc, hν⟩ := integral_generators_exist.exists_norm_eq_valuation (hW.1 b) (hH x.1 x.2).1 (hH x.1 x.2).2
    have hNonzero : ν b (H x.1 x.2) ≠ 0 := by rw [hν]; exact (Valuation.ne_zero_iff _).mpr hc
    rw [hNuSmul b a _ (hH x.1 x.2).1]
    calc b.1 a * ν b (H x.1 x.2)
        ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n * ν b (H x.1 x.2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max 1 (b.1 t) ^ n := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hNonzero, one_mul]
  · intro v hv2 hvBound
    obtain ⟨m, d, hon, hCovSpec2⟩ := hcov b
    have hd : ∀ i, b.1 (d i) * ν b (H m i) = 1 := fun i => by
      rw [← hNuSmul b _ _ (hH m i).1]; exact hon.apply i
    obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of (e := fun i => d i • H m i) v (hCovSpec2 ▸ hv2)
    have hv' : ν b (∑ i, a i • (d i • H m i)) = Finset.univ.sup fun j => b.1 (a j) := hon a
    have hMaxPowPos : 0 < max 1 (b.1 t) ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    have hai : ∀ i, b.1 (a i) ≤ max 1 (b.1 t) ^ n := fun i => by
      rw [hv'] at hvBound
      exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans hvBound
    have hsup : ∀ i, (A (m, i)).sup b.1 = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      rw [hA (m, i) b, inv_eq_of_mul_eq_one_left (hd i)]
    have hbdNeZero : ∀ i, b.1 (d i) ≠ 0 := fun i h => by simpa [h] using hd i
    have hpos : ∀ i, b.1 (d i) * max 1 (b.1 t) ^ n ≠ 0 := fun i => mul_ne_zero (hbdNeZero i) hMaxPowPos.ne'
    have hα : ∀ i, ∃ α ∈ A (m, i), b.1 α = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      have hNonzero : (A (m, i)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h' := hsup i
        rw [h, Finset.sup_empty] at h'
        exact hpos i h'.symm
      obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_sup _ hNonzero b.1
      exact ⟨α, hα, he ▸ hsup i⟩
    choose α hAlphaAux hAlphaSpec8 using hα
    have hα0 : ∀ i, α i ≠ 0 := fun i h => by
      have h' := hAlphaSpec8 i
      rw [h, map_zero] at h'
      exact hpos i h'.symm
    refine ⟨fun q => ∑ i, if q = α i • H m i then a i * d i / α i else 0, fun q => ?_, ?_⟩
    · apply Valuation.map_sum_le
      intro i _
      split_ifs
      · rw [map_div₀, map_mul, hAlphaSpec8 i, mul_comm (b.1 (a i)), mul_div_mul_left _ _ (hbdNeZero i),
          div_le_iff₀ hMaxPowPos, one_mul]
        exact hai i
      · simp
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : α i • H m i ∈ Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2 :=
        Finset.mem_biUnion.mpr ⟨(m, i), Finset.mem_univ _, Finset.mem_image.mpr ⟨α i, hAlphaAux i, rfl⟩⟩
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hα0 i)]

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
