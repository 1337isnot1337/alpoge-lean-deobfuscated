/- Reading edition
Combines affine covers, bounded torsion values and field invariance to derive a computable
bound on projective presentation size and logarithmic height.
-/

import P.Periods.S.SemilinearActionOnLatticeThetaFunctions
import P.Periods.T.ThetaTranslateSpanAndModelExistence
import P.Periods.I.ImportedModelVanishingTransfer
import P.Periods.B.BoundedHeightInvariantSeparation
import P.Periods.T.TorsionGaloisActionOnModels
import P.Periods.E.EffectivePolarizationToAffineCovers
import P.Periods.T.TorsionFieldsAndThetaHeightTransfer

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K Height Module

def presentationTorsionLevel (b k : ℕ) : ℕ := 16 * k * relationDegree2 b (16 * k) * k

def degreeHeightBound2 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ relationDegree2 b (16 * k)) ^ 2 *
    (nestedBound3 B (relationDegree2 b (16 * k) * nestedBound3 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + relationDegree2 b (16 * k) + nestedBound3 B B * n + n

theorem theta_dimension_bound_mono {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : relationDegree2 g N ≤ relationDegree2 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : ComplexSubfield} [NumberField K]

theorem mem_embedding_range_of_fixed (e : AlgNumbers →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K AlgNumbers)).range := by
  obtain ⟨w, rfl⟩ := exists_preimage_of_isAlgebraic e hz
  refine ⟨⟨w, Hypotheses.mem_base_of_galois_fixed fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem bounded_encoding_of_logHeight_le (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    HasBoundedPolynomialRoot (3 ^ H) (boundedIntLists ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := exists_bounded_annihilating_list i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact mul_height_le_three_pow_of_log_height (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem UniformizationData.IsUniformizedBy.bounded_presentation_of_torsion_values (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement) {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
    {g k b n B : ℕ} {F : UniformizationData A e g} {X : ThetaCoverData g k _ _} (cover : F.IsUniformizedBy X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.IsAdmissible15 (presentationTorsionLevel g k) B ω)
    (low : ∀ b, X.AlgebraicBounded (presentationTorsionLevel g k) B (c • X.val_translate b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (presentationTorsionLevel g k • x) = 0 → σ (c * X.val_translate b x) = c * X.val_translate b x) :
    HasBoundedProjectivePresentation (degreeHeightBound2 b n k B) (logHeight₁ · ≤ degreeHeightBound2 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : presentationTorsionLevel g k ≠ 0 := by
    unfold presentationTorsionLevel relationDegree2
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := ThetaCoverData.exists_bounded_invariant_system M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_importedModel
  obtain ⟨A', ch, iso, origin, points⟩ := exists_model_of_compatible_data frames linear cover s model fun i => (hψ i).hTorsionAlg
  have zero : X.map (presentationTorsionLevel g k • 0) = 0 := by simp
  choose o ho using fun i => mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).isAlgebraic2 fun σ => by
    simpa using s.galois_one σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := theta_dimension_bound_mono (N := 16 * k) (by omega) hg
  have value (v : (Fin (relationDegree2 g (16 * k)) → Fin m) → K) (y : Fin m → AlgNumbers) :
      e (∑ μ, (v μ : AlgNumbers) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K AlgNumbers) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine HasBoundedProjectivePresentation.of_isomorphic ⟨m, by unfold degreeHeightBound2; omega, relationDegree2 g (16 * k),
    by unfold degreeHeightBound2; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K AlgNumbers) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ degreeHeightBound2 b n k B}, origin _ (funext ho), fun i => ?_, fun _ hWitness => hWitness.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (LowHeight.logHeight_le2 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (nestedBound3 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, degreeHeightBound2]
    omega
  · rintro ⟨z, a, hz⟩ v hWitness
    obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, hWitness.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_homogeneous_chart_numerator s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, hWitness⟩ := s.exists_bounded_height_relation M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgNumbers))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (hWitness μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, degreeHeightBound2, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold nestedBound3
      gcongr

attribute [local irreducible] Computable in
theorem computable_presentation_bound {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => degreeHeightBound2 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = relationDegree2 (b n) (16 * k n) :=
    ⟨_, by unfold relationDegree2; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = nestedBound3 (B n) (B n) :=
    ⟨_, by unfold nestedBound3; fun_prop, fun _ => rfl⟩
  simp only [degreeHeightBound2, ← e, ← e']
  unfold nestedBound3
  fun_prop

attribute [local irreducible] Computable in
theorem effective_projective_presentation_bound {β : ℕ → ℕ} (hβ : Computable β) (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement)
    (covers : UniformTorsionCoverBound β) (exists_bounded_split_torsion_values : ComputableThetaValueHeights β) : EffectiveProjectivePresentationBound β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, exists_bounded_split_torsion_values⟩ := exists_bounded_split_torsion_values
  have h₁ : Computable fun n => presentationTorsionLevel (β n) (k n).factorial := by
    unfold presentationTorsionLevel relationDegree2
    fun_prop
  have h₂ : Computable fun n => B n (presentationTorsionLevel (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = degreeHeightBound2 (β n) n (k n).factorial (B n (presentationTorsionLevel (β n) (k n).factorial)) :=
    ⟨_, computable_presentation_bound hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computable_height_coefficient_lists.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_bounded_split_torsion_values n (presentationTorsionLevel (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (presentationTorsionLevel (dim A) (k n).factorial) X (by unfold presentationTorsionLevel relationDegree2; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have hEmb {x : K} := bounded_encoding_of_logHeight_le (H := H n) (x := x) (e.comp (algebraMap K AlgNumbers))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.bounded_presentation_of_torsion_values frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => hEmb (s₂ i), fun Q hQ μ => hEmb (s₃ Q hQ μ), s₄⟩

end PeriodLatticeRealization
