/- Reading edition
Combines rational weighted polynomial relations and transformed Eisenstein expansions to
constrain the shear eigenvalue of a weight-two cusp form with integral coefficients.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions
public import P.Consequences.Q.QExpansionAlgebra

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open ArithmeticResults.QExpansions

private noncomputable def eisensteinValueTriple (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def rationalEisensteinSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma eisenstein_has_rational_q_expansion {k : ℕ} (hk : 3 ≤ k) (hkBound6 : Even k) :
    HasQExpansion 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (rationalEisensteinSeries k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk hkBound6 m]
  simp only [rationalEisensteinSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma exists_rational_cusp_square_relation (hwAux7 : WeightFourEisensteinRepresentation) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (exists_model_with_given_periods : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = exists_model_with_given_periods n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * restrictedEisensteinSeries M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple (fun τ => κ * restrictedEisensteinSeries M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple (fun τ => κ * restrictedEisensteinSeries M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (eisensteinValueTriple (fun τ => κ * restrictedEisensteinSeries M τ) τ) := by
  classical
  set hgLe2 : ℍ → ℂ := fun τ => κ * restrictedEisensteinSeries M τ with hGrowth5
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨hTauNeZero, hTauNonneg⟩, hrel⟩ := hwAux7 M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![rationalEisensteinSeries 4, rationalEisensteinSeries 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set seriesRat : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk exists_model_with_given_periods) with hDivCancel
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have hQSpec24 : ∀ i, HasQExpansion 1 (fun τ => eisensteinValueTriple hgLe2 τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact eisenstein_has_rational_q_expansion (k := 4) (by norm_num) (by decide)
    · exact eisenstein_has_rational_q_expansion (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [eisensteinValueTriple, Q, ι, PowerSeries.coeff_map, hgLe2] using hG τ
  have hgexp : HasQExpansion 1 (g : ℍ → ℂ) (ι seriesRat) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [seriesRat, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, HasQExpansion 1 (fun τ => mono α (eisensteinValueTriple hgLe2 τ)) (ι (mono α Q)) := by
    intro α
    rw [map_mono2]
    exact HasQExpansion.mono one_pos hQSpec24 α
  have hSumBound10 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      HasQExpansion 1 (fun τ => ∑ α ∈ u, e α * mono α (eisensteinValueTriple hgLe2 τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => hasQExpansion_sum u _ _ fun α _ => (hmono α).const_mul2 (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, restrictedEisensteinSeries M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (eisensteinValueTriple hgLe2 τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, eisensteinValueTriple, hgLe2, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have hSeriesSpec : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι seriesRat * ι seriesRat) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine HasQExpansion.unique2 one_pos ((hSumBound10 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert hSumBound10 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have hCoeffBound : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (seriesRat * seriesRat)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) hSeriesSpec
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have hNonneg : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply hTauNonneg
    rw [heval A hTauNeZero]
    have h1 := hSumBound10 A.support c hTauNeZero
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (eisensteinValueTriple hgLe2 hTauNeZero)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, hnNonneg⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact hNonneg (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with hWitness
  have hNz2 : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using hnNonneg
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact hNz2 ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have hPhiMulRat : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have hSumFactor : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (seriesRat * seriesRat)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (hCoeffBound n)
    simp only [map_sum, hPhiMulRat] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : HasQExpansion 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert hSumBound10 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (HasQExpansion.eq_zero_of_zero one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, hPhiMulRat, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (hSumBound10 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := hSumBound10 B.support (fun β => (b β : ℂ))
    have hProdAux : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι seriesRat * ι seriesRat) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι hSumFactor
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [hProdAux] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma weighted_monomial_sum_scale (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mono_weighted_scale, hs α hα]
  ring

private lemma full_modular_form_transform {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma eisenstein_triple_transform (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    eisensteinValueTriple G (γ • τ) = ![denom γ τ ^ 4 * eisensteinValueTriple (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * eisensteinValueTriple (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * eisensteinValueTriple (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := full_modular_form_transform ModularForm.E₄ γ τ
  have h6 := full_modular_form_transform ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 h6 hG
  ext m
  fin_cases m
  · simpa [eisensteinValueTriple] using h4
  · simpa [eisensteinValueTriple] using h6
  · simp only [eisensteinValueTriple, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma transform_cusp_square_relation (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (eisensteinValueTriple G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (eisensteinValueTriple (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have hgTau : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at hgTau
  rw [eisenstein_triple_transform, weighted_monomial_sum_scale s a k hs, weighted_monomial_sum_scale t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 hgTau
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at hgTau
  have hGTransform : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [hgTau]
    field_simp
  rw [hGTransform] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma shear_pow_relation_and_nonvanishing {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] lowerUnipotent3 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (eisensteinValueTriple G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple (G ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (eisensteinValueTriple (G ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple (G ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (lowerUnipotent3 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨transform_cusp_square_relation g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, hTauHalf⟩
  refine ⟨(lowerUnipotent3 N ^ i)⁻¹ • τ₀, fun h0 => hTauHalf ?_⟩
  have := eisenstein_triple_transform G (lowerUnipotent3 N ^ i) ((lowerUnipotent3 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, weighted_monomial_sum_scale s a k hs, h0, mul_zero]

private lemma monomial_sum_has_q_expansion {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : HasQExpansion h ModularForm.E₄ (c 0)) (h1 : HasQExpansion h ModularForm.E₆ (c 1))
    (h2 : HasQExpansion h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    HasQExpansion h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (eisensteinValueTriple G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine hasQExpansion_sum s _ _ fun α _ => ?_
  have hF : ∀ j, HasQExpansion h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((HasQExpansion.mono hh hF α).const_mul2 (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem shear_eigenvalue_from_expansions : ShearEigenvalueConstraintReduction := by
  intro hwAux7 hExp M h _ g b t hhAux3 hRewrite4 hg0 hb hShearEq u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := hExp
  obtain ⟨bG, r, hG, hS⟩ := hE M h hhAux3 (by omega)
  have hFiveLeM : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, scaleK, k, hs, ht, hNonzero, hrel⟩ := exists_rational_cusp_square_relation hwAux7 hFiveLeM g b hb κ hκ bG hG
  set N := M / h with hN
  set IsSpecializationGraph : ℍ → ℂ := fun τ => κ * restrictedEisensteinSeries M τ with hGf
  have hMemR5 : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have hSlashApply : ∀ (i : ℕ) (τ : ℍ), (IsSpecializationGraph ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) τ =
      κ * (restrictedEisensteinSeries M ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) τ := by
    intro i τ
    have : IsSpecializationGraph = κ • restrictedEisensteinSeries M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have hSSpec8 : ∀ i : ℕ, i.Coprime h → HasQExpansion h (IsSpecializationGraph ∣[(4 : ℤ)] (lowerUnipotent3 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, hSlashApply, PowerSeries.coeff_mk] using hS i hi τ
  let JacobianCertificateFormulas : PowerSeries ℚ := expand2 h (rationalEisensteinSeries 4)
  let Specialization9 : PowerSeries ℚ := expand2 h (rationalEisensteinSeries 6)
  have hEAux2 : HasQExpansion h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) JacobianCertificateFormulas) := by
    simpa [JacobianCertificateFormulas, map_dilate] using (eisenstein_has_rational_q_expansion (k := 4) (by norm_num) (by decide)).expand2 hpos
  have hEBound16 : HasQExpansion h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) Specialization9) := by
    simpa [Specialization9, map_dilate] using (eisenstein_has_rational_q_expansion (k := 6) (by norm_num) (by decide)).expand2 hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : HasQExpansion 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let centralizerAlgebra : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have hAbsAux : PowerSeries.map (algebraMap ℚ ℂ) centralizerAlgebra = qExpansion 1 g := by
    ext n
    simp [centralizerAlgebra, hb]
  let squareSeriesRat : PowerSeries ℚ := expand2 h (centralizerAlgebra * centralizerAlgebra)
  let squareSeriesComplex : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) squareSeriesRat
  have hg2 : HasQExpansion h (fun τ => g τ ^ 2) squareSeriesComplex := by
    have := ((hg1.mul one_pos hg1).expand2 hpos).congr fun τ => (sq (g τ)).symm
    simpa [squareSeriesComplex, squareSeriesRat, map_dilate, hAbsAux] using this
  have hGSq : squareSeriesComplex ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [squareSeriesComplex, squareSeriesRat, map_dilate, map_mul, hAbsAux]
    exact dilate_ne_zero hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) JacobianCertificateFormulas, PowerSeries.map (algebraMap ℚ ℂ) Specialization9,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (scaleK β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * squareSeriesComplex -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨hSumZero3, -⟩ := shear_pow_relation_and_nonvanishing g IsSpecializationGraph (ZMod.stdAddChar t) hShearEq s tt a scaleK k hs ht hrel i
    have hIntegrable := hSSpec8 i hcop
    subst hi
    have hX := monomial_sum_has_q_expansion (c := V w) hMemR5 hEAux2 hEBound16 hIntegrable s a
    have hY := monomial_sum_has_q_expansion (c := V w) hMemR5 hEAux2 hEBound16 hIntegrable tt scaleK
    have hzAux : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := hasQExpansion_const2 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [hzAux] at hc
    have imported_bound_spec := ((hX.mul hMemR5 hc).mul hMemR5 hg2).sub2 hY
    have h0 : HasQExpansion h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * squareSeriesComplex -
          Y w) :=
      imported_bound_spec.congr fun τ => by
        have := hSumZero3 τ
        rw [hzAux] at this
        rw [this, sub_self]
    exact HasQExpansion.eq_zero_of_zero hMemR5 h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let Vbase : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP JacobianCertificateFormulas, CP Specialization9, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α Vbase) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP squareSeriesRat -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (scaleK β)) * mono β Vbase
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have hEvalC2 : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have hEvalV : ∀ w, (fun j => ev w (Vbase j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact hEvalC2 w JacobianCertificateFormulas
    · exact hEvalC2 w Specialization9
    · ext n
      simp only [ev, Vbase, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, sum_std_add_char_pow_eq_sum_inv_mul]
  have hRealization : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * squareSeriesComplex - Y w := by
    intro w
    have hEvalConst3 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have hEvalFix : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, map_mono2, hEvalV, hEvalC2, hEvalConst3, hEvalFix, X, Y, squareSeriesComplex]
  have hEventually5 : ev 1 Φ = 0 := by
    rw [hRealization]
    simpa using hB 1
  have hEval20 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) hEventually5
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact aeval_root_of_unity_galois h1 w
  have key := (hRealization u).symm.trans (hEval20 u)
  have hRatioLe5 := hB u
  have hNondeg2 : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := shear_pow_relation_and_nonvanishing g IsSpecializationGraph (ZMod.stdAddChar t) hShearEq s tt a scaleK k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨hRate, hτ1⟩ := hne' hNonzero
    exact (monomial_sum_has_q_expansion (c := V u) hMemR5 hEAux2 hEBound16 (hSSpec8 _ (ZMod.val_coe_unit_coprime _)) s a).ne_zero_of_apply_ne_zero
      hτ1
  have hdiff : X u * squareSeriesComplex * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - hRatioLe5
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero hNondeg2 hGSq)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end ArithmeticResults
