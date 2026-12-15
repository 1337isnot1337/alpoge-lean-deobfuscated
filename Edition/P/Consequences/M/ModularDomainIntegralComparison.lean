/- Reading edition
Uses the null boundary of the modular fundamental domain and uniqueness of interior orbit
representatives to combine estimates for squared norm integrals.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma volume_vertical_line_eq_zero (t : ℝ) : volume {z : ℂ | z.re = t} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) =
      {z : ℂ | z.re = t} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma volume_fd_diff_fdo_eq_zero :
    volume (((↑) : ℍ → ℂ) '' ModularGroup.fd \ (↑) '' ModularGroup.fdo) = 0 := by
  rw [ModularGroup.coe_fd, ModularGroup.coe_fdo]
  refine measure_mono_null (t := Metric.sphere (0 : ℂ) 1 ∪
    ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)})) ?_ ?_
  · rintro z ⟨⟨hzIn, hn, hzCond⟩, hnot⟩
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnot
    rcases eq_or_lt_of_le hn with h | h
    · left; simp [h.symm]
    · right
      have h2 : |z.re| = 1 / 2 := le_antisymm hzCond (hnot hzIn h)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h2 with h3 | h3
      · left; exact h3
      · right; exact h3
  · exact measure_union_null (Measure.addHaar_sphere volume 0 1)
      (measure_union_null (volume_vertical_line_eq_zero _) (volume_vertical_line_eq_zero _))

private lemma norm_sq_integral_fdo_eq_fd (g : ℍ → ℂ) : squareNormIntegral g ModularGroup.fdo = squareNormIntegral g ModularGroup.fd := by
  unfold squareNormIntegral
  refine setLIntegral_congr (ae_eq_set.mpr ⟨?_, volume_fd_diff_fdo_eq_zero⟩)
  rw [Set.sdiff_eq_empty.mpr (Set.image_mono ModularGroup.fdo_subset_fd)]
  exact measure_empty

private lemma interior_orbit_representatives_unique {M : ℕ} {σ₁ σ₂ : SL(2, ℤ) ⧸ Gamma0 M} {τ₁ τ₂ : ℍ}
    (h₁ : τ₁ ∈ ModularGroup.fdo) (h₂ : τ₂ ∈ ModularGroup.fdo)
    (h : (Quotient.mk'' ((σ₁.out)⁻¹ • τ₁) : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) =
      Quotient.mk'' ((σ₂.out)⁻¹ • τ₂)) : σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)
  rw [Subgroup.smul_def] at hγ
  set g : SL(2, ℤ) := σ₁.out * (γ : SL(2, ℤ)) * (σ₂.out)⁻¹ with hg
  have hSmulEq : g • τ₂ = τ₁ := by
    simp only [g, mul_smul, hγ, smul_inv_smul]
  have hg₁ : g • τ₂ ∈ ModularGroup.fdo := hSmulEq ▸ h₁
  have hτ : τ₁ = τ₂ := by
    have := ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo h₂ hg₁
    rw [hSmulEq] at this; exact this.symm
  refine ⟨?_, hτ⟩
  have hconj : (σ₁.out)⁻¹ * σ₂.out = (γ : SL(2, ℤ)) * ((σ₂.out)⁻¹ * g⁻¹ * σ₂.out) := by
    simp only [g]; group
  have hmid : (σ₂.out)⁻¹ * g⁻¹ * σ₂.out ∈ Gamma0 M := by
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo h₂ hg₁ with h1 | h1
    · rw [h1]; simp
    · rw [h1, CongruenceSubgroup.Gamma0_mem]; simp
  have hmem : (σ₁.out)⁻¹ * σ₂.out ∈ Gamma0 M := hconj ▸ (Gamma0 M).mul_mem γ.2 hmid
  have := (QuotientGroup.eq (s := Gamma0 M)).mpr hmem
  simpa using this

theorem modular_integral_comparison : PeriodEstimateOfDegreeBound := by
  intro hE hA hL hT hI M f a c D L hM hc ha hf hP hD
  obtain ⟨D', hD', hle⟩ := hI M f a c L hM hc ha hf hP
  have hDEq : D' = D := by
    have := hD'.symm.trans hD
    exact_mod_cast this
  rw [hDEq] at hle
  refine le_antisymm hle ?_
  obtain ⟨-, hEProp, -, -⟩ := hE M f a hM hf
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  have : Countable (SL(2, ℤ) ⧸ Gamma0 M) := Quotient.countable
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 with hKDef
  have hK : 0 ≤ K := by positivity
  set H : Set ℂ := {z | 0 < z.im} with hHDef
  have hOpenH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set S : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fdo with hS4
  have hSOpen : IsOpen S := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo
  have hSSubH : S ⊆ H := by
    rintro _ ⟨t, -, rfl⟩
    exact t.im_pos
  set G : (SL(2, ℤ) ⧸ Gamma0 M) → ℂ → ℂ :=
    fun σ z => (c : ℂ) * eichlerIntegral a ((σ.out)⁻¹ • ofComplex z) with hGEq2
  have hG : ∀ σ, ∀ z ∈ H, HasDerivAt (G σ)
      ((c : ℂ) * (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z))) z := by
    intro σ z hz
    have h := (hEProp (σ.out)⁻¹ ⟨z, hz⟩).const_mul (c : ℂ)
    rw [ofComplex_apply_of_im_pos hz]
    exact h
  have hdiff : ∀ σ, DifferentiableOn ℂ (G σ) H :=
    fun σ z hz => (hG σ z hz).differentiableAt.differentiableWithinAt
  set U : (SL(2, ℤ) ⧸ Gamma0 M) → Set ℂ := fun σ => H ∩ deriv (G σ) ⁻¹' {0}ᶜ with hUDef2
  have hUopen : ∀ σ, IsOpen (U σ) := fun σ =>
    ((hdiff σ).analyticOnNhd hOpenH).deriv.continuousOn.isOpen_inter_preimage hOpenH
      isOpen_compl_singleton
  set s : (SL(2, ℤ) ⧸ Gamma0 M) → Set ℂ := fun σ => S ∩ U σ with hsDef
  have hMeasCount : ∀ σ, AEMeasurable (fun w : ℂ => ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 :=
    fun σ => hA (G σ) (U σ) (s σ) (hUopen σ) ((hdiff σ).mono Set.inter_subset_left)
      Set.inter_subset_right (hSOpen.inter (hUopen σ)).measurableSet
      (Set.countable_empty.mono fun z hz => (hz.1.2 hz.2).elim)
  set n : ℂ → ℝ≥0∞ := fun w => ∑' σ, ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞) with hnEq2
  have hn : AEMeasurable n := AEMeasurable.tsum fun σ => (hMeasCount σ).1
  have hbound : ∀ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ D := by
    intro w
    set A : Set (L.lattice × (SL(2, ℤ) ⧸ Gamma0 M) × ℂ) :=
      {x | x.2.2 ∈ s x.2.1 ∩ G x.2.1 ⁻¹' {w + x.1}} with hADef
    have hsum : ∑' l : L.lattice, n (w + l) = (A.encard : ℝ≥0∞) := by
      have e1 : (A.encard : ℝ≥0∞) = ∑' x, A.indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [← ENNReal.tsum_set_one]; exact tsum_subtype A (fun _ => (1 : ℝ≥0∞))
      rw [e1, ENNReal.tsum_prod']
      refine tsum_congr fun l => ?_
      rw [ENNReal.tsum_prod']
      show ∑' σ, ((s σ ∩ G σ ⁻¹' {w + l}).encard : ℝ≥0∞) = _
      refine tsum_congr fun σ => ?_
      have e2 : ((s σ ∩ G σ ⁻¹' {w + l}).encard : ℝ≥0∞) =
          ∑' z, (s σ ∩ G σ ⁻¹' {w + l}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
        rw [← ENNReal.tsum_set_one]; exact tsum_subtype _ (fun _ => (1 : ℝ≥0∞))
      rw [e2]
      rfl
    rw [hsum]
    have hO : A.encard ≤ eichlerFiberDegree (Gamma0 M) a c L := by
      refine le_trans ?_ (le_iSup (fun w : ℂ => {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * eichlerIntegral a τ - w ∈ L.lattice}.encard) w)
      refine Set.encard_le_encard_of_injOn
        (f := fun x => (Quotient.mk'' ((x.2.1.out)⁻¹ • ofComplex x.2.2) :
          MulAction.orbitRel.Quotient (Gamma0 M) ℍ)) ?_ ?_
      · rintro ⟨l, σ, z⟩ ⟨-, hzMem2⟩
        refine ⟨_, rfl, ?_⟩
        have h1 : G σ z = w + l := hzMem2
        simp only [hGEq2] at h1
        rw [h1, add_sub_cancel_left]
        exact l.2
      · rintro ⟨l₁, σ₁, z₁⟩ ⟨⟨hz₁, -⟩, hG₁⟩ ⟨l₂, σ₂, z₂⟩ ⟨⟨hz₂, -⟩, hG₂⟩ heq
        obtain ⟨t₁, ht₁, rfl⟩ := hz₁
        obtain ⟨t₂, ht₂, rfl⟩ := hz₂
        simp only [ofComplex_apply] at heq
        obtain ⟨rfl, rfl⟩ := interior_orbit_representatives_unique ht₁ ht₂ heq
        have h1 : G σ₁ t₁ = w + l₁ := hG₁
        have h2 : G σ₁ t₁ = w + l₂ := hG₂
        have : l₁ = l₂ := Subtype.ext (add_left_cancel (h1.symm.trans h2))
        rw [this]
    rw [hD] at hO
    calc (A.encard : ℝ≥0∞) ≤ ((D : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hO
      _ = D := by simp
  have hDerivNormSq : ∀ σ, ∀ z ∈ H, ‖deriv (G σ) z‖ₑ ^ 2 =
      ENNReal.ofReal K * ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ₑ ^ 2 := by
    intro σ z hz
    rw [(hG σ z hz).deriv, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul hK]
    congr 1
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hKDef]
    ring
  have hLintegral : ∀ σ, ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 =
      ENNReal.ofReal K * squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fdo := by
    intro σ
    have hIntegralZero : ∫⁻ z in S \ U σ, ‖deriv (G σ) z‖ₑ ^ 2 = 0 := by
      rw [setLIntegral_congr_fun (hSOpen.measurableSet.diff (hUopen σ).measurableSet)
        (g := fun _ => 0) ?_]
      · simp
      · rintro z ⟨hzS, hzNotU⟩
        have h0 : deriv (G σ) z = 0 := by
          by_contra hNonzero
          exact hzNotU ⟨hSSubH hzS, hNonzero⟩
        simp [h0]
    calc ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 = ∫⁻ z in S, ‖deriv (G σ) z‖ₑ ^ 2 := by
          rw [← lintegral_inter_add_sdiff _ S (hUopen σ).measurableSet, hIntegralZero, add_zero]
      _ = ∫⁻ z in S, ENNReal.ofReal K *
            ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ₑ ^ 2 :=
          setLIntegral_congr_fun hSOpen.measurableSet fun z hz => hDerivNormSq σ z (hSSubH hz)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have hint : ∫⁻ w, n w = ENNReal.ofReal K * ENNReal.ofReal (peterssonNormSquared f) := by
    rw [lintegral_tsum fun σ => (hMeasCount σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ => ?_
    rw [(hMeasCount σ).2, hLintegral σ, norm_sq_integral_fdo_eq_fd]
  have hBoundAE := (hL L n (D : ℝ≥0∞) hn).2.1 (Filter.Eventually.of_forall hbound)
  have hIntEq := (hL L n (D : ℝ≥0∞) hn).2.2
  rw [hint, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hBoundAE
  rcases ENNReal.ofReal_le_ofReal_iff'.mp hBoundAE with h | h
  · exact h
  · exact h.trans (mul_nonneg (Nat.cast_nonneg _) hIntEq.le)

end ArithmeticResults
