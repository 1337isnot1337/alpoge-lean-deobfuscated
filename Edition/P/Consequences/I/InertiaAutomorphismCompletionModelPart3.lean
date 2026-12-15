/- Reading edition
Studies automorphisms preserving a discrete valuation, proving logarithmic valuation
identities and invariance, then embeds an inertia automorphism into a complete ultrametric
field where it is isometric, near the identity, and of finite order.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

section Valuation

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma log_valuation_sign_iff_of_preserves_integers {τ : L ≃+* L}
    (hτ : ∀ x, w.valuation L (τ x) ≤ 1 ↔ w.valuation L x ≤ 1) {x : L} (hx : x ≠ 0) :
    (WithZero.log (w.valuation L (τ x)) ≤ 0 ↔ WithZero.log (w.valuation L x) ≤ 0) ∧
      (0 ≤ WithZero.log (w.valuation L (τ x)) ↔ 0 ≤ WithZero.log (w.valuation L x)) := by
  have hTauEstimate : τ x ≠ 0 := by simpa using hx
  have h0 : ∀ y : L, y ≠ 0 → (WithZero.log (w.valuation L y) ≤ 0 ↔ w.valuation L y ≤ 1) :=
    fun y hy => by
      rw [WithZero.log_le_iff_le_exp ((w.valuation L).ne_zero_iff.mpr hy)]
      simp
  have h1 : ∀ y : L, y ≠ 0 → (0 ≤ WithZero.log (w.valuation L y) ↔ w.valuation L y⁻¹ ≤ 1) :=
    fun y hy => by
      rw [← h0 _ (inv_ne_zero hy), map_inv₀, WithZero.log_inv, Left.neg_nonpos_iff]
  refine ⟨by rw [h0 _ hTauEstimate, h0 _ hx, hτ], ?_⟩
  rw [h1 _ hTauEstimate, h1 _ hx, ← map_inv₀, hτ]

private lemma log_valuation_zpow (x : L) (m : ℤ) :
    WithZero.log (w.valuation L (x ^ m)) = m * WithZero.log (w.valuation L x) := by
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]

private lemma log_valuation_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    WithZero.log (w.valuation L (x * y)) =
      WithZero.log (w.valuation L x) + WithZero.log (w.valuation L y) := by
  rw [map_mul, WithZero.log_mul ((w.valuation L).ne_zero_iff.mpr hx)
    ((w.valuation L).ne_zero_iff.mpr hy)]

private lemma log_valuation_map_eq_scaled {τ : L ≃+* L}
    (hτ : ∀ x, w.valuation L (τ x) ≤ 1 ↔ w.valuation L x ≤ 1) {t : L}
    (ht : w.valuation L t = WithZero.exp (-1 : ℤ)) {x : L} (hx : x ≠ 0) :
    WithZero.log (w.valuation L (τ x)) =
      -WithZero.log (w.valuation L (τ t)) * WithZero.log (w.valuation L x) := by
  have hPos12 : t ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← ht, h, map_zero])
  set m := WithZero.log (w.valuation L x)
  have hy : x * t ^ m ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hPos12)
  have hlog : WithZero.log (w.valuation L (x * t ^ m)) = 0 := by
    rw [log_valuation_mul hx (zpow_ne_zero _ hPos12), log_valuation_zpow, ht, WithZero.log_exp]
    ring
  have hTau2 := log_valuation_sign_iff_of_preserves_integers hτ hy
  rw [hlog] at hTau2
  have h0 : WithZero.log (w.valuation L (τ (x * t ^ m))) = 0 :=
    le_antisymm (hTau2.1.mpr le_rfl) (hTau2.2.mpr le_rfl)
  have hTauEstimate : τ x ≠ 0 := by simpa using hx
  have hTauAux14 : τ t ≠ 0 := by simpa using hPos12
  rw [map_mul, map_zpow₀, log_valuation_mul hTauEstimate (zpow_ne_zero _ hTauAux14),
    log_valuation_zpow (τ t)] at h0
  linarith

private lemma valuation_map_eq_of_preserves_integers {τ : L ≃+* L}
    (hτ : ∀ x, w.valuation L (τ x) ≤ 1 ↔ w.valuation L x ≤ 1) (x : L) :
    w.valuation L (τ x) = w.valuation L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hτ' : ∀ x, w.valuation L (τ.symm x) ≤ 1 ↔ w.valuation L x ≤ 1 := fun x => by
    rw [← hτ, RingEquiv.apply_symm_apply]
  obtain ⟨t, ht⟩ := w.valuation_exists_uniformizer L
  have hPos12 : t ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← ht, h, map_zero])
  have hab := log_valuation_map_eq_scaled hτ ht (x := τ.symm t) (by simpa using hPos12)
  rw [RingEquiv.apply_symm_apply, ht, WithZero.log_exp] at hab
  have hneg := (log_valuation_sign_iff_of_preserves_integers hτ hPos12).2
  rw [ht, WithZero.log_exp] at hneg
  have ha : WithZero.log (w.valuation L (τ t)) < 0 := by
    by_contra h
    exact absurd (hneg.mp (not_lt.mp h)) (by norm_num)
  have hA7 : WithZero.log (w.valuation L (τ t)) = -1 := by
    have := Int.eq_one_of_mul_eq_one_right (a := -WithZero.log (w.valuation L (τ t)))
      (b := -WithZero.log (w.valuation L (τ.symm t))) (by linarith) (by linear_combination hab)
    omega
  have hx' := log_valuation_map_eq_scaled hτ ht hx
  rw [hA7, neg_neg, one_mul] at hx'
  rw [← WithZero.exp_log ((w.valuation L).ne_zero_iff.mpr hx),
    ← WithZero.exp_log ((w.valuation L).ne_zero_iff.mpr (by simpa using hx : τ x ≠ 0)), hx']

private lemma valuation_map_eq_of_inertia {F : Type} [Field F] [Algebra F L]
    [FiniteDimensional F L] {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt2 w σ) (x : L) :
    w.valuation L (σ x) = w.valuation L x := by
  have h1 : ∀ y, w.valuation L y ≤ 1 → w.valuation L (σ y) ≤ 1 := fun y hy => by
    have := (w.valuation L).map_add_le (hσ y hy).le hy
    rwa [sub_add_cancel] at this
  have hk : ∀ (k : ℕ) y, w.valuation L y ≤ 1 → w.valuation L ((σ ^ k) y) ≤ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun y hy => by rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h1 y hy)
  refine valuation_map_eq_of_preserves_integers (τ := σ.toRingEquiv) (fun y => ⟨fun hy => ?_, h1 y⟩) x
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have := hk k _ hy
  have hSigma8 : σ ^ k * σ = 1 := by rw [← pow_succ, ← Nat.succ_eq_add_one, ← hk', pow_orderOf_eq_one]
  change w.valuation L ((σ ^ k * σ) y) ≤ 1 at this
  rwa [hSigma8] at this

private lemma valuation_pow_norm_sub_lt_one {y : L} (hy : w.valuation L y ≤ 1) :
    w.valuation L (y ^ Ideal.absNorm w.asIdeal - y) < 1 := by
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer hy 1
  rw [Units.val_one] at ha
  set q := Ideal.absNorm w.asIdeal with hq
  have hA7 : w.valuation L (algebraMap (𝓞 L) L a) ≤ 1 := w.valuation_le_one a
  have hmem : a ^ q - a ∈ w.asIdeal := by
    have := w.isMaximal
    let := Ideal.Quotient.field w.asIdeal
    have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq, map_pow, hq, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 : w.valuation L (algebraMap (𝓞 L) L a ^ q - algebraMap (𝓞 L) L a) < 1 := by
    rw [← map_pow, ← map_sub]
    exact (w.valuation_lt_one_iff_mem _).mpr hmem
  have h3 : w.valuation L (y ^ q - algebraMap (𝓞 L) L a ^ q) < 1 := by
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (⟨y, hy⟩ : (w.valuation L).integer) ⟨_, hA7⟩ q
    have hd' : y ^ q - algebraMap (𝓞 L) L a ^ q = (y - algebraMap (𝓞 L) L a) * d :=
      congrArg Subtype.val hd
    rw [hd', map_mul, Valuation.map_sub_swap]
    exact mul_lt_one_of_lt_of_le ha d.2
  have := (w.valuation L).map_add_lt ((w.valuation L).map_add_lt h3 h2) ha
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

end Valuation

section Completion

private lemma exists_completion_with_isometric_extension {E : Type} [Field E] (a : AbsoluteValue E ℝ)
    (hu : IsNonarchimedean a) (hnt : ∃ x, 1 < a x) (τ : E ≃+* E) (hτ : ∀ x, a (τ x) = a x) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K) (_ : IsUltrametricDist K)
      (ι : E →+* K) (restrictHom2 : K ≃+* K), DenseRange ι ∧ (∀ y, ‖ι y‖ = a y) ∧
      (∀ y, restrictHom2 (ι y) = ι (τ y)) ∧ ∀ x, ‖restrictHom2 x‖ = ‖x‖ := by
  let : NormedField E := a.toNormedField
  have hn : ∀ x : E, ‖x‖ = a x := fun _ => rfl
  have hi : Isometry τ := AddMonoidHomClass.isometry_of_norm τ hτ
  have hi' : Isometry τ.symm := AddMonoidHomClass.isometry_of_norm τ.symm fun x => by
    rw [hn, hn, ← hτ, RingEquiv.apply_symm_apply]
  obtain ⟨t, ht⟩ := hnt
  let : NontriviallyNormedField (UniformSpace.Completion E) :=
    { non_trivial := ⟨(t : UniformSpace.Completion E), by
        rwa [UniformSpace.Completion.norm_coe]⟩ }
  have hUltrametric : IsUltrametricDist (UniformSpace.Completion E) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y =>
      rw [← UniformSpace.Completion.coe_add]
      simp only [UniformSpace.Completion.norm_coe]
      exact hu x y
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, hUltrametric,
    UniformSpace.Completion.coeRingHom,
    UniformSpace.Completion.mapRingEquiv τ hi.continuous hi'.continuous,
    UniformSpace.Completion.denseRange_coe, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.mapRingHom_coe (f := τ.toRingHom) hi.continuous, ?_⟩
  exact (UniformSpace.Completion.isometry_mapRingHom (f := τ.toRingHom) hi).norm_map_of_map_zero
    (map_zero _)

private lemma norm_lt_one_of_dense_continuous {E K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : E → K} (hι : DenseRange ι) {f : K → K} (hf : Continuous f)
    (h : ∀ y, ‖ι y‖ ≤ 1 → ‖f (ι y)‖ < 1) (x : K) (hx : ‖x‖ ≤ 1) : ‖f x‖ < 1 := by
  have hopen : IsOpen ({z : K | ‖z - x‖ < 1} ∩ {z : K | ‖f x - f z‖ < 1}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨y, hy1, hy2⟩ := hι.exists_mem_open hopen ⟨x, by simp, by simp⟩
  have hy : ‖ι y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (ι y - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le (le_of_lt hy1) hx)
  have := IsUltrametricDist.norm_add_le_max (f x - f (ι y)) (f (ι y))
  rw [sub_add_cancel] at this
  exact this.trans_lt (max_lt hy2 (h y hy))

end Completion

theorem exists_complete_field_inertia_model {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt2 w σ) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K) (_ : IsUltrametricDist K)
      (_ : Algebra L K) (c : ℝ) (q : ℕ) (restrictHom2 : K ≃+* K),
      1 < c ∧ (∀ y : L, y ≠ 0 → ‖algebraMap L K y‖ = c ^ (-projectiveVanishingOrder w y)) ∧
      (∀ y : L, restrictHom2 (algebraMap L K y) = algebraMap L K (σ y)) ∧
      (∀ x, ‖restrictHom2 x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ 1 → ‖restrictHom2 x - x‖ < 1) ∧
      (∃ n : ℕ, 0 < n ∧ ∀ x, (⇑restrictHom2)^[n] x = x) ∧
      1 < q ∧ ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1 := by
  have hc := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w
  have hWitness := valuation_map_eq_of_inertia hσ
  have hle : ∀ y : L, NumberField.HeightOneSpectrum.adicAbv L w y ≤ 1 ↔ w.valuation L y ≤ 1 :=
    fun y => by
      rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
        WithZeroMulInt.toNNReal_le_one_iff hc]
  have hlt : ∀ y : L, NumberField.HeightOneSpectrum.adicAbv L w y < 1 ↔ w.valuation L y < 1 :=
    fun y => by
      rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_lt_one,
        WithZeroMulInt.toNNReal_lt_one_iff hc]
  have hnt : ∃ x : L, 1 < NumberField.HeightOneSpectrum.adicAbv L w x := by
    obtain ⟨t, ht⟩ := w.valuation_exists_uniformizer L
    refine ⟨t⁻¹, lt_of_not_ge fun h => ?_⟩
    rw [hle, map_inv₀, ht, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    omega
  obtain ⟨K, iK, iC, iU, ι, restrictHom2, hd, hι, hSigmaBase, hiso⟩ :=
    exists_completion_with_isometric_extension (NumberField.HeightOneSpectrum.adicAbv L w)
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv L w) hnt σ.toRingEquiv fun x => by
        rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def]
        exact congrArg _ (congrArg _ (hWitness x))
  replace hSigmaBase : ∀ y, restrictHom2 (ι y) = ι (σ y) := hSigmaBase
  have hcont : Continuous restrictHom2 := (AddMonoidHomClass.isometry_of_norm restrictHom2 hiso).continuous
  refine ⟨K, iK, iC, iU, ι.toAlgebra, Ideal.absNorm w.asIdeal, Ideal.absNorm w.asIdeal, restrictHom2,
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w, fun y hy => ?_, hSigmaBase, hiso, ?_,
    ⟨orderOf σ, orderOf_pos σ, ?_⟩, NumberField.HeightOneSpectrum.one_lt_absNorm w, ?_⟩
  · have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    change ‖ι y‖ = _
    rw [hι, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ h0]
    unfold projectiveVanishingOrder
    rw [neg_neg]
    generalize w.valuation L y = v at h0 ⊢
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
    simp only [WithZero.unzero_coe, NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  · refine norm_lt_one_of_dense_continuous hd (f := fun x => restrictHom2 x - x) (by fun_prop) fun y hy => ?_
    rw [hSigmaBase, ← map_sub, hι, hlt]
    exact hσ y ((hle y).mp (hι y ▸ hy))
  · have hk : ∀ (k : ℕ) (y : L), (⇑restrictHom2)^[k] (ι y) = ι ((σ ^ k) y) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        exact fun y => by
          rw [Function.iterate_succ_apply, hSigmaBase, ih, pow_succ, AlgEquiv.mul_apply]
    refine congrFun (hd.equalizer (hcont.iterate _) continuous_id (funext fun y => ?_))
    simp [hk, pow_orderOf_eq_one]
  · refine norm_lt_one_of_dense_continuous hd (f := fun x => x ^ Ideal.absNorm w.asIdeal - x)
      (by fun_prop) fun y hy => ?_
    rw [← map_pow, ← map_sub, hι, hlt]
    exact valuation_pow_norm_sub_lt_one ((hle y).mp (hι y ▸ hy))

end ArithmeticResults
