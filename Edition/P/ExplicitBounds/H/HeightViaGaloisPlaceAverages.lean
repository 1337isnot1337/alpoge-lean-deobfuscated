/- Reading edition
Develops integer valuation orders and Galois orbit counts of embeddings and primes, then
combines finite and infinite place estimates to bound the height by an averaged
positive-part place sum.
-/

import P.ExplicitBounds.G.GaloisLocalGlobalStatements

section

noncomputable section
namespace ArithBounds.Construction6
open NumberField IsDedekindDomain

section NumberFieldBounds4
variable {K : Type} [Field K] [NumberField K]

private theorem ord_mul (v : FinitePlace3 K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    negLogValuation v (y * z) = negLogValuation v y + negLogValuation v z := by
  unfold negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem ord_zpow (v : FinitePlace3 K) (y : K) (m : ℤ) : negLogValuation v (y ^ m) = m *
    negLogValuation v y := by
  unfold negLogValuation
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem ord_inv (v : FinitePlace3 K) (y : K) : negLogValuation v y⁻¹ = -negLogValuation v y :=
    by
  simpa using ord_zpow v y (-1)

private theorem valuation_lt_one_iff_ord_pos (v : FinitePlace3 K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < negLogValuation v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold negLogValuation
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem finitePlace_eq_absNorm_rpow (P : FinitePlace3 K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-negLogValuation P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -negLogValuation P y := by
    unfold negLogValuation
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem posLog_finitePlace_inv_eq (P : FinitePlace3 K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (negLogValuation P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [finitePlace_eq_absNorm_rpow P (inv_ne_zero hx), ord_inv, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem ord_natCast_pos_of_mem (v : FinitePlace3 K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < negLogValuation v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (valuation_lt_one_iff_ord_pos v (Nat.cast_ne_zero.2 hq)).1 h1

end NumberFieldBounds4

private theorem exists_ramification_index {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : FinitePlace3 F) (w : FinitePlace3 L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → negLogValuation w (ι y) = e * negLogValuation P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hPiValuationOne : negLogValuation P π = 1 := by
    unfold negLogValuation
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < negLogValuation w (ι u) ↔ 0 < negLogValuation P u) := fun u hu => by
    rw [← valuation_lt_one_iff_ord_pos w ((map_ne_zero ι).2 hu), ← hS,
      valuation_lt_one_iff_ord_pos P hu]
  have hunit : ∀ u : F, u ≠ 0 → negLogValuation P u = 0 → negLogValuation w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, ord_inv, ord_inv] at h2
    omega
  refine ⟨negLogValuation w (ι π), (hpos π hPiNeZero).2 (by omega), fun y hy => ?_⟩
  set k := negLogValuation P y
  have hPiPowNeZero : π ^ (-k) ≠ 0 := zpow_ne_zero _ hPiNeZero
  have hyMulPiPowNeZero : y * π ^ (-k) ≠ 0 := mul_ne_zero hy hPiPowNeZero
  have hzw := hunit _ hyMulPiPowNeZero (by rw [ord_mul P hy hPiPowNeZero, ord_zpow, hPiValuationOne]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ hPiNeZero, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, ord_mul w ((map_ne_zero ι).2 hyMulPiPowNeZero) ((map_ne_zero ι).2 (zpow_ne_zero _ hPiNeZero)),
    hzw, map_zpow₀, ord_zpow]
  ring

private theorem exists_prime_mem_of_natCast_mem2 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem prime_unique_of_mem {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra hNonzero
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 hNonzero)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section IdealPrimes
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_infinite_places_eq_sum_embeddings (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem finrank_mul_card_filter_le [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  let : Algebra F L := (σ : F →+* L).toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let : Algebra F ℂ := φ.toAlgebra
  have : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := fun g g' h =>
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (DFunLike.congr_fun h y))
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, AlgHom.card F L ℂ] at hle
  rw [← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hle

private theorem finrank_mul_card_filter_eq [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrank_mul_card_filter_le σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ embedding4 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrank_mul_card_filter_le σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem sum_galois_comp_eq (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrank_mul_card_filter_eq σ τ φ

private theorem infinite_posLog_galois_sum (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have hNegLogMaxEq : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => hNegLogMaxEq g,
    sum_galois_comp_eq σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    sum_infinite_places_eq_sum_embeddings (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end IdealPrimes

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem eq_of_valuation_lt_one_iff {P P' : FinitePlace3 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem exists_prime_below (P : FinitePlace3 F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  exists_prime_mem_of_natCast_mem2 P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem finite_posLog_eq_galois_sum (hRamification2 : OrbitCountFormula) (σ : F →ₐ[ℚ] L) (w : FinitePlace3 L) (q : ℕ)
    (hw : LiesAbovePrime w q) (P : FinitePlace3 F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (normalizedOrder w q (g (σ x))) 0 * Real.log q := by
  have hqValuationPos : (0 : ℝ) < negLogValuation P (q : F) := by
    exact_mod_cast ord_natCast_pos_of_mem P hw.1.ne_zero hq
  have hValPos4 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      normalizedOrder w q (g (σ x)) = (negLogValuation P x : ℝ) / negLogValuation P (q : F) := fun g hg => by
    obtain ⟨e, he, heValuation⟩ :=
      exists_ramification_index P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : negLogValuation w (g (σ x)) = e * negLogValuation P x := heValuation x hx
    have h2 : negLogValuation w (q : L) = e * negLogValuation P (q : F) := by
      simpa using heValuation (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have heCastNeZero : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold normalizedOrder
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ heCastNeZero]
  have hCardEq := hRamification2 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hCardEq
  have hm : max ((negLogValuation P x : ℝ) / negLogValuation P (q : F)) 0 * negLogValuation P (q : F) = max
      (negLogValuation P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ hqValuationPos.le, div_mul_cancel₀ _ hqValuationPos.ne', zero_mul]
  rw [posLog_finitePlace_inv_eq P hx, Finset.sum_congr rfl fun g hg => by rw [hValPos4 g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((negLogValuation P x : ℝ) / negLogValuation P (q : F)) 0)) * hCardEq -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem sum_sum_le_of_injective {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (embed9 : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, embed9 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → embed9 v₁ = embed9 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (embed9 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have hSigmaInjOn : Set.InjOn (fun p : (Σ _ : α, β) => (embed9 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (embed9 p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (embed9 v) g = ∑ p ∈ T.sigma S, H (embed9 p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (embed9 p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (embed9 p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) hSigmaInjOn).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem prime_sum_support_finite (σ : F →ₐ[ℚ] L) (w : Nat.Primes → FinitePlace3 L)
    (hw : ∀ q : Nat.Primes, LiesAbovePrime (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (normalizedOrder (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have hFinitePlaceInjective : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (prime_unique_of_mem (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage hFinitePlaceInjective.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have hValPos4 : 0 < normalizedOrder (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have hPrimeValuationPos : (0 : ℝ) < negLogValuation (w q) ((q : ℕ) : L) := by
    exact_mod_cast ord_natCast_pos_of_mem (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < negLogValuation (w q) (g (σ x)) := by
    unfold normalizedOrder at hValPos4
    exact (div_pos_iff_of_pos_right hPrimeValuationPos).1 hValPos4
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [finitePlace_eq_absNorm_rpow _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem finite_posLog_le_prime_sum (hRamification2 : OrbitCountFormula) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → FinitePlace3 L) (hw : ∀ q : Nat.Primes, LiesAbovePrime (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (normalizedOrder (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have hFinitePosLogSum : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact hWitness (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at hFinitePosLogSum
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (exists_prime_below _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose primeOf hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (normalizedOrder (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (primeOf v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (primeOf v) g := fun v => by
    have h := finite_posLog_eq_galois_sum hRamification2 σ (w (primeOf v)) (primeOf v) (hw (primeOf v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have hEmbeddingSum := prime_sum_support_finite σ w hw hx
  rw [hFinitePosLogSum, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := hEmbeddingSum.toFinset ∪ T.image primeOf)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (hEmbeddingSum.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sum_sum_le_of_injective T A primeOf c _ c0
    (fun v hWitness => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hWitness)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    eq_of_valuation_lt_one_iff fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem height_le_averaged_positive_part : HeightLeAveragedPositivePart := by
  intro hRamification2 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := finite_posLog_le_prime_sum hRamification2 σ w hw hx
  have hinf := infinite_posLog_galois_sum σ τ x
  unfold StatementData.ht averagedPlaceSum
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end ArithBounds.Construction6
