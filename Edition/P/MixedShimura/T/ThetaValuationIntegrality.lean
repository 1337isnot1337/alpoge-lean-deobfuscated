/- Reading edition
Relates truncated theta values at scaled lattice points to modular theta coordinates up to
powers, then uses valuations to show these values are integral and attain valuation one
after translation.
-/

import P.MixedShimura.T.ThetaLatticeDecompositionAndMajorants

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit Scheme2 intToComplex HasExactLevel)
variable {g r : ℕ}

section Rescaling
variable {M : ℕ} {c₀ : LayeredIndex g M} {T : CoordinateFamily (g + r)}
abbrev thetaCoord (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (c : PreservesUpper g r M) : ℂ := F.embed2 (MixedShimura2.co M) (none, c₀) T c
lemma truncated_block_and_nonvanishing (H : ThetaTorsionAxiomsStatement) {L : ℕ} (hPos43 : L ≠ 0) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) :
    ThetaShiftRelations (2 * L) (intToComplex (2 * L)) (hom_isSaturated_mono L c₀ T) ∧ NonvanishingOnShiftCosets (2 * L) (hom_isSaturated_mono L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : hom_isSaturated_mono L c₀ T = fun a => (MixedShimura2.co M T (none, c₀))⁻¹ * rankStructure T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [hom_isSaturated_mono, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(theta_relations_of_strong_relations S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma truncated_smul_level {k : ℕ} (hkNeZero2 : k ≠ 0) (L : ℕ) (y : AuxVar2 (g + r)) : hom_isSaturated_mono (k * L) c₀ T ((k : ℤ) • y) = hom_isSaturated_mono L c₀ T y := by
  rw [hom_isSaturated_mono, hom_isSaturated_mono]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hkNeZero2
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma truncated_eq_thetaCoord {k L : ℕ} (hM : M = 4 * k) (hPos43 : L ≠ 0) (o : UpperIndex r) (c : LayeredIndex g M) (hkNeZero2 : k ≠ 0) :
    hom_isSaturated_mono (k * L) c₀ T ((L : ℤ) • toGeometricPoint3 (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o)) = thetaCoord c₀ T (o, c) := by
  rw [hom_isSaturated_mono, thetaCoord, F.embed2]; congr 1
  rw [MixedShimura2.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast hPos43
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast hkNeZero2
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, toGeometricPoint3, weightLift, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [e3, h3]; field_simp
  · simp [e3, h3]; field_simp
  · simp [e3]
  · rcases o with _ | p
    · simp [e3, pairSupportIndicator]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [e3, pairSupportIndicator, c]; field_simp
      · simp [e3, pairSupportIndicator, c]
lemma exists_pow_eq_thetaCoord_scaled (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hPos43 : L ≠ 0)
    (hkNeZero2 : k ≠ 0) (o : UpperIndex r) (c : AuxVar2 g) : ∃ (c' : LayeredIndex g M) (n : ℕ), n ≠ 0 ∧
      hom_isSaturated_mono (k * L) c₀ T ((L : ℤ) • toGeometricPoint3 c + (4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o)) ^ n = thetaCoord c₀ T (o, c') ^ n := by
  have S := (truncated_block_and_nonvanishing H (mul_ne_zero hkNeZero2 hPos43) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : LayeredIndex g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero hkNeZero2 hPos43; omega
    positivity
  · have : (L : ℤ) • toGeometricPoint3 c + (4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o) = (L : ℤ) • toGeometricPoint3 (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • toGeometricPoint3 fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
    rw [this, S.remaining_condition, mul_pow, char_pow_eq_one S.pure, one_mul, truncated_eq_thetaCoord hM hPos43 o c' hkNeZero2]
lemma exists_pow_eq_thetaCoord (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hPos43 : L ≠ 0)
    (hkNeZero2 : k ≠ 0) (o : UpperIndex r) (c : AuxVar2 g) : ∃ (c' : LayeredIndex g M) (n : ℕ), n ≠ 0 ∧
      hom_isSaturated_mono L c₀ T ((L : ℤ) • toGeometricPoint3 c + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o)) ^ n = thetaCoord c₀ T (o, c') ^ n := by
  have := exists_pow_eq_thetaCoord_scaled H hT h0 hM hPos43 hkNeZero2 o ((k : ℤ) • c)
  rwa [show (L : ℤ) • toGeometricPoint3 ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o) =
    (k : ℤ) • ((L : ℤ) • toGeometricPoint3 c + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o)) by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module, truncated_smul_level hkNeZero2] at this
lemma weightVector_none_eq_zero : weightLift g (pairSupportIndicator (none : UpperIndex r)) = 0 := ext_of_pp_grading_wt (by simp) (by simp) (by rw [wt_weightVector, map_zero]; rfl)
lemma valuation_eq_of_pow_eq {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def HasGrowthAtAllLevels (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → Siegel2.uniformHeightOrSubspace.Good v L fun a => hom_isSaturated_mono L c₀ T (toGeometricPoint3 a)
lemma exists_valuation_eq_pure (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (hPos43 : L ≠ 0)
    (hkNeZero2 : k ≠ 0) (c : AuxVar2 g) : ∃ c', v (hom_isSaturated_mono L c₀ T (toGeometricPoint3 ((L : ℤ) • c))) = v (thetaCoord c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := exists_pow_eq_thetaCoord H hT h0 hM hPos43 hkNeZero2 none c
  rw [weightVector_none_eq_zero, neg_zero, smul_zero, smul_zero, add_zero, ← embed_zsmul] at e
  exact ⟨c', valuation_eq_of_pow_eq v n0 e⟩
lemma growth_of_pure_bounds (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (hkNeZero2 : k ≠ 0)
    (h1 : ∀ c, v (thetaCoord c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, Siegel2.uniformHeightOrSubspace.SchemeClass a c ∧ v (thetaCoord c₀ T (none, c)) = 1) :
    HasGrowthAtAllLevels v c₀ T := fun L hPos43 a => by
  refine ⟨by obtain ⟨c', e⟩ := exists_valuation_eq_pure v H hT h0 hM hPos43 hkNeZero2 a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← truncated_eq_thetaCoord hM hPos43 none c hkNeZero2, this, weightVector_none_eq_zero, ← truncated_smul_level hkNeZero2 L]
  congr 2; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
lemma majorant_embed_eq_one (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : HasGrowthAtAllLevels v c₀ T) {L : ℕ}
    (hPos43 : L ≠ 0) {ψ : AuxVar2 (g + r) → Γ} (t : ShiftedValuationMaxima (2 * L) (fun a => v (hom_isSaturated_mono L c₀ T a)) ψ) (a : AuxVar2 g) : ψ (toGeometricPoint3 a) = 1 := by
  obtain ⟨S, N⟩ := truncated_block_and_nonvanishing H hPos43 hT h0
  have k := valuation_le_one_and_exists_unit v S.pure N.arithmetic_subgroup_restrict (by omega) h2 (G L hPos43)
  obtain ⟨m, hm⟩ := t.ex (toGeometricPoint3 a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.valuation_aeval_le_one (toGeometricPoint3 a) (toGeometricPoint3 (a + (2 * L : ℤ) • m')) m' (by rw [to_geometric_point_add, embed_zsmul])))
  rw [← hm, ← embed_zsmul, ← to_geometric_point_add]; exact (k _).1
lemma majorant_pow_eq_max_valuation (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (hkNeZero2 : k ≠ 0)
    (h2 : v 2 = 1) (G : HasGrowthAtAllLevels v c₀ T) {L : ℕ} (hPos43 : L ≠ 0) {ψ : AuxVar2 (g + r) → Γ}
    (t : ShiftedValuationMaxima (2 * L) (fun a => v (hom_isSaturated_mono L c₀ T a)) ψ) (o : UpperIndex r) (c : LayeredIndex g M)
    (hc : ∀ c', v (thetaCoord c₀ T (o, c')) ≤ v (thetaCoord c₀ T (o, c))) :
    ψ ((4 : ℤ) • weightLift g (pairSupportIndicator o)) ^ L ^ 2 = v (thetaCoord c₀ T (o, c)) := by
  have hMulNeZero := mul_ne_zero hkNeZero2 hPos43
  obtain ⟨S, N⟩ := truncated_block_and_nonvanishing H hMulNeZero hT h0
  obtain ⟨ψ', t'⟩ := S.exists_valuation_maxima v N (by omega) h2
  rw [← t.pow (by omega) (majorant_embed_eq_one v H hT h0 h2 G hPos43 t), ← t.neg2]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • weightLift g (pairSupportIndicator o)))
    obtain ⟨c', n, n0, e⟩ := exists_pow_eq_thetaCoord H hT h0 hM hPos43 hkNeZero2 o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((valuation_eq_of_pow_eq v n0 e).trans_le (hc c'))
    congr 2; (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  · rw [← truncated_eq_thetaCoord hM hPos43 o c hkNeZero2]
    refine (t'.valuation_aeval_le_one ((4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o) + toGeometricPoint3 ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)).trans ?_
    rw [t'.shift (by omega) (majorant_embed_eq_one v H hT h0 h2 G hMulNeZero t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -weightLift g (pairSupportIndicator o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← truncated_smul_level hkNeZero2 L]
    congr 2; push_cast; module
lemma valuation_le_one_and_attained (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (hkNeZero2 : k ≠ 0)
    (h2 : v 2 = 1) (G : HasGrowthAtAllLevels v c₀ T) (h1 : ∀ o c, (∀ c', v (thetaCoord c₀ T (o, c')) ≤ v (thetaCoord c₀ T (o, c))) →
      v (thetaCoord c₀ T (o, c)) ≠ 0 → v (thetaCoord c₀ T (o, c)) = 1) {L : ℕ} (hPos43 : L ≠ 0) (a : AuxVar2 (g + r)) :
    v (hom_isSaturated_mono L c₀ T a) ≤ 1 ∧ ∃ m, v (hom_isSaturated_mono L c₀ T (a + (2 * L : ℤ) • toGeometricPoint3 m)) = 1 := by
  obtain ⟨S, N⟩ := truncated_block_and_nonvanishing H hPos43 hT h0
  obtain ⟨ψ, t⟩ := S.exists_valuation_maxima v N (by omega) h2
  have p := majorant_embed_eq_one v H hT h0 h2 G hPos43 t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (LayeredIndex g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (thetaCoord c₀ T (o, c))
    have e := majorant_pow_eq_max_valuation v H hT h0 hM hkNeZero2 h2 G hPos43 t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.valuation_aeval_le_one a a 0 (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module), this ▸ t.ex a⟩
lemma isAlgebraic_truncated (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (hkNeZero2 : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (thetaCoord c₀ T c)) {L : ℕ} (hPos43 : L ≠ 0) (a : AuxVar2 (g + r)) : IsAlgebraic ℚ (hom_isSaturated_mono L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (hom_isSaturated_mono L c₀ T a) :=
    (FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (valuation_le_one_and_attained O.valuation H hT h0 hM hkNeZero2 (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L hPos43 c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) hPos43 a).1
      · obtain ⟨c', e⟩ := exists_valuation_eq_pure O.valuation H hT h0 hM hPos43 hkNeZero2 c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (truncated_block_and_nonvanishing H hPos43 hT h0).2.arithmetic_subgroup_restrict ((L : ℤ) • c)
        obtain ⟨c', e⟩ := exists_valuation_eq_pure O.valuation H hT h0 hM hPos43 hkNeZero2 (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma base_coord_ne_zero {O : ValuationSubring ℂ} (G : TaggedIndex c₀ T O) : MixedShimura2.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.embed2, e] using h _ hc
lemma valuationSubring_le_one_and_attained (H : ThetaTorsionAxiomsStatement) (hT : T ∈ siegelBlockMatrices g r) {k : ℕ} (hM : M = 4 * k) (hkNeZero2 : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : TaggedIndex c₀ T O) {L : ℕ} (hPos43 : L ≠ 0) (a : AuxVar2 (g + r)) :
    O.valuation (hom_isSaturated_mono L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (hom_isSaturated_mono L c₀ T (a + (2 * L : ℤ) • toGeometricPoint3 m)) = 1 := by
  have h0 := base_coord_ne_zero G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine valuation_le_one_and_attained _ H hT h0 hM hkNeZero2 h2 (growth_of_pure_bounds _ H hT h0 hM hkNeZero2 (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) hPos43 a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end Rescaling

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : AuxVar2 (g + r) → F}
def mappedPoly (ζ : ℤ → F) (u : AuxVar2 (g + r) → F) (x : AuxVar2 (g + r)) (c : AuxVar2 g) : F := ζ (toFamily2 x (toGeometricPoint3 c)) * u (toGeometricPoint3 c + x)
lemma twisted_addition_formula (S : ThetaShiftRelations (2 * l) ζ u) (x y : AuxVar2 (g + r)) (a b c s : AuxVar2 g) :
    2 ^ g * (mappedPoly ζ u (x + y) (l • a) * mappedPoly ζ u (x - y) (l • b) * u (toGeometricPoint3 (l • c)) *
      u (toGeometricPoint3 (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : SymplecticIndex g → Fin 2, ζ (16 * l ^ 2 * S.exists_complex_compatible_form.choose m - 4 * l ^ 2 * toFamily2 (toGeometricPoint3 s : AuxVar2 (g + r)) (toGeometricPoint3 (basisThreePointLimit m))) *
        (mappedPoly ζ u y (l • (a - s + (2 : ℤ) • basisThreePointLimit m)) * mappedPoly ζ u y (l • (s - b - (2 : ℤ) • basisThreePointLimit m)) *
          mappedPoly ζ u x (l • (s - c - (2 : ℤ) • basisThreePointLimit m)) * mappedPoly ζ u x (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m))) := by
  have R := S.exists_complex_compatible_form.choose_spec (toGeometricPoint3 (l • a) + (x + y)) (toGeometricPoint3 (l • b) + (x - y)) (toGeometricPoint3 (l • c))
    (toGeometricPoint3 (l • ((2 : ℤ) • s - a - b - c))) (-(l • toGeometricPoint3 s) - x) (by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module)
  have R' := congrArg (fun t => ζ (toFamily2 (x + y) (toGeometricPoint3 (l • a))) * ζ (toFamily2 (x - y) (toGeometricPoint3 (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [mappedPoly]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : toGeometricPoint3 (l • a) + (x + y) + (-(l • toGeometricPoint3 s) - x) + (2 * l) • toGeometricPoint3 (basisThreePointLimit m) =
    toGeometricPoint3 (l • (a - s + (2 : ℤ) • basisThreePointLimit m)) + y := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  have e2 : toGeometricPoint3 (l • b) + (x - y) + (-(l • toGeometricPoint3 s) - x) + (2 * l) • toGeometricPoint3 (basisThreePointLimit m) =
    -(toGeometricPoint3 (l • (s - b - (2 : ℤ) • basisThreePointLimit m)) + y) := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  have e3 : toGeometricPoint3 (l • c) + (-(l • toGeometricPoint3 s) - x) + (2 * l) • toGeometricPoint3 (basisThreePointLimit m) = -(toGeometricPoint3 (l • (s - c - (2 : ℤ) • basisThreePointLimit m)) + x) := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  have hGeometricPointSumEq : toGeometricPoint3 (l • ((2 : ℤ) • s - a - b - c)) + (-(l • toGeometricPoint3 s) - x) + (2 * l) • toGeometricPoint3 (basisThreePointLimit m) =
    -(toGeometricPoint3 (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m)) + x) := by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module
  rw [e1, e2, e3, hGeometricPointSumEq, S.even, S.even, S.even]
  have z : ζ (toFamily2 (x + y) (toGeometricPoint3 (l • a))) * ζ (toFamily2 (x - y) (toGeometricPoint3 (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.exists_complex_compatible_form.choose m + 2 * (2 * l) * toFamily2 (-(l • toGeometricPoint3 s) - x) (toGeometricPoint3 (basisThreePointLimit m))) =
      ζ (16 * l ^ 2 * S.exists_complex_compatible_form.choose m - 4 * l ^ 2 * toFamily2 (toGeometricPoint3 s : AuxVar2 (g + r)) (toGeometricPoint3 (basisThreePointLimit m))) *
        ζ (toFamily2 y (toGeometricPoint3 (l • (a - s + (2 : ℤ) • basisThreePointLimit m)))) * ζ (toFamily2 y (toGeometricPoint3 (l • (s - b - (2 : ℤ) • basisThreePointLimit m)))) *
          ζ (toFamily2 x (toGeometricPoint3 (l • (s - c - (2 : ℤ) • basisThreePointLimit m)))) * ζ (toFamily2 x (toGeometricPoint3 (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m)))) := by
    simp only [← S.pure.map_add_mul2]; congr 1
    simp only [to_geometric_point_add, embed_sub, embed_zsmul, pairing_add_left4, pairing_add_right2, pairing_sub_left, pairing_sub_right, pairing_neg_left, pairing_smul_left4, pairing_smul_right4]; ring
  simp only [mappedPoly]
  linear_combination (u (toGeometricPoint3 (l • (a - s + (2 : ℤ) • basisThreePointLimit m)) + y) * u (toGeometricPoint3 (l • (s - b - (2 : ℤ) • basisThreePointLimit m)) + y) *
    u (toGeometricPoint3 (l • (s - c - (2 : ℤ) • basisThreePointLimit m)) + x) * u (toGeometricPoint3 (l • (a + b + c - s - (2 : ℤ) • basisThreePointLimit m)) + x)) * z
lemma dvd_pp_of_proportional (L : ℕ) (hL : Odd L) (S : ThetaShiftRelations (2 * L) ζ u) (H : NonvanishingOnShiftCosets (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : HasExactLevel L ζ)
    {x x' : AuxVar2 (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, mappedPoly ζ u x ((L : ℤ) • c) = κ * mappedPoly ζ u x' ((L : ℤ) • c))
    (i : SymplecticIndex g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, mappedPoly ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (char_isUnit S.pure _).ne_zero ?_⟩
    rwa [show toGeometricPoint3 ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • toGeometricPoint3 m by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module]
  have w : ∀ d : AuxVar2 (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (toGeometricPoint3 a)) (pp d) c = mappedPoly ζ u d c := fun d hd c => by
    have := S.low (toGeometricPoint3 (c + pp d)) (d - toGeometricPoint3 (pp d)) (by simp) (by simp [hd])
    rw [pairing_embed_right, map_sub, pp_embed, sub_self, pairing_zero_left5, S.pure.z0, one_mul,
      show toGeometricPoint3 (c + pp d) + (d - toGeometricPoint3 (pp d)) = toGeometricPoint3 c + d by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]); module] at this
    rw [W, mappedPoly, pairing_embed_right, this]
  have := inj L hL S.pure H.arithmetic_subgroup_restrict h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * mappedPoly ζ u (x' + x') ((L : ℤ) • a) / mappedPoly ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.arithmetic_subgroup_restrict ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.arithmetic_subgroup_restrict 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : AuxVar2 g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := twisted_addition_formula S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (twisted_addition_formula S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end MixedShimura2.ValuationGaloisDescent
