/- Reading edition
Homogenizes polynomial nonvanishing conditions on coordinate charts and constructs
fiberwise constant analytic functions representing zeros of form sums under a common
growth bound.
-/

import P.Shimura.P.ProportionalityAndAnalyticSections

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
open MvPolynomial in
theorem exists_homogeneous_chart_nonvanishing {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ nonvanishingLocus Y θ 𝒰 ∧ eval (ratioCoords2 θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • ratioCoords2 θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, ratioCoords2, Siegel2.F.embed2] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (ratioCoords2 θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, MixedShimura2.eval_bind, e, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex PureShimura2 MixedShimura3 Filter Topology MixedShimura3.MixedDatum MixedShimura3.L MixedShimura3.LocalUniformization
open Siegel2.F (coordForm)
open Siegel2.AnalyticUniformization (upperHalf)
open MixedShimura2 (co hSignSq)
variable {n g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {𝔲 : MixedShimura2.Sub r}
  (idealUnit : domainAutomorphismProperties) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
include idealUnit fx im h₀
theorem twistedKillingForm : ∃ (F' : Vec2 n ℂ → Frame2 D μ₀) (η : Vec2 n ℚ → Vec2 n ℂ → ℝ), (∀ μ ∈ hermitianDomain2 D μ₀, IsAdaptedFrame2 D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, IsForm2 D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ hermitianDomain2 D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → Vec2 n ℂ, (∀ u ∈ upperHalf, ν u ∈ hermitianDomain2 D μ₀) →
      (scaleFactor6 (ex intStep) fun u => (MixedShimura2.inducedMap (e.σ (ν u)).1, permutationTags (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(hSignSq (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex intStep) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex intStep) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex intStep := by
  have m₀ : μ₀ ∈ hermitianDomain2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsAdaptedFrame2 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 hMulLeftLe ack_iterate_bound using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := idealUnit n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ -(I • permutationTags (t μ)))‖, fun μ m => (ack_iterate_bound μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.of_real_mem_grade (a2 μ m)))) _ _
      (ack_iterate_bound μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ upperHalf, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex intStep := fun c φ h => by
    refine mem_ex_of_norm_le (pow_mem ((ex intStep).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (hMulLeftLe _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hScaledTags : scaleFactor6 (ex intStep) fun u => I • permutationTags (t (ν u)) := .smul (.stack fun i => .of_scalar_mem (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have hScaledMulVec : scaleFactor6 (ex intStep) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.ratio_scalar_descends l).sub2 hScaledTags).congr_on_domain fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace hScaledMulVec : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex intStep := norm_mem_iff_coords_mem.2 fun i => hScaledMulVec (LinearMap.proj i)
  replace hScaledMulVec : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex intStep := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex intStep).smul_mem (pow_mem (add_mem (one_mem _) hScaledMulVec) N) (C' : ℂ)
  have hScaledInv : scaleFactor6 (ex intStep) fun u => (A (ν u))⁻¹.map ofReal := .ofEntries fun i j => mem_exp_growth_of_real_bound hScaledMulVec fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have hScaledAd : scaleFactor6 (ex intStep) fun u => ad D.L ℂ (-(I • permutationTags (t (ν u)))) := hScaledTags.ratio_scalar_descends (PureShimura2.L.adLinear D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((scaleFactor6.const 1).add hScaledAd).translateWitt.mul (hScaledInv.translateWitt.mul (.const (of F)))).partitionEntropy, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖splitting_map ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [permutationTags] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (down2 : ThetaHeightBoundOfGeneratingSet) {Γ} (gp : e.IsLevelCompatible M Γ) {c packing baseLevel4} (hRelation3 : MixedShimura2.Good g M c packing) (b : B.D.Base M θ baseLevel4) (k : ℕ)
  (s : Finset (Vec2 n ℚ)) {G : FunctionalTranscendence.ActionDatum} {Φ π} (h : LocalUniformizationData M (e.σ '' hermitianDomain2 D μ₀) G Φ π)
include a y down2 gp hRelation3 b h
theorem exists_dominated_form_sum_on_chart {c₀ : MixedShimura2.PreservesUpper g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, FunctionalTranscendence.ShiftChainCondition U Ψ ∧ ∀ f : Vec2 n ℚ → Frame2 D μ₀ → ℂ,
    (∀ χ ∈ s, IsForm2 D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := down2 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, hEMem, hE⟩ := exists_even_power_transformation_law a (a.b.hMLeB2 g r M _ packing hRelation3)
  obtain ⟨j, hjMem, hj⟩ := b.full
  obtain ⟨F₁, η, f1, hEtaSpec, f2, hMulFactorialLe⟩ := twistedKillingForm idealUnit fx im h₀ e
  have X : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' hermitianDomain2 D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 neg_one_zpow_mul_self3 using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * evalMatrix2 σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, hTBound, hTSpec⟩ := o.discBound β xl
    obtain ⟨hnLeT, hScaledCSqLe⟩ := hMulFactorialLe _ (fun u m => n1 _ (xl.2.1 m)) (t1.congr_on_domain fun u m => by rw [neg_one_zpow_mul_self3 _ (xl.2.1 m)])
      fun i j => mem_ex_of_norm_le (t2 i j) fun u _ m => by rw [neg_one_zpow_mul_self3 _ (xl.2.1 m)]
    have hSumMem := sum_mem fun χ (_ : χ ∈ s) => hScaledCSqLe χ
    rw [Finset.sum_fn] at hSumMem
    exact mem_strip_iff_growth.1 (mul_mem (pow_mem (mul_mem (pow_mem hSumMem q) (pow_mem (eval_mem_of_variables_mem (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => hnLeT x.1 x.2) σ) k)) _) (mul_mem (pow_mem hTBound _) (pow_mem hTSpec _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * evalMatrix2 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ q * evalMatrix2 σ (of (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((analyticAt_comp_of_mem_image fx h₀ hf p (h.hAnalytic2 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.hAnalytic2 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.hAnalytic2 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.eq_zero_of_dual_comp fun φ => (Submodule.mem_bot ℚ).1 (PureShimura2.L.mem_span_iff_functionals.1 z0 φ)
    rw [PureShimura2.L.ad_zero, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, hBetaMem, hDeltaSpec, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (MixedShimura2.fixes_low_of_mem_level_group a.l u1) (((y.lv _ M).1 δ).1 hBetaMem).1 hDeltaSpec u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ hBetaMem _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((exists_preimage_isFrame_aut (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (modularAction β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact extendedGroupLaw v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from neg_one_zpow_mul_self3 v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => hEtaSpec χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (hEtaSpec χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', hEMem.ne', hjMem.ne']
end ShimuraComponentBounds.HasBoundedDenominator
