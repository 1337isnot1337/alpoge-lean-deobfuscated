/- Reading edition
Bounds projective height using local coordinate estimates and organizes finite tuples with
nonzero logarithmic Jacobian, showing that each coordinate of such a tuple is nonzero.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.S.SpecializedHeightFromIndependentParameters
public import P.Consequences.L.LocalHeightAndBoundaryEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height MvPolynomial StatementData ArithmeticCore.V IsDedekindDomain Module

namespace LogJacobianHeightBound2

theorem finitePlace_natCast_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem logHeight_le_of_local_bounds {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ placeLogSum j u a b + K₁ := by
  have hRNeZero : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport hRNeZero
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b hajNe hJ hu0 hinf hFinite hunit
  have hPlacePos : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 hRNeZero
  have hle := LocalHeightEstimates.log_height_le_of_local_estimates y i₀ hy j u a b hajNe hJ hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (hPlacePos w)).2 (finitePlace_natCast_le_one w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := hFinite w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (hPlacePos w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def Frames2 (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.logJacobian2 (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (Frames2 P U) := by
  classical
  unfold Frames2
  infer_instance

theorem ne_zero_of_logJacobian_ne_zero (P : Pair) {u : Fin P.n → P.K} (h : P.logJacobian2 u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end LogJacobianHeightBound2

open LogJacobianHeightBound2 in
theorem log_jacobian_height_bound2 : LogJacobianHeightBound2 := by
  intro hSetup P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hRhoDef
  set j₀ : Fin P.n := ⟨0, hn⟩
  have hf0NeZero : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [hRhoDef, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, hEBound⟩ := exists_specialised_height_bound P hind F
  obtain ⟨K₁, hK₁⟩ := logHeight_le_of_local_bounds (F := F) R hR
  set coordMap : Frames2 P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with hEpsEq3
  have hε : 0 < ε := by positivity
  have hEpsEHalf : ε * E ≤ 1 / 2 := by
    rw [hEpsEq3, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := hSetup (finrank ℚ F) P (Frames2 P U) coordMap (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with hRewrite25
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set minpolyProd : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x minpolyProd = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ minpolyProd ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ minpolyProd)⁻¹}, fun z hContainsBounded hZero hinf hBoundSpec => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => hContainsBounded _ (by simp)
  have hRhoMem : ∀ i, ρ i ∈ z.A := fun i => hContainsBounded _ (by simp)
  have hInvF0Mem : (f 0)⁻¹ ∈ z.A := hContainsBounded _ (by simp)
  have hUMem : ∀ c ∈ U, c ∈ z.A := fun c hc => hContainsBounded _ (by simp [hc])
  have hUInvMem : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => hContainsBounded _ (by simp [hc])
  have hValF0NeZero : z.val (f 0) ≠ 0 := (val_ne_zero_and_val_inv z (hfA 0) hInvF0Mem hf0NeZero).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [hValF0NeZero]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.mem_and_val_mul (hfA _) hInvF0Mem, (val_ne_zero_and_val_inv z (hfA 0) hInvF0Mem hf0NeZero).2, mul_comm]
  have hLogHeightEq2 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero hValF0NeZero)]
  choose ta hPowAux4 using hinf
  choose tb hBasisProps using hBoundSpec
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.logJacobian2 u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.logJacobian2 u ≠ 0 := fun u hu => by
    have hLogJacNeZero : P.logJacobian2 u ≠ 0 := fun h => hu (by rw [h, z.val_zero2])
    exact ⟨ne_zero_of_logJacobian_ne_zero P hLogJacNeZero, hLogJacNeZero⟩
  have hva : ∀ v, z.val (P.logJacobian2 (ta v)) ≠ 0 := fun v h => by
    have h' := (hPowAux4 v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 hValF0NeZero)) h'
  have hwb : ∀ w, z.val (P.logJacobian2 (tb w)) ≠ 0 := fun w h => by
    have h' := (hBasisProps w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') hValF0NeZero))) h'
  let a : InfinitePlace F → Frames2 P U := fun v => ⟨fun i => ⟨ta v i, (hPowAux4 v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → Frames2 P U := fun w => ⟨fun i => ⟨tb w i, (hBasisProps w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (coordMap (b w) t) ≠ 0 := fun w t =>
    (val_ne_zero_and_val_inv z (hUMem _ ((hBasisProps w).1 t)) (hUInvMem _ ((hBasisProps w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have hHeightBound := hK₁ (fun i => z.val (f i)) 0 hValF0NeZero (fun β => z.val (P.logJacobian2 (coordMap β)))
    (fun β t => z.val (coordMap β t)) a b hva hwb hu0 (fun v i => (hPowAux4 v).2 i) (fun w i => (hBasisProps w).2.1 i)
    (fun w h t => (hBasisProps w).2.2 h t)
  have hCBound := hC₁ F rfl z (fun g hg => hContainsBounded g (by simp [hg])) hZero a b
  beta_reduce at hCBound
  have hx := hEBound z (fun g hg => hContainsBounded g (by simp [hg])) hZero hRhoMem
  rw [hLogHeightEq2] at hx
  have hLogHeightNonneg := logHeight_nonneg fun i => z.val (f i)
  have hMulLe := mul_le_mul_of_nonneg_left hx hε.le
  have hEpsHeightBound : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right hEpsEHalf hLogHeightNonneg
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [hRewrite25]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := Northcott3.logHeight_coord_le_cons_one (fun i => z.val (ρ i)) j₀
    rw [hLogHeightEq2] at h
    exact h.trans hH
  have hGenProdMem := mem_and_val_aeval_rat z hZero ρ hRhoMem minpolyProd
  refine (val_ne_zero_and_val_inv z hGenProdMem.1 (hContainsBounded _ (by simp)) hq).1 ?_
  rw [hGenProdMem.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end ArithmeticResults.LogCotangent2
