/- Reading edition
Bounds a degree ratio by a denominator of the form 2P(nd)+1, and uses field towers to
produce segment outputs controlling prime sums for points with integral theta ratios.
-/

import P.PureShimura.R.ResidueBoundedPrimeSums
import P.PureShimura.I.IntegralHullTranscendence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField PureShimura2.H.HeightBoundedAlgebraics Classical
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

theorem cellsFromWires {n d A P : ℕ} {η : ℝ} (hDecay5 : 0 ≤ η) (BinaryPolynomial2 : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have hTwoLeP : (2 : ℝ) ≤ P := by exact_mod_cast BinaryPolynomial2
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg hDecay5 P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def hAInvariant (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : jacobsonEtaleLiftsUnderLocalization) (hB : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) (G : ControlAssignment (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (hPos13 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ integralHull G.x) (hbStep : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ p₀))
  (E : RefinementWitness (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z isActiveSlot hPos13 e0 hΨ hbStep x0 n₀ hj E
theorem main_theorem4 (tow : ∀ a, ∃ t : Fin G.n → G.K, IsAdaptedTower Ψ N e a t) : ∃ c : ℕ, ∀ y (k : ComplexSubfield) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : integralClosureSubring G.x →+* ℂ),
    C.Support2 k y → C.HasIntegralHeightBound k y η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, embed2 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) < 1) →
    SegmentOutputs (approxClosure C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl hClosed4 using height_sum_bound (m₀ := m₀) loc hB hH z isActiveSlot G hPos13 e0 hΨ hbStep x0 n₀ hj E
  obtain ⟨a, a0, ho, -, hZetaSpec⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have hXMemXi : ∀ i, G.x i ∈ integralClosureSubring G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.right_base_of_compatible_forms i
    have := mul_mem (rat_mem_rational_hull G.ξ (G.M : ℚ)⁻¹) (h ▸ aeval_mem (integralClosureSubring G.ξ) (var_mem_rational_hull _) f : (G.M : G.K) * G.x i ∈ integralClosureSubring G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have hFMemBoth : ∀ b : F, b.1 ∈ integralClosureSubring G.x ∧ b.1 ∈ integralClosureSubring G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨rational_hull_of_integral (hΨ _ h), integral_hull_le_of_mem hXMemXi (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.mem_adjoin o, var_mem_rational_hull _ o⟩
  obtain ⟨M, M0, hM⟩ := exists_common_denominator38 (ι := F) Finset.univ (integralHull G.ξ) fun b => exists_nat_mul_mem_integralHull (hFMemBoth b).2
  obtain ⟨q, Y, hq, hYSpec⟩ := exists_poly_eval_eq_zero fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have hWitnessCombine : ∀ {n d}, Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness n → Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness d → Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness fun P => hAInvariant (n P) (d P) P := fun n d =>
    (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2).mul .id2).mul (n.mul d)).add (.const 1)
  have hCardDegreeBound := hWitnessCombine (.const Ψ.card) (pd.mul (.const g))
  have pr := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const m).mul ((pr.mul (hCardDegreeBound.add (.const 1))).mul ((pd.mul hCardDegreeBound).mul (.const g)))).add (pd.mul hCardDegreeBound)).add
    (pr.mul hCardDegreeBound)).add (hWitnessCombine (hCardDegreeBound.pow Ψ.card) ((pd.mul hCardDegreeBound).mul (.const g)))).add ((hCardDegreeBound.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt hBounds hs hPointCondition hpr BinaryPolynomial2 hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomial2).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := hBounds.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have hDecay5 := hs.1
  have hComplexMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace hYSpec : ∀ b : F, q.eval₂ (intPolyEval fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SpecializationSeparation.val_eval2_eq_zero pt G.mem_adjoin (mul_mem (natCast_mem _ M) (hFMemBoth b).1) (hYSpec b)
    rwa [funext hp, val_mul52 pt (natCast_mem _ M) (hFMemBoth b).1, val_natCast2] at this
  obtain ⟨k₀, _, l₀, hNoneCase, r₀⟩ := hZetaSpec k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_field_containing_roots k₀ hq.1 (Option.forall.2 ⟨hNoneCase, fun c => l₀ (hBounds.2.2.2 c c₀)⟩) hYSpec
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, hTCondition, t0, t1, t2⟩ := exists_integral_monic_minpoly_lift hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ hComplexMNeZero] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, hURelation⟩ := hRoot5 hq (hDecay5.trans l) t0 (hYSpec ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have hMIntegralBound : IsBoundedIntegral2 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) hDecay5, mul_nonneg M.cast_nonneg hDecay5]
    exact ⟨i, fun k' _ le x e => height_bound4 x (mul_mem (pow_mem (le (l₁ (l₀ hTCondition))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) hComplexMNeZero)
      ((u1.mul hMIntegralBound).mono u4) (by rw [e, mul_assoc]; exact hURelation.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have hFNeZero : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have hCardDegreeEstimate := cellsFromWires (n := Ψ.card) (d := d * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have hSuccBoundPos : 0 < hAInvariant Ψ.card (d * g) P := Nat.succ_pos _
  generalize hAInvariant Ψ.card (d * g) P = A at hc hCardDegreeEstimate hSuccBoundPos
  have hPowDegreeEstimate := cellsFromWires (n := A ^ Ψ.card) (d := d * A * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have A1 : 0 < hAInvariant (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize hAInvariant (A ^ Ψ.card) (d * A * g) P = A' at hc hPowDegreeEstimate A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (SegmentOutputs.of_split_by_predicate (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => sum_log_prime_divisors_le (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    SegmentOutputs.of_split_by_predicate (fun p => ∃ ψ, IsDeepAtPrime k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (log_sum_le_sum_bounds (fun ψ => IsDeepAtPrime k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => sum_log_le2 hB hSuccBoundPos
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (hFNeZero ψ)).trans (by simpa using hCardDegreeEstimate)) fun s₂ _ h₂ => (SegmentOutputs.union_uniform (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using hPowDegreeEstimate)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, hValuationCondition⟩ := hQ p b
    have wp := (valuation_comap_lt_one_iff (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, hPiCondition, hPiBound, hPiRelation⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => hPiRelation (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_integral_hull_iff.1 (mem_integral_hull_iff_integral.2 ⟨q, hq.1, hYSpec ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring O z.1, mem⟩))
      rwa [map_mul, valuation_natCast_eq_one6 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (hFNeZero ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, hFNeZero ψ, pp, _, π, wp, hPiCondition, (hj ψ).trans_le (pow_le_pow_right_of_le_one' hPiCondition.le c)⟩⟩,
      pp, O, π, vp, valuation_natCast_eq_one6 O vp pp fun h => nd (h.mul_left _), (valuation_comap_lt_one_iff _ O π).1 hPiCondition, mem, fun T h => (comap_valuation_le_iff14 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hBounds.2.2.2 c c₀))⟩ π).1 (hPiBound _ ((valuation_comap_lt_one_iff _ O _).2 (hValuationCondition T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, hTower⟩ := tow (ex a)
    have := hc₁ t hTower.2.1
    exact (hClosed4 t _ hTower y k₁ η U N₀ v s pt g _ A A' B hBounds.1 hDecay5 hPointCondition hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono hDecay5 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end PureShimura2.H.U
