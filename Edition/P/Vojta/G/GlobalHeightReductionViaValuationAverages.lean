/- Reading edition
Proves that at almost all normalized places every nonzero element of a finite set
has value one, that logarithms of finite maxima give admissible place functions,
and that nonnegative mean of a scaled log difference orders the averaged heights.
A ceiling estimate then yields the global height reduction.
-/

import P.Vojta.D.DefinableRelationsAndCoordinateImages

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields Coordinates4 BogomolovMiyaokaYauTheory DefinableRelations
open BogomolovMiyaokaYauTheory.HasDefinableGraph (valuationToAbsoluteValue)
open scoped Classical

namespace GlobalHeightReductionProof

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem cofinite_valuation_eq_one (hM : MeanValueAxioms L τ) (S : Finset Ω) : AlmostEverywhereOnPlaces fun b : NormalizedPlace L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : AlmostEverywhereOnPlaces fun b : NormalizedPlace L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem hasFiniteSteps_log_iSup (hM : MeanValueAxioms L τ) {I : Type} [Finite I] (s : I → Ω) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := cofinite_valuation_eq_one hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem averageHeight_le_of_mean_nonneg (hM : MeanValueAxioms L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : NormalizedPlace L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ mean2 f) : logSupFirstMoment L τ t ≤ logSupFirstMoment L τ s := by
  have sf : IsAdmissiblePlaceFunction f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (hasFiniteSteps_log_iSup hM s) (hasFiniteSteps_log_iSup hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : IsAdmissiblePlaceFunction (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.linear2.add _ _ sc (hasFiniteSteps_log_iSup hM t)
  have e2 : (c • f + fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.linear2.smul _ _ sf] at h1
  unfold logSupFirstMoment
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem div_mul_ceil_inv_add_one_le {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end GlobalHeightReductionProof

open GlobalHeightReductionProof in
theorem global_height_reduction : FirstMomentLowerBoundReduction := by
  intro meanAxioms hP hSumAux D hShiftInvariant A hMain hA P _ V κ _ a R hFunProp partialX thin f ε ⟨I, J, S, T, n, ofFunction, hS, hT, hf⟩ hWitness
  have := hS.1.1
  have := hT.1.1
  have hQ : IsAlgebraicFamily V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.sum2 hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ hShiftRho i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (hShiftRho.sigma2.sigma_mk _))
      (fun _ _ ρ hShiftRho i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (hShiftRho.sigma2.sigma_mk _))⟩
  obtain ⟨c, hcSpec, hc⟩ := hA P V κ a R hFunProp partialX thin _ _ hQ
  obtain ⟨C, hCPos, hC⟩ := hMain P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (definable_coordinate_image D hShiftInvariant partialX hQ) (hcSpec.mul hWitness.nat_ceil)
  refine ⟨fun π => c π + |C π|, hcSpec.nat_cast_real.real_add hCPos.abs2, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have hScaleEq : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (eval_independent_of_valuation hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (eval_independent_of_valuation hT π x _ _ i))))
  let s : I π → Qbar := S π ⟨Qbar, y, .trivial⟩
  let t : J π → Qbar := T π ⟨Qbar, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨Qbar, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨Qbar, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact averageHeight_le_of_mean_nonneg (meanAxioms.mean L ℂ τ hτ) _ _ hn _ (fun b => hScaleEq x (valuationToAbsoluteValue b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (DefinableRelations.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := div_mul_ceil_inv_add_one_le (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E Qbar ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, hsRepr⟩ := (hP.sum E X _ s fun i => ⟨_, (DefinableRelations.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨ft, htRepr⟩ := (hP.sum E X _ t fun i => ⟨_, (DefinableRelations.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := hSumAux E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) ft
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨fScaled, hfScaled⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨Qbar, algebraMap E Qbar ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', hScaleEq _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨fScaled, ?_⟩
  rw [hfScaled, e2, e1, hsRepr, htRepr, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E Qbar ∘ y₀) ∘ a π) = h at *
  have h3 : absoluteLogHeight2 t - absoluteLogHeight2 s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end ArithmeticCore.Vojta
