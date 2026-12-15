/- Reading edition
Derives the quadratic growth statement for the delta quantity from norm and mean degree
axioms, split model existence and submultiplicative weight norms, using the mean and
degree fields of the axioms.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

theorem delta_quadratic_growth_of_axioms : QuadraticGrowthStep := by
  intro ad hInput bu realSquareMatrix re L Ω F _ _ _ _ _ _ t ht hg C
  have hMean := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, hSpan, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) hSpan
  choose S M hM hB _ using hInput L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction ψ ∧
      mean2 ψ = mumfordCoeff n * avgLogCovolume (C.ν 2) (C.X.R 2 0) - 13 * avgLogCovolume (C.ν n) (C.X.R n 0) ∧
      ∀ (b : NormalizedPlace L t) (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsAdaptedModel C.X b.1 M' → S'.IsStableDegreeData →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - mumfordCoeff n) * M'.total_layout_size_le := by
    intro n hn
    obtain ⟨analyticOnUniv, -, ⟨r, e, snocVec, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨hLinIndep, hSpan2, -⟩ := dl.basis (C.ν n) r e (snocVec ▸ analyticOnUniv) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, snocVec⟩ ⟨hSpan, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, hUnSpec, hMemSet⟩ := realSquareMatrix L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : NormalizedPlace L t → ℝ), IsAdmissiblePlaceFunction χ → IsAdmissiblePlaceFunction (c • χ) := fun c χ h =>
      hMean.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have hStepsAdd : ∀ χ χ' : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction χ → IsAdmissiblePlaceFunction χ' → IsAdmissiblePlaceFunction (χ + χ') := fun χ χ' h h' =>
      hMean.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => size2 (determinantNorm Ω (C.ν n b) e)) +
      (mumfordCoeff n : ℝ) • fun b => size2 (determinantNorm Ω (C.ν 2 b) e')), hStepsAdd _ _ hUnSpec (hStepsAdd _ _ (sc _ _ hLinIndep) (sc _ _ v2)), ?_, ?_⟩
    · rw [hMean.linear2.add _ _ hUnSpec (hStepsAdd _ _ (sc _ _ hLinIndep) (sc _ _ v2)), hMean.linear2.add _ _ (sc _ _ hLinIndep) (sc _ _ v2),
        hMean.linear2.smul _ _ hLinIndep, hMean.linear2.smul _ _ v2, hMemSet, ← hSpan2, ← d2, snocVec, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, hPsi, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : NormalizedPlace L t) (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsAdaptedModel C.X b.1 M' → S'.IsStableDegreeData →
      M'.total_layout_size_le = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [mumfordCoeff]
  have del : ∀ b : NormalizedPlace L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ S.IsStableDegreeData ∧ s = M.total_layout_size_le} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => delta L C.X b.1 := by
    simpa only [del] using hMean.map₂ (fun x _ => x / 2) ψ ψ (by simp) hPsi hPsi
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - mumfordCoeff n) • fun b : NormalizedPlace L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, hMean.linear2.smul _ _ sd] at m1
  simp only [WeightedCopyFamily.twelveLambdaSubMeanDelta, WeightedCopyFamily.la, WeightedCopyFamily.meanDelta, mumfordCoeff] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end ArithmeticCore.ValuedFunctionFields.Conjugation
