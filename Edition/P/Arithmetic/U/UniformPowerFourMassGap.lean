/- Reading edition
An assembly lemma that combines positivity, Witt weight, growth and submultiplicativity
inputs to prove the uniform power four mass gap for valued function field configurations.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem uniform_power_four_mass_gap_holds : CountImplication := by
  intro hA hB hM hP hS hc hpo hTorus hL hK L Ω F _ _ _ _ _ _ t hb hg C hCProp r d₀ d a₀ a hs
  have hMean := hA.mean L Ω t hb
  have hDegree := hA.degree L Ω t hb F F F
  have hI := hMean.linear2
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hMassLe4, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, hScEq⟩ := hc L Ω t hb C.N
  obtain ⟨hWitness, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := hTorus L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs hCProp e he
  obtain ⟨hBasis, mv, -, -⟩ := hDegree.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, hsjEq⟩ := hMean.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : NormalizedPlace L t → ℝ), IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction ψ →
      IsAdmissiblePlaceFunction (fun b => x * φ b + y * ψ b) ∧ mean2 (fun b => x * φ b + y * ψ b) = x * mean2 φ + y * mean2 ψ := by
    intro x y φ ψ h1 h2
    refine ⟨hMean.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (hMean.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (hMean.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ hBasis sj
  obtain ⟨s2, hCombEq⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * size2 (determinantNorm Ω (C.ν 2 b) e) + -1 * size2 (b.1 (wronskianDet C.X a₀ a e))) + -1 * heightCorrection C.N b) =
      wronskianDefect C a₀ a e := by
    funext b
    simp only [wronskianDefect]
    ring
  rw [e2] at s2 hCombEq
  rw [m1, ← mv, hsjEq, hScEq] at hCombEq
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) hCProp) hWitness _ s2 fun b => (hl b).1
  have hk : C.twelveLambdaSubMeanDelta = 12 * ((avgLogCovolume (C.ν 2) (C.X.R 2 0) + C.meanDelta) / 13) - C.meanDelta := rfl
  have hd : mean2 (fun b : NormalizedPlace L t => delta L C.X b.1) = C.meanDelta := rfl
  obtain ⟨sd, hDropEq⟩ := hDegree.drop_eq _ _ _ hν hh
  obtain ⟨hBigComb, hBigCombEq⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ hMassLe4 s2
  have h3 := hI.mono hMean.both sd hBigComb fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨hCurveVanish, hCurveEq⟩ := lin (10 ^ 12) (-1) _ _ hMassLe4 s2
  obtain ⟨hSumSmooth, hSumEq⟩ := lin 1 1 _ _ sc hCurveVanish
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft hSumSmooth fun b v hWitness => by
    rw [hf v hWitness]
    refine ((hl b).2.2 v hWitness).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v hWitness).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ derivationResidueSum C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [hBigCombEq, hd, ← hDropEq] at h3
  rw [hSumEq, hCurveEq, hScEq, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := hMean.exists_local_uniformizer_pow_factorization C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
