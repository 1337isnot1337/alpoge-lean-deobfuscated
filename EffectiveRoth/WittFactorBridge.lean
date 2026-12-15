import EffectiveRoth.WittFactorization
import EffectiveRoth.WittSetup

/-!
# Bridge from Witt linear factorization to truncated Witt forms

Reading edition of project 11, `P.M75506` (lines 44–50) and `P.M36574` (lines 9–26).
Applies `witt_linear_factorization` (`P.M42982`) to show that evaluating a squarefree
homogeneous binary form `F` at the depth-`n` Witt coordinate variables agrees up to level `n`
with the product of `linearWittForm`s.
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M36574 · lines 9–26 · P.M75506 · lines 44–50
/-- Coefficientwise factorization of `wittEvalForm p n F` into separated `linearWittForm`s
(`w630417 : w376483`). -/
theorem witt_form_linear_factorization :
    ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ),
      1 ≤ d → F.IsHomogeneous d → ¬ (p : ℤ) ∣ evalForm F 1 0 →
      Squarefree (MvPolynomial.map (Int.castRingHom (PrimeFieldClosure p)) F) →
      ∃ α β : Fin d → WittVector p (PrimeFieldClosure p),
        (∀ j < n, (wittEvalForm p n F).coeff j = (∏ i, linearWittForm p n (α i) (β i)).coeff j) ∧
        (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧
        ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := witt_linear_factorization p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittEvalForm p n F = eval₂Hom
      (WittVector.map (algebraMap (PrimeFieldClosure p)
        (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))))
      (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p))
      (MvPolynomial.map (Int.castRingHom (WittVector p (PrimeFieldClosure p))) F) := by
    rw [wittEvalForm, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hprod : wittEvalForm p n F = ∏ i, linearWittForm p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [linearWittForm]
  rw [hprod]

end EffectiveRothReading
