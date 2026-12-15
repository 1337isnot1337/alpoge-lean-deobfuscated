/- Reading edition
Represents elements of an orthonormally spanned subspace as basis combinations, deriving
norm homogeneity, definiteness, and mean monotonicity, then proves generic line facts from
norm and mean axioms.
-/

import P.Arithmetic.H.HeightInequalityFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

namespace OrthonormalSpan

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem exists_orthonormal_repr (h : HasOrthogonalBasis b ν W) {v : V} (hWitness : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), IsOrthonormal2 b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at hWitness
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hWitness
  exact ⟨r, e, a, he, ha⟩

theorem norm_smul2 (h : HasOrthogonalBasis b ν W) {v : V} (hWitness : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := exists_orthonormal_repr h hWitness
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem eq_zero_of_norm_eq_zero (h : HasOrthogonalBasis b ν W) {v : V} (hWitness : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := exists_orthonormal_repr h hWitness
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem neg_log_le_of_le2 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : size2 y ≤ size2 x := by
  unfold size2
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem first_moment_mono2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : MeanValueAxioms L t)
    {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) (h : ∀ b, φ b ≤ ψ b) : mean2 φ ≤ mean2 ψ := by
  have hd : IsAdmissiblePlaceFunction fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.linear2.add _ _ hd hφ]
  have := hm.linear2.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end OrthonormalSpan

open Module OrthonormalSpan
open scoped NNReal

theorem generic_line_facts_of_axioms : LinearFormDegreeBoundCriterion := by
  unfold LinearFormDegreeBoundCriterion LinearFormDegreeBounds
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have hDegree := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, hWitness, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ hWitness, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : NormalizedPlace L t, ∃ v ∈ W, l v = 1 ∧ ν b v = quotientNorm2 (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).quotient2 (ν b) l W (hW.1 b)).2 1 h1
  have hQuotientMulLe : ∀ (b : NormalizedPlace L t) v, v ∈ W → l v ≠ 0 → quotientNorm2 (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v hWitness hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : quotientNorm2 (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ hWitness, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [norm_smul2 (hW.1 b) hWitness, map_inv₀] at hle
    calc quotientNorm2 (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have hQuotientPos : ∀ b : NormalizedPlace L t, 0 < quotientNorm2 (ν b) l W 1 := fun b => by
    obtain ⟨v, hWitness, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := eq_zero_of_norm_eq_zero (hW.1 b) hWitness h0
    simp [this] at hlv
  have hLeQuotient : ∀ b : NormalizedPlace L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ quotientNorm2 (ν b) l W 1 := by
    intro b h
    obtain ⟨v, hWitness, hlv, he⟩ := hq b
    have := h v hWitness
    rwa [hlv, map_one, one_mul, he] at this
  have hInfLe5 : ∀ b : NormalizedPlace L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → quotientNorm2 (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, hWitness, hlv, hWitnessBound⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((hQuotientMulLe b v hWitness hlv).trans (hWitnessBound.trans_eq (mul_comm _ _))) hb
  have hQ := hd.shift_div_gen_eq ν l W hW
  have hLine := hDegree.line (fun b => quotientNorm2 (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have hDegreeDiff : avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker l) = mean2 fun b => size2 (quotientNorm2 (ν b) l W 1) := by
    rw [← hQ.2, htop, hLine.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => size2 (φ b)) = fun b => size2 (quotientNorm2 (ν b) l W 1) :=
      funext fun b => congrArg size2 (le_antisymm (hLeQuotient b (h b).1) (hInfLe5 b (h b).2))
    rw [e]
    exact hLine.1
  · rw [hDegreeDiff]
    exact first_moment_mono2 hm hLine.1 hS fun b => neg_log_le_of_le2 (pos_iff_ne_zero.2 (hφ b)) (hLeQuotient b (h b))
  · rw [hDegreeDiff]
    exact first_moment_mono2 hm hS hLine.1 fun b => neg_log_le_of_le2 (hQuotientPos b) (hInfLe5 b (h b))

end ArithmeticCore.ValuedFunctionFields.Height
