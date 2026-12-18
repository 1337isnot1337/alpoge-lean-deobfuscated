/- Reading edition
Rewrites a log-prime weighted sum over the attached large prime support as a sum over
primes `P ≤ q₀ ^ 2` with `K₀ < P`, weighted by `log P` and Frobenius class shares.
Warnings: `windowProfileFamily2` and `bound5` are natural number parameters, not a
family or a bound, and `Support2` carries a meaningless suffix.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.F.FrobeniusOfEmbeddings

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.sum_logPrimeWeight_eq_frobeniusShare_sum {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B}
    {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ} (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * g (p.1.1.P : ℕ) (R.L' p).Frame2 =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, frobeniusShare L c P * g P c := by
  classical
  open ZetaTheory.FrobeniusOfEmbeddings in
  have hA : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * g (p.1.1.P : ℕ) (R.L' p).Frame2 =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), Support2.w.logPrimeWeight q * g (q.1.P : ℕ) (frobOfPlace q) := by
    rw [RefinedSetup.attachedLargePrimeSupport, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        Support2.w.logPrimeWeight q * g (q.1.P : ℕ) (frobOfPlace q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [eq_frobOfPlace_of_pow p.1 (R.L' p).Frame2 (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.hQK0)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hPLeQSq, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have hPNotDvdDiscr : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have hDiscrNeZero : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 hDiscrNeZero) ((dvd_abs _ _).2 hdvd)
    have h2 := R.hDiscrLe
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [card_hom_algClosure_eq_finrank (L := L) P hPNotDvdDiscr]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      Support2.w.logPrimeWeight q * g (q.1.P : ℕ) (frobOfPlace q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card Support2.w.D * g P (frobOfHom hPNotDvdDiscr ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, hPNotDvdDiscr⟩ : Place2 L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, hPLeQSq⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, sum_frobOfHom_eq_finrank_mul_share hPNotDvdDiscr (g P), Module.finrank_eq_card_basis Support2.w.b]
  have hCardNeZero : (Fintype.card Support2.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Support2.w.D := by
      rw [← Module.finrank_eq_card_basis Support2.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end ZetaTheory
