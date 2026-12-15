/- Reading edition
Shows frequency traces are additive and theta monomial terms multiply, proving that
admissible Fourier expansions over a subfield are closed under products.
-/

module
public import P.AbelianHeights.A.AdmissibleThetaFourierExpansions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem frequency_trace_add (m m' : SymmetricIndex g → ℤ) :
    frequencyTrace (m + m') = frequencyTrace m + frequencyTrace m' := by
  simp [frequencyTrace, Finset.sum_add_distrib]

private theorem mul11 (M d d' : ℕ) (m m' : SymmetricIndex g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    homogeneousFourierTerm M (d + d') (m + m') x = homogeneousFourierTerm M d m x * homogeneousFourierTerm M d' m' x := by
  simp only [homogeneousFourierTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem hasAdmissibleFourierExpansion.mul {L : Subfield ℂ} {M : ℕ} {F G : SiegelChartAlgebra g} (hF : hasAdmissibleFourierExpansion L M F)
    (hG : hasAdmissibleFourierExpansion L M G) : hasAdmissibleFourierExpansion L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', hdBound, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (hdBound D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [frequency_trace_add] at ht
    have h1 := frequency_trace_nonneg (hm i)
    have h2 := frequency_trace_nonneg (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨hFSum, hFSummable⟩ := hF x
    obtain ⟨hGSum, hGSummable⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * homogeneousFourierTerm M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * homogeneousFourierTerm M (d p.1) (m p.1) x.1 * (b p.2 * homogeneousFourierTerm M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [mul11]
      ring
    simp only [key]
    refine ⟨?_, hFSummable.mul_norm hGSummable⟩
    have hMulApply : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [hMulApply, ← hFSum.tsum_eq, ← hGSum.tsum_eq, tsum_mul_tsum_of_summable_norm hFSummable hGSummable]
    exact (summable_mul_of_summable_norm hFSummable hGSummable).hasSum

end ArithmeticCore.AbelianHeights2
