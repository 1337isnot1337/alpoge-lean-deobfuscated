/- Reading edition
Records that q-expansions with coefficients in prescribed additive subgroups are closed
under products whenever the subgroups multiply into a target, and closed under powers for
subrings.
-/

module
public import P.Consequences.Q.QExpansionShiftAltPredicatePart2
public import P.Consequences.A.AdditiveClosureOfShiftedQExpansionsPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem HasQExpansionIn.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : HasQExpansionIn N I f)
    (hg : HasQExpansionIn N J g) : HasQExpansionIn N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, hSupport⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := HasShiftedQExpansion.summable_norm_q_param hN ⟨hfd, hSupport⟩ τ
  have hExpansion := HasShiftedQExpansion.summable_norm_q_param hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hCeil => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
    rw [← hCeil, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa hExpansion).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hExpansion, (hSupport τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem HasQExpansionIn.pow (hN : 0 < N) {S : Subring ℂ} (hf : HasQExpansionIn N S.toAddSubgroup f) (n : ℕ) :
    HasQExpansionIn N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using HasQExpansionIn.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact HasQExpansionIn.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end ArithmeticResults
