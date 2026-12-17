/- Reading edition
Derives `PrimeTorsionTranslationCoordinates` from a `ProjectiveHeightLaws`
hypothesis (`indexed_point_condition_of_height`; the binder `hk` is that
hypothesis and has nothing to do with the later `k`). Witnesses are chosen over
triples `Fin (l * card ι + 1) × ι × Fin l`, not index by index. The height
hypothesis enters only through `exists_nontrivial_fourier_coeff_height_le`,
which selects the triple `(c, i, r)`; the proof then uses the primitive root
`zetaZero ^ r.1` and `fourier_sum_shift`. Warning: `hFixed` is a membership
fact, not a fixed-point equation, and `lam` is an imported denominator factor
whose definition is not in this file.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.T.TorsionFourierHeightReduction
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open Matrix TorsionFourierReduction
open Fintype (card)

theorem indexed_point_condition_of_height (hk : ProjectiveHeightLaws) : PrimeTorsionTranslationCoordinates := by
  intro ι T _ _ x L k l b zetaZero additionLaw inj hl prodB lb hζ hFixed hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => exists_matrix_for_torsion_fourier_sum additionLaw hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem hFixed p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, hrPos, h1, h2, h3⟩ := exists_nontrivial_fourier_coeff_height_le additionLaw hk inj hl prodB lb hζ a
    have pr : IsPrimitiveRoot (zetaZero ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hrPos r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, zetaZero ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [fourier_sum_shift (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end CanonicalHeights2.P
