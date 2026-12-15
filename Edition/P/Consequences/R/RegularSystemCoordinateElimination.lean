/- Reading edition
Removes one exceptional free coordinate from a regular polynomial system while preserving
the original equations and controlling the increased polynomial bound.
-/

module
public import P.Consequences.C.CoordinateEliminationBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

theorem erase_of_regular_and_exceptional {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : IsRegularSystemAt T ρ x)
    (hρ : ∀ i ∉ T, Bounded2 m (ρ i)) (hex : Exceptional2 m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, IsRegularSystemAt (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, Bounded2 (eliminationBound m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, hErrorBound, hHx⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, hPolyBound10, h0, h1⟩ := hErrorBound.exists_bounded_simple_relation hH hHx hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun hWitness => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' hWitness
    exact t.2
  have hPb : Bounded2 ((m' + 1) ^ (m' + 1)) P := hPolyBound10.rename Subtype.val
  have hSqrtBound : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have hUpdateOutside : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v hWitness hKer => ?_⟩, fun i hi => ?_,
    hUpdateOutside⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [hUpdateOutside i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := hKer s hSqrtBound
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases hLogT : l ∈ T
        · rw [hWitness l (Finset.mem_erase.mpr ⟨hl, hLogT⟩), zero_mul]
        · rw [hPl l hLogT, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact hWitness l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := hKer i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [hUpdateOutside i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact Bounded2.mono (le_max_right _ _) hPb
    · rw [hUpdateOutside i (hnotMem i hi his)]
      exact Bounded2.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end Vojta

end ArithmeticResults.GeneratedCotangent2
