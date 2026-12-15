/- Reading edition
Establishes finite probability estimates, counts residues near modular boundaries, proves
quotient stability under bounded perturbations, and transfers matrix invertibility to a
divisor modulus.
-/

module

public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ModularBoundaryEstimates

open AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem nondegenerate_comp_bijective2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ}
    (hf : Function.Bijective f) : Uniform2 (fun ω => f (E ω)) :=
  nondegenerate_comp_equiv h (Equiv.ofBijective f hf)

theorem nondegenerate_eval9 {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m] {Y : SampleDomain → J → ZMod m}
    (h : Uniform2 Y) (j : J) : Uniform2 (fun ω => Y ω j) :=
  ((nondegenerate_family_iff (E := fun α ω => Y ω α)).mp h).1 j

theorem prob_mono18 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem measure_finset_exists_le_sum {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem prob_mem_finset_eq_card_div_card {Γ : Type} [Fintype Γ] [DecidableEq Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (s : Finset Γ) :
    prob (fun ω => E ω ∈ s) = (s.card : ℝ) / Fintype.card Γ := by
  classical
  rw [prob_pred_eq_sum h.1 (fun c => c ∈ s) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

theorem card_boundary_residues_le (m S : ℕ) [NeZero m] :
    ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S ∨ m ≤ x.val + S)).card ≤ 2 * S := by
  classical
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            simpa using hx
          · intro x _ y _ hxy
            exact ZMod.val_injective m hxy
      _ = S := Finset.card_range S
  have h2 : ((Finset.univ : Finset (ZMod m)).filter (fun x => m ≤ x.val + S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => m - 1 - x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            have := x.val_lt
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x _ y _ hxy
            have := x.val_lt
            have := y.val_lt
            simp only at hxy
            exact ZMod.val_injective m (by omega)
      _ = S := Finset.card_range S
  omega

theorem div_add_mul_eq_div_of_interior {q m A B S : ℤ} (hq : 0 < q) (hm : 0 < m) (hA : |A| ≤ S * q) (h1 : S ≤ B % m)
    (h2 : B % m + S < m) : (A + q * B) / (q * m) = B / m := by
  have hqm : 0 < q * m := mul_pos hq hm
  have hB := Int.mul_ediv_add_emod B m
  have hA1 := abs_le.mp hA
  have hQSMulLeQMod : q * S ≤ q * (B % m) := mul_le_mul_of_nonneg_left h1 hq.le
  have hQMulModAddSLtQM : q * (B % m + S) < q * m := mul_lt_mul_of_pos_left h2 hq
  have hQuotMulLeSum : B / m * (q * m) ≤ A + q * B := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have hSumLtSuccQuotMul : A + q * B < (B / m + 1) * (q * m) := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have e1 : B / m ≤ (A + q * B) / (q * m) := (Int.le_ediv_iff_mul_le hqm).mpr hQuotMulLeSum
  have e2 : (A + q * B) / (q * m) < B / m + 1 := (Int.ediv_lt_iff_lt_mul hqm).mpr hSumLtSuccQuotMul
  exact le_antisymm (Int.lt_add_one_iff.mp e2) e1

theorem mulVec_bijective_of_unit_mod_mul {J : Type} [Fintype J] [DecidableEq J] (q'' m : ℕ) [NeZero m]
    (g : Matrix J J ℤ) (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) :
    Function.Bijective (g.map (Int.cast : ℤ → ZMod m)).mulVec := by
  have hd : m ∣ q'' * m := Dvd.intro_left q'' rfl
  have e : (g.map (Int.cast : ℤ → ZMod (q'' * m))).map (ZMod.castHom hd (ZMod m)) =
      g.map (Int.cast : ℤ → ZMod m) := by
    ext i k
    simp only [Matrix.map_apply, map_intCast]
  have hu : IsUnit (g.map (Int.cast : ℤ → ZMod m)) := by
    have := hg.map (ZMod.castHom hd (ZMod m)).mapMatrix
    rwa [RingHom.mapMatrix_apply, e] at this
  exact Finite.surjective_iff_bijective.mp (Matrix.mulVec_surjective_iff_isUnit.mpr hu)

end ZetaTheory.GridApproximation.ModularBoundaryEstimates
