/- Reading edition
Proves weighted homogeneity under Teichmüller scaling and shows that inverse matrix
substitution recovers the original evaluation of Witt coordinate polynomials.
-/

module
public import P.Roth.W.WittHomogenizationAndSubstitutionSpecs
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem ev_teichmuller_mul_monomial2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (x : S) (z : CoordinateFamily p ι S) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem weight_eq_indexWeight_mul_pow {ι : Type} {m : ℕ} (a : WittMultiIndex fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : indexWeight p 1 (a + b) = indexWeight p 1 a + indexWeight p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, coordWeight, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem map_ev_map_C6 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w : CoordinateFamily p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : CoordPolynomial K dep →+* S) (WittVector.map (C : K →+* CoordPolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem ev_matrixActionFamily_comp {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S : Type} [CommRing S]
    [Algebra K S] (w z : CoordinateFamily p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : CoordPolynomial K fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [ev_map_eq (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : CoordPolynomial K _ →+* S)
      (∑ j, WittVector.map (C : K →+* CoordPolynomial K fun _ : Fin N => m + 1) (A l j) * wittVariables p (fun _ : Fin N => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, map_ev_map_C6]
  congr 1
  exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem sum_mul_sum_eq_of_mul_eq_one {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB : A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem exact_weight_homogeneity : ExactWeightTeichmullerScaling := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : CoordIndex (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p : ℝ) ^ m := by
    intro a ha
    have hd : indexWeight p 1 a = γ := by
      rw [exactWeight, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [weight_eq_indexWeight_mul_pow, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : CoordIndex (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p : ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : CoordPolynomial K fun _ : Fin N => m + 1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, ev_teichmuller_mul_monomial2, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem inverse_substitution_spec : InverseMatrixActionCancellation := by
  intro p _ K _ _ m N matrix hDetCoeffZeroNe S _ _ z P
  have hu : IsUnit matrix.det := WittVector.isUnit_of_coeff_zero_ne_zero _ hDetCoeffZeroNe
  exact ev_matrixActionFamily_comp matrix⁻¹ _ z (sum_mul_sum_eq_of_mul_eq_one (Matrix.nonsing_inv_mul matrix hu) z) P

end ArithmeticCore.Roth2.Subspace2
