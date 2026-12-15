/- Reading edition
Homogenizes coordinate variables while leaving the parameter unweighted, at most doubling
the size bound and preserving evaluations where the chosen coordinate equals one.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta GeneratedCotangent2

variable {r : ℕ}

private def coordinateWeight6 : Option (Fin (r + 1)) → ℕ := fun v => v.elim 0 fun _ => 1

private theorem coord_weight_le_degree (d : Option (Fin (r + 1)) →₀ ℕ) :
    Finsupp.weight coordinateWeight6 d ≤ d.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with _ | i <;> simp [coordinateWeight6]

private def homogenizeExponent3 (o : Fin (r + 1)) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) : Option (Fin (r + 1)) →₀ ℕ :=
  d + Finsupp.single (some o) (N - Finsupp.weight coordinateWeight6 d)

private theorem weight_homogenize_exponent (o : Fin (r + 1)) {N : ℕ} {d : Option (Fin (r + 1)) →₀ ℕ}
    (hd : Finsupp.weight coordinateWeight6 d ≤ N) : Finsupp.weight coordinateWeight6 (homogenizeExponent3 o N d) = N := by
  rw [homogenizeExponent3, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp only [coordinateWeight6, Option.elim, smul_eq_mul, mul_one]
  omega

private def homogenizeAtChart (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    MvPolynomial (Option (Fin (r + 1))) ℤ :=
  ∑ d ∈ h.support, monomial (homogenizeExponent3 o h.totalDegree d) (h.coeff d)

private theorem exists_exponent_of_mem_homogenize (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    {e : Option (Fin (r + 1)) →₀ ℕ} (he : e ∈ (homogenizeAtChart o h).support) :
    ∃ d ∈ h.support, homogenizeExponent3 o h.totalDegree d = e := by
  classical
  obtain ⟨d, hd, h2⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact ⟨d, hd, (Finset.mem_singleton.1 (support_monomial_subset h2)).symm⟩

private theorem totalDegree_homogenize_on_le (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    (homogenizeAtChart o h).totalDegree ≤ 2 * h.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (homogenizeExponent3 o h.totalDegree d) ≤ _
  have h1 : Finsupp.degree d ≤ h.totalDegree := le_totalDegree hd
  have h2 := coord_weight_le_degree d
  rw [homogenizeExponent3, map_add, Finsupp.degree_single]
  omega

private theorem coeff_sum_homogenize_on_le (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    ∑ e ∈ (homogenizeAtChart o h).support, ((homogenizeAtChart o h).coeff e).natAbs ≤
      ∑ d ∈ h.support, (h.coeff d).natAbs := by
  classical
  calc _ ≤ ∑ e ∈ (homogenizeAtChart o h).support, ∑ d ∈ h.support,
        (if homogenizeExponent3 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [homogenizeAtChart, coeff_sum]
        refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        rw [coeff_monomial]
        split_ifs <;> simp
    _ = ∑ d ∈ h.support, ∑ e ∈ (homogenizeAtChart o h).support,
        (if homogenizeExponent3 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        simp only [Finset.sum_ite_eq]
        split_ifs <;> simp

private theorem isHomogeneous_aeval_of_weight {σ τ k : Type} [CommRing k] (w : σ → ℕ) (f : σ → MvPolynomial τ k)
    (hf : ∀ v, (f v).IsHomogeneous (w v)) {N : ℕ} (P : MvPolynomial σ ℤ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d = N) : (aeval f P).IsHomogeneous N := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hP d hd, Finsupp.weight_apply]
  have hSumEq : (d.sum fun i c => c • w i) = 0 + ∑ v ∈ d.support, w v * d v := by
    simp [Finsupp.sum, mul_comm]
  rw [hSumEq]
  exact (isHomogeneous_C τ (algebraMap ℤ k (P.coeff d))).mul
    (IsHomogeneous.prod d.support (fun v => f v ^ d v) (fun v => w v * d v) fun v _ => (hf v).pow (d v))

private theorem aeval_homogenized_monomial (o : Fin (r + 1)) {R : Type} [CommRing R] (t : R) (x : Fin (r + 1) → R)
    (hx : x o = 1) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) (c : ℤ) :
    aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial (homogenizeExponent3 o N d) c) =
      aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial, homogenizeExponent3, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index
    (h := fun (v : Option (Fin (r + 1))) (k : ℕ) => v.elim t x ^ k) (pow_zero _)]
  simp [hx]

theorem exists_bounded_homogenization {r : ℕ} (o : Fin (r + 1)) {n : ℕ} (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (hh : Bounded2 n h) :
    ∃ (H : MvPolynomial (Option (Fin (r + 1))) ℤ) (m : ℕ), Bounded2 (2 * n) H ∧
      (∀ (k : Type) [CommRing k] (θ : k), (specialise2 θ H).IsHomogeneous m) ∧
      ∀ (R : Type) [CommRing R] (t : R) (x : Fin (r + 1) → R), x o = 1 →
        aeval (fun v : Option (Fin (r + 1)) => v.elim t x) H = aeval (fun v : Option (Fin (r + 1)) => v.elim t x) h := by
  classical
  refine ⟨homogenizeAtChart o h, h.totalDegree, ⟨?_, ?_⟩, fun k _ θ => ?_, fun R _ t x hx => ?_⟩
  · exact (totalDegree_homogenize_on_le o h).trans (by have := hh.1; omega)
  · exact (coeff_sum_homogenize_on_le o h).trans
      (hh.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [GeneratedCotangent2.specialise2]
    refine isHomogeneous_aeval_of_weight coordinateWeight6 _ (fun v => ?_) _ fun e he => ?_
    · rcases v with _ | l
      exacts [isHomogeneous_C _ θ, isHomogeneous_X _ l]
    · obtain ⟨d, hd, rfl⟩ := exists_exponent_of_mem_homogenize o h he
      exact weight_homogenize_exponent o ((coord_weight_le_degree d).trans (le_totalDegree hd))
  · rw [homogenizeAtChart, map_sum]
    conv_rhs => rw [h.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => aeval_homogenized_monomial o t x hx _ d _

end ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
