/- Reading edition
Shows binomial shear matrices are unimodular, node transforms are injective and preserve
nondegeneracy, and bounds the mismatch probability after shearing integer lifts using the
3^r coefficient growth estimate.
-/

module

public import P.Zeta.N.NodeRowTransform
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.C.CoupledModularShiftApproximations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Pair

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem probability_exists_le_sum {ι : Type} (s : Finset ι) (B : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, prob (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (Locality.prob_eq_zero fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (FiniteProbability.event_measure_le_add_of_imp_or (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem exists_nondegenerate_pair_approximation {m : ℕ} [NeZero m] (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α))
    (hNondegPair10 : Uniform2 (pair2 X A)) (E : SampleDomain → Φ × Fin (r + 1) → ZMod m) (hE : Uniform2 E) {t : ℝ}
    (hErrLe11 : ∀ α, prob (fun o => E o α ≠ project2 m (lift2 fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : SampleDomain → Φ × Fin (r + 1) → ZMod m, Uniform2 (pair2 E₁ A) ∧
      (∀ α, prob (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, prob (fun o => E₁ o α ≠ project2 m (lift2 fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, hIndepA2⟩ := nondegenerate_pair_iff.1 hNondegPair10
  set V : SampleDomain → Φ × Fin (r + 1) → ZMod m := fun o α => project2 m (lift2 fun o' => X o' α) o with hVDef
  have hV : determinedBy V X := fun ω ω' h => by
    funext α
    simp only [hVDef, project2, lift2, h]
  obtain ⟨E₁, hEOneSpec, hind, hpr⟩ := TowerApproximation.exists_indep_coupling_le_error hIndepA2 hV hE
  have hEOneIndepA : Indep E₁ A := FiniteProbability.indep_of_determined_left hind (Locality.fst_factors_through_pair E₁ X)
  have hunion : prob (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc prob (fun o => E o ≠ V o) ≤ prob (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          FiniteProbability.prob_mono fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), prob (fun o => E o α ≠ V o α) := probability_exists_le_sum _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => hErrLe11 α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : prob (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, nondegenerate_pair_iff.2 ⟨hEOneSpec, hA, hEOneIndepA⟩, fun α => ?_, fun α => ?_⟩
  · refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (FiniteProbability.prob_mono (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem shearMatrix_det_eq_one {R : Type*} [CommRing R] (r : ℕ) (s : R) : (pascalShiftMatrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pascalShiftMatrix]
  · intro i j hij
    simp [pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem binomialMatrix_injective {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (binomialMatrix (r := r) s) := by
  intro x y h
  have hu : IsUnit (pascalShiftMatrix r s).det := by rw [shearMatrix_det_eq_one]; exact isUnit_one
  have h' := congrArg (fun z => ((pascalShiftMatrix r s)⁻¹).mulVec z) h
  simp only [binomialMatrix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem nodeTransform_injective {m : ℕ} (v : IntegralProjectivePoint) :
    Function.Injective (nodeTransform (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [nodeTransform] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply binomialMatrix_injective (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def shearEquiv6 (m : ℕ) [NeZero m] (v : IntegralProjectivePoint) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (nodeTransform_injective v))

theorem nondegenerate_pair_transform_left {m : ℕ} [NeZero m] (v : IntegralProjectivePoint) {Γ : Type} [Fintype Γ]
    {E₁ : SampleDomain → Φ × Fin (r + 1) → ZMod m} {Z : SampleDomain → Γ} (h : Uniform2 (pair2 E₁ Z)) :
    Uniform2 (pair2 (fun o => nodeTransform v (E₁ o)) Z) :=
  Locality.nondegenerate_comp_equiv h ((shearEquiv6 (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def prodPiZModEquiv (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mutuallyIndep_of_nondegenerate_pair {m : ℕ} [NeZero m] {F : SampleDomain → Φ × Fin (r + 1) → ZMod m} {A : SampleDomain → ∀ α, ZMod (Q α)}
    (h : Uniform2 (pair2 F A)) :
    mutuallyIndep (fun α => pair2 (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, Uniform2 (pair2 (fun o => F o α) (fun o => A o α)) := by
  have hu := Locality.nondegenerate_comp_equiv h (prodPiZModEquiv (Q := Q) m)
  have h2 := (nondegenerate_family_iff (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem nodeTransform_congr_row {m : ℕ} (v : IntegralProjectivePoint) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : nodeTransform v e α = nodeTransform v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show binomialMatrix (u : ZMod m) (fun l => e (α.1, l)) α.2 = binomialMatrix (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem binomialMatrix_intCast {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((binomialMatrix u x i : ℤ) : ZMod m) = binomialMatrix (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem nodeTransform_intCast {m : ℕ} (v : IntegralProjectivePoint) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    nodeTransform v (fun β => (x β : ZMod m)) α = ((transformRows v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (binomialMatrix_intCast u (fun l => x (α.1, l)) α.2).symm

private theorem choose_mul_two_pow_le_three_pow (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem abs_frameTransform_le (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(transformRows v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := hWitness u rfl
    show |((binomialMatrix u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hBinomialTermBound : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast choose_mul_two_pow_le_three_pow _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => hBinomialTermBound l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem prob_shifted_mismatch_le {m : ℕ} [NeZero m] (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A))
    (E₁ : SampleDomain → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, prob (fun o => E₁ o β ≠ project2 m (lift2 fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    prob (fun o => nodeTransform v (E₁ o) α + project2 m (lift2 fun o' => A o' α) o ≠
             project2 m (lift2 fun o' => addLift (A o') (transformRows v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, hIndepA2⟩ := nondegenerate_pair_iff.1 hNondegPair10
  have hANondeg : Uniform2 fun o => A o α := ((nondegenerate_family_iff (E := fun β o => A o β)).1 hA).1 α
  set d : SampleDomain → ℤ := fun o => transformRows v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono hIndepA2.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    abs_frameTransform_le v hWitness (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hANondeg hI hb
  have hrows : prob (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ project2 m (lift2 fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (probability_exists_le_sum _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ project2 m (lift2 fun o' => X o' (α.1, l)) o)
    (C := fun o => lift2 (shift2 (fun o => A o α) d) o ≠ lift2 (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC hContra
    apply hContra
    push Not at hB hC
    have e1 : nodeTransform v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [nodeTransform_congr_row v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact nodeTransform_intCast v _ α
    rw [e1]
    change (d o : ZMod m) + ((lift2 (fun o => A o α) o : ℤ) : ZMod m) = ((lift2 (shift2 (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end ZetaTheory.Pair
