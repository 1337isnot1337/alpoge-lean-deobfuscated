/- Reading edition
Constructs a finite family of logarithmic Jacobians whose valuations control iterated
derivatives up to a prescribed order across valuation subrings containing the coordinates.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions
import P.AdditionalResults.I.IteratedIndexedDerivation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section

namespace SecondAuxIndex
section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]
def Control (D : ι → Derivation k Ω Ω) (O : ValuationSubring Ω) (r : O.ValueGroup) : ℕ → O.ValueGroup → Ω → Prop
  | 0, κ, x => O.valuation x ≤ κ
  | m + 1, κ, x => O.valuation x ≤ κ ∧ ∀ b, Control D O r m (r * κ) (D b x)

variable {D : ι → Derivation k Ω Ω} {O : ValuationSubring Ω} {r κ κ' : O.ValueGroup} {m : ℕ} {x x' : Ω}
theorem Control.le (h : Control D O r m κ x) : O.valuation x ≤ κ := by
  cases m with
  | zero => exact h
  | succ m => exact h.1
theorem Control.mono (h : Control D O r m κ x) (hκ : κ ≤ κ') : Control D O r m κ' x := by
  induction m generalizing κ κ' x with
  | zero => exact h.le.trans hκ
  | succ m ih => exact ⟨h.le.trans hκ, fun b => ih (h.2 b) (mul_le_mul' le_rfl hκ)⟩
theorem Control.of_succ5 (h : Control D O r (m + 1) κ x) : Control D O r m κ x := by
  induction m generalizing κ x with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, fun b => ih (h.2 b)⟩
theorem Control.topPath : Control D O r m κ 0 := by
  have h : ∀ c : O.ValueGroup, O.valuation 0 ≤ c := fun c => by rw [map_zero]; exact zero_le'
  induction m generalizing κ with
  | zero => exact h _
  | succ m ih => exact ⟨h _, fun b => by rw [map_zero]; exact ih⟩
theorem Control.add (h : Control D O r m κ x) (h' : Control D O r m κ x') : Control D O r m κ (x + x') := by
  induction m generalizing κ x x' with
  | zero => exact O.valuation.map_add_le h.le h'.le
  | succ m ih => exact ⟨O.valuation.map_add_le h.le h'.le, fun b => by rw [map_add]; exact ih (h.2 b) (h'.2 b)⟩
theorem Control.neg2 (h : Control D O r m κ x) : Control D O r m κ (-x) := by
  induction m generalizing κ x with
  | zero => exact (O.valuation.map_neg x).le.trans h.le
  | succ m ih => exact ⟨(O.valuation.map_neg x).le.trans h.le, fun b => by rw [map_neg]; exact ih (h.2 b)⟩
theorem Control.mul (h : Control D O r m κ x) (h' : Control D O r m κ' x') : Control D O r m (κ * κ') (x * x') := by
  induction m generalizing κ κ' x x' with
  | zero => exact (map_mul O.valuation x x').le.trans (mul_le_mul' h.le h'.le)
  | succ m ih =>
    refine ⟨(map_mul O.valuation x x').le.trans (mul_le_mul' h.le h'.le), fun b => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((ih h.of_succ5 (h'.2 b)).mono (mul_left_comm κ r κ').le).add
      ((ih h'.of_succ5 (h.2 b)).mono (by rw [mul_left_comm, mul_comm κ']))
theorem Control.sum2 {α : Type} (s : Finset α) (f : α → Ω) (h : ∀ a ∈ s, Control D O r m κ (f a)) : Control D O r m κ (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => Control.add) Control.topPath h
theorem Control.const (h : x ∈ O) (h0 : ∀ b, D b x = 0) : Control D O r m 1 x := by
  cases m with
  | zero => exact (O.valuation_le_one_iff x).2 h
  | succ m => exact ⟨(O.valuation_le_one_iff x).2 h, fun b => by rw [h0]; exact Control.topPath⟩
theorem Control.coord2 (hr : 1 ≤ r) (h : x ∈ O) (h0 : ∀ b, D b x = 1 ∨ D b x = 0) : Control D O r m 1 x := by
  cases m with
  | zero => exact (O.valuation_le_one_iff x).2 h
  | succ m =>
    refine ⟨(O.valuation_le_one_iff x).2 h, fun b => ?_⟩
    rcases h0 b with e | e <;> rw [e]
    · exact (Control.const O.one_mem fun b => (D b).map_one_eq_zero).mono (by rwa [mul_one])
    · exact Control.topPath
theorem shift_derivation_append_singleton (l : List ι) (b : ι) (x : Ω) : shiftDerivation D (l ++ [b]) x = shiftDerivation D l (D b x) := by
  simp [shiftDerivation]
theorem linear_approach_iff_iterate_bounds : Control D O r m κ x ↔ ∀ l : List ι, l.length ≤ m → O.valuation (shiftDerivation D l x) ≤ r ^ l.length * κ := by
  induction m generalizing κ x with
  | zero =>
    refine ⟨fun h l hl => ?_, fun h => ?_⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
      simpa [shiftDerivation] using h.le
    · simpa [shiftDerivation, Control] using h [] le_rfl
  | succ m ih =>
    refine ⟨fun h l hl => ?_, fun h => ⟨by simpa [shiftDerivation] using h [] (Nat.zero_le _), fun b => ih.2 fun l hl => ?_⟩⟩
    · induction l using List.reverseRecOn with
      | nil => simpa [shiftDerivation] using h.le
      | append_singleton l b _ =>
        rw [List.length_append, List.length_singleton] at hl ⊢
        rw [shift_derivation_append_singleton, pow_succ, mul_assoc]
        exact ih.1 (h.2 b) l (by omega)
    · have := h (l ++ [b]) (by rw [List.length_append, List.length_singleton]; omega)
      rwa [shift_derivation_append_singleton, List.length_append, List.length_singleton, pow_succ, mul_assoc] at this
theorem valuation_le_iff_div_mem3 (O : ValuationSubring Ω) (h : x' ≠ 0) : O.valuation x ≤ O.valuation x' ↔ x / x' ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 h))]
end
end SecondAuxIndex

section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {n t : ℕ}
def logJacobianDet2 (D : Fin n → Derivation k Ω Ω) (u : Fin n → Ω) : Ω := (Matrix.of fun a i => D a (u i) / u i).det

theorem derivation_mem_supported {R : Type} [Field R] [CharZero R] [Algebra R Ω] (D : Derivation R Ω Ω) (s : Set Ω)
    (E : IntermediateField R Ω) (hs : s ⊆ E) (V : Submodule E Ω) (h : ∀ a ∈ s, D a ∈ V) {a : Ω} (ha : a ∈ E)
    (h' : IsAlgebraic (adjoin R s) a) : D a ∈ V := by
  have hMulMem : ∀ x ∈ E, ∀ v ∈ V, x * v ∈ V := fun x hx v hv => V.smul_mem ⟨x, hx⟩ hv
  have hle : adjoin R s ≤ E := adjoin_le_iff.2 hs
  have h1 : ∀ b ∈ adjoin R s, D b ∈ V := fun b hb => by
    induction hb using adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap c => rw [D.map_algebraMap]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | inv x hx h2 =>
      rw [D.leibniz_inv, smul_eq_mul]
      exact hMulMem _ (neg_mem (pow_mem (inv_mem (hle hx)) 2)) _ h2
    | mul x y hx hy h2 h3 =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact V.add_mem (hMulMem _ (hle hx) _ h3) (hMulMem _ (hle hy) _ h2)
  have h2 : ∀ p : Polynomial (adjoin R s), Polynomial.aeval a p ∈ E ∧
      D (Polynomial.aeval a p) - Polynomial.aeval a p.derivative * D a ∈ V := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
      have := V.add_mem hp.2 hq.2
      rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
      exact this
    | monomial m c =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem (hle c.2) (pow_mem ha m), ?_⟩
      have e : D (algebraMap (adjoin R s) Ω c * a ^ m) - algebraMap (adjoin R s) Ω (c * m) * a ^ (m - 1) * D a =
          a ^ m * D (algebraMap (adjoin R s) Ω c) := by
        rw [D.leibniz, D.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul]
        simp only [smul_eq_mul]
        ring
      rw [e]
      exact hMulMem _ (pow_mem ha m) _ (h1 c c.2)
  haveI : CharZero (adjoin R s) := charZero_of_injective_algebraMap (algebraMap R (adjoin R s)).injective
  have h3 : Polynomial.aeval a (minpoly (adjoin R s) a).derivative ≠ 0 :=
    (minpoly.irreducible h'.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have h4 := (h2 (minpoly (adjoin R s) a)).2
  rw [minpoly.aeval, map_zero, zero_sub] at h4
  have h5 := hMulMem _ (inv_mem (h2 (minpoly (adjoin R s) a).derivative).1) _ (V.neg_mem_iff.1 h4)
  rwa [inv_mul_cancel_left₀ h3] at h5

theorem log_jacobian_inv_and_deriv_mem (D : Fin n → Derivation k Ω Ω) (y u : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (hu : logJacobianDet2 D u ≠ 0) (R : Subring Ω) (S : Set Ω) (hyS : ∀ b, y b ∈ S ∧ y b ∈ R)
    (h : ∀ g ∈ S, ∀ i, logJacobianDet2 D (Function.update u i g) / logJacobianDet2 D u ∈ R) :
    (logJacobianDet2 D u)⁻¹ ∈ R ∧ ∀ g ∈ S, ∀ a, (logJacobianDet2 D u)⁻¹ * (D a g / g) ∈ R := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) Ω, M = Matrix.of fun a i => D a (u i) / u i := ⟨_, rfl⟩
  have hd : M.det = logJacobianDet2 D u := by rw [hM]; rfl
  have hLogDeriv : ∀ g a, ∑ i, M a i * (logJacobianDet2 D (Function.update u i g) / logJacobianDet2 D u) = D a g / g := fun g a => by
    have h1 := congrFun (Matrix.mulVec_cramer M fun a => D a g / g) a
    have h2 : ∀ i, Matrix.cramer M (fun a => D a g / g) i = logJacobianDet2 D (Function.update u i g) := fun i => by
      rw [Matrix.cramer_apply, logJacobianDet2]
      congr 1
      ext a j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Matrix.updateCol_ne hj, Function.update_of_ne hj, hM]
    simp only [Matrix.mulVec, dotProduct, h2, Pi.smul_apply, smul_eq_mul, hd] at h1
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, h1]
    exact mul_div_cancel_left₀ _ hu
  have hy0 : ∀ b, y b ≠ 0 := fun b e => by simpa [e] using hy b b
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) R, ∀ i b,
      (N i b : Ω) = logJacobianDet2 D (Function.update u i (y b)) / logJacobianDet2 D u * y b :=
    ⟨Matrix.of fun i b => ⟨_, mul_mem (h _ (hyS b).1 i) (hyS b).2⟩, fun _ _ => rfl⟩
  have hMN : M * R.subtype.mapMatrix N = 1 := by
    ext a b
    have : ∀ i, M a i * R.subtype.mapMatrix N i b = M a i * (logJacobianDet2 D (Function.update u i (y b)) / logJacobianDet2 D u) * y b :=
      fun i => by rw [mul_assoc, ← hN]; rfl
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, hLogDeriv, div_mul_cancel₀ _ (hy0 b), hy,
      Matrix.one_apply]
  have hinv : (logJacobianDet2 D u)⁻¹ = R.subtype N.det := by
    have := congrArg Matrix.det hMN
    rw [Matrix.det_mul, ← RingHom.map_det, hd, Matrix.det_one] at this
    exact inv_eq_of_mul_eq_one_right this
  have hadj : ∀ a i, (logJacobianDet2 D u)⁻¹ * M a i ∈ R := fun a i => by
    have : M * (R.subtype.mapMatrix N * (R.subtype.mapMatrix N).adjugate) = (R.subtype.mapMatrix N).adjugate := by
      rw [← Matrix.mul_assoc, hMN, Matrix.one_mul]
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← RingHom.map_adjugate, ← RingHom.map_det, ← hinv] at this
    have e : (logJacobianDet2 D u)⁻¹ * M a i = (N.adjugate a i : Ω) := congrFun (congrFun this a) i
    rw [e]
    exact (N.adjugate a i).2
  refine ⟨hinv ▸ N.det.2, fun g hg a => ?_⟩
  rw [← hLogDeriv, Finset.mul_sum]
  exact sum_mem fun i _ => by rw [← mul_assoc]; exact mul_mem (hadj a i) (h g hg i)
theorem iterated_deriv_bounds_of_subrings (D : Fin n → Derivation k Ω Ω) (O : ValuationSubring Ω) (R : ℕ → Subring Ω) (J : ℕ → Ω) (β : Ω)
    (ρ : O.ValueGroup) (N : ℕ) (hρ : 1 ≤ ρ) (hm : Monotone R) (hO : ∀ a, R a ≤ O.toSubring)
    (hIndexJ : ∀ a < N, J a ≠ 0 ∧ (J a)⁻¹ ∈ R (a + 1) ∧ O.valuation (J a) ≤ ρ ∧ ∀ g ∈ R a, ∀ b, (J a)⁻¹ * D b g ∈ R (a + 1))
    (h0 : β ≠ 0) (hβ : ∀ a < N, ∀ b, (J a)⁻¹ * (D b β / β) ∈ R (a + 1)) (l : List (Fin n)) (hl : l.length ≤ N) :
    (∀ g ∈ R 0, O.valuation (shiftDerivation D l g) ≤ ρ ^ (2 * l.length)) ∧
      O.valuation (shiftDerivation D l β) ≤ ρ ^ (2 * l.length) * O.valuation β := by
  have hRhoLeSq : ρ ≤ ρ ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left' hρ
  have key : ∀ m a, a + m ≤ N → (∀ g ∈ R a, SecondAuxIndex.Control D O (ρ ^ 2) m 1 g) ∧ (∀ j < a, SecondAuxIndex.Control D O (ρ ^ 2) m ρ (J j)) ∧
      SecondAuxIndex.Control D O (ρ ^ 2) m (O.valuation β) β := fun m => by
    induction m with
    | zero =>
      exact fun a ha => ⟨fun g hg => (O.valuation_le_one_iff g).2 (hO a hg), fun j hj => (hIndexJ j (by omega)).2.2.1,
        le_refl (O.valuation β)⟩
    | succ m ih =>
      intro a ha
      obtain ⟨hOneLeITwo, hAlphaLe, hOneLeSecond⟩ := ih (a + 1) (by omega)
      obtain ⟨hApproach, -, -, hBoundTail⟩ := hIndexJ a (by omega)
      have h1 : ∀ g ∈ R a, ∀ b, SecondAuxIndex.Control D O (ρ ^ 2) m ρ (D b g) := fun g hg b => by
        have := (hAlphaLe a (Nat.lt_succ_self a)).mul (hOneLeITwo _ (hBoundTail g hg b))
        rwa [mul_inv_cancel_left₀ hApproach, mul_one] at this
      refine ⟨fun g hg => ⟨(O.valuation_le_one_iff g).2 (hO a hg), fun b => (h1 g hg b).mono (by rwa [mul_one])⟩,
        fun j hj => ⟨(hIndexJ j (by omega)).2.2.1, fun b => ?_⟩, le_refl (O.valuation β), fun b => ?_⟩
      · obtain ⟨hApproach2, hAdjointPairs, -, -⟩ := hIndexJ j (by omega)
        have := (((hAlphaLe j (by omega)).mul (hAlphaLe j (by omega))).mul (h1 _ (hm (Nat.succ_le_of_lt hj) hAdjointPairs) b)).neg2
        have e : -(J j * J j * D b (J j)⁻¹) = D b (J j) := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          field_simp
        rwa [e, ← pow_two] at this
      · have := ((hAlphaLe a (Nat.lt_succ_self a)).mul (hOneLeITwo _ (hβ a (by omega) b))).mul hOneLeSecond
        rw [mul_inv_cancel_left₀ hApproach, mul_one, div_mul_cancel₀ _ h0] at this
        exact this.mono (mul_le_mul' hRhoLeSq le_rfl)
  obtain ⟨h1, -, h3⟩ := key N 0 (by omega)
  rw [pow_mul]
  exact ⟨fun g hg => by simpa using SecondAuxIndex.linear_approach_iff_iterate_bounds.1 (h1 g hg) l hl, SecondAuxIndex.linear_approach_iff_iterate_bounds.1 h3 l hl⟩

namespace SecondAuxIndex
def bracket2 (T : Set Ω) : Set Ω := T ∪ (fun x => x + 1) '' T
def level2 (D : Fin n → Derivation k Ω Ω) (T : Set Ω) : ℕ → Set Ω
  | 0 => bracket2 T
  | a + 1 => level2 D T a ∪ bracket2 (Set.image2 (fun u' u => logJacobianDet2 D u' / logJacobianDet2 D u) {u | ∀ i, u i ∈ level2 D T a} {u | ∀ i, u i ∈ level2 D T a})
theorem finite_subset_adjoin_one_shifts {T : Set Ω} {E : Subfield Ω} (h : T.Finite) (h' : T ⊆ E) : (bracket2 T).Finite ∧ bracket2 T ⊆ E := by
  refine ⟨h.union (h.image _), Set.union_subset h' ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact E.add_mem (h' hx) E.one_mem
theorem exists_unit_valuation_shift (O : ValuationSubring Ω) {T : Set Ω} {x : Ω} (h : x ∈ T) (h' : x ∈ O) :
    ∃ x' ∈ bracket2 T, O.valuation x' = 1 ∧ (x' = x ∨ x' = x + 1) := by
  rcases ((O.valuation_le_one_iff x).2 h').eq_or_lt with e | e
  · exact ⟨x, Or.inl h, e, Or.inl rfl⟩
  · exact ⟨x + 1, Or.inr ⟨x, h, rfl⟩, by rw [add_comm]; exact O.valuation.map_one_add_of_lt e, Or.inr rfl⟩
omit [CharZero k] in
theorem log_jacobian_det_mem_subfield {D : Fin n → Derivation k Ω Ω} {E : Subfield Ω} (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) {u : Fin n → Ω}
    (h : ∀ i, u i ∈ E) : logJacobianDet2 D u ∈ E := by
  rw [logJacobianDet2, Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (hE _ _ (h i)) (h i))
omit [CharZero k] in
theorem finite_subset_log_jacobian_closure {D : Fin n → Derivation k Ω Ω} {E : Subfield Ω} (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) {T : Set Ω} (h : T.Finite)
    (h' : T ⊆ E) (a : ℕ) : (level2 D T a).Finite ∧ level2 D T a ⊆ E := by
  induction a with
  | zero => exact finite_subset_adjoin_one_shifts h h'
  | succ a ih =>
    have hf : {u : Fin n → Ω | ∀ i, u i ∈ level2 D T a}.Finite := Set.Finite.pi' fun _ => ih.1
    have := finite_subset_adjoin_one_shifts (E := E) (hf.image2 (fun u' u => logJacobianDet2 D u' / logJacobianDet2 D u) hf) (by
      rintro _ ⟨u', h1, u, h2, rfl⟩
      exact E.div_mem (log_jacobian_det_mem_subfield hE fun i => ih.2 (h1 i)) (log_jacobian_det_mem_subfield hE fun i => ih.2 (h2 i)))
    exact ⟨ih.1.union this.1, Set.union_subset ih.2 this.2⟩
omit [CharZero k] in
theorem log_jacobian_det_coords_ne_zero {D : Fin n → Derivation k Ω Ω} {y : Fin n → Ω} (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    logJacobianDet2 D y ≠ 0 := by
  have : (Matrix.of fun a i => D a (y i) / y i) = Matrix.diagonal fun i => (y i)⁻¹ := by
    ext a i
    by_cases h : a = i
    · subst h
      simp [hy]
    · simp [hy, h]
  rw [logJacobianDet2, this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero fun e => by simpa [e] using hy b b
end SecondAuxIndex

theorem exists_finite_log_jacobian_bounds (D : Fin n → Derivation k Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (E : Subfield Ω) (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) (hYMem27 : ∀ b, y b ∈ E) (S₀ : Set Ω) (hS : S₀.Finite) (hSE : S₀ ⊆ E) (N : ℕ) :
    ∃ U : Finset (Fin n → Ω), (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring Ω, (∀ b, y b ∈ O) →
      ∀ β ∈ S₀, β ≠ 0 → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1 ∨ u i = β) ∧ 1 ≤ O.valuation (logJacobianDet2 D u) ∧
        ∀ l : List (Fin n), l.length ≤ N →
          (∀ g ∈ S₀, g ∈ O → O.valuation (shiftDerivation D l g) ≤ O.valuation (logJacobianDet2 D u) ^ (2 * l.length)) ∧
          O.valuation (shiftDerivation D l β) ≤ O.valuation (logJacobianDet2 D u) ^ (2 * l.length) * O.valuation β := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = SecondAuxIndex.level2 D (S₀ ∪ Set.range y) := ⟨_, rfl⟩
  have hfin : ∀ a, (L a).Finite ∧ L a ⊆ E := hL ▸ SecondAuxIndex.finite_subset_log_jacobian_closure hE (hS.union (Set.finite_range y))
    (Set.union_subset hSE (Set.range_subset_iff.2 hYMem27))
  have hmono : Monotone L := hL ▸ monotone_nat_of_le_succ fun a => Set.subset_union_left
  have hDigitSub : SecondAuxIndex.bracket2 (S₀ ∪ Set.range y) ⊆ L 0 := by rw [hL]; exact subset_rfl
  have hDigitRatio : ∀ a, SecondAuxIndex.bracket2 (Set.image2 (fun u' u => logJacobianDet2 D u' / logJacobianDet2 D u) {u | ∀ i, u i ∈ L a} {u | ∀ i, u i ∈ L a}) ⊆
      L (a + 1) := fun a => by rw [hL]; exact Set.subset_union_right
  have hf : ∀ a, {u : Fin n → Ω | ∀ i, u i ∈ L a}.Finite := fun a => Set.Finite.pi' fun _ => (hfin a).1
  refine ⟨(hf N).toFinset.filter fun u => logJacobianDet2 D u ≠ 0, fun u hu => ?_, fun O hOSpec β hβ h0 => ?_⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu
    exact ⟨hu.2, fun i => (hfin N).2 (hu.1 i)⟩
  choose y' one_le_y y2 hValCases2 using fun b => SecondAuxIndex.exists_unit_valuation_shift O (T := S₀ ∪ Set.range y) (Or.inr ⟨b, rfl⟩) (hOSpec b)
  have hy' : ∀ a b, D a (y' b) = if a = b then 1 else 0 := fun a b => by
    rcases hValCases2 b with e | e <;> simp [e, hy]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set Ω, ∀ a x, x ∈ T a ↔ x ∈ L a ∧ (O.valuation x = 1 ∨ x = β) :=
    ⟨fun a => {x | _}, fun _ _ => Iff.rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Subring Ω, ∀ a, R a = Subring.closure {x | x ∈ L a ∧ O.valuation x = 1} := ⟨_, fun _ => rfl⟩
  have hRMono : Monotone R := fun a b h => by
    rw [hR, hR]
    exact Subring.closure_mono fun x hx => ⟨hmono h hx.1, hx.2⟩
  have hRLe : ∀ a, R a ≤ O.toSubring := fun a => by
    rw [hR]
    exact Subring.closure_le.2 fun x hx => (O.valuation_le_one_iff x).1 hx.2.le
  have hgen : ∀ a, ∀ x ∈ L a, O.valuation x = 1 → x ∈ R a := fun a x h1 h2 => by
    rw [hR]
    exact Subring.subset_closure ⟨h1, h2⟩
  have hMemR : ∀ a T', SecondAuxIndex.bracket2 T' ⊆ L a → ∀ x ∈ T', x ∈ O → x ∈ R a := fun a T' h x h1 h2 => by
    obtain ⟨x', p1, p2, rfl | rfl⟩ := SecondAuxIndex.exists_unit_valuation_shift O h1 h2
    · exact hgen a _ (h p1) p2
    · simpa using sub_mem (hgen a _ (h p1) p2) (R a).one_mem
  have hyL : ∀ a b, y' b ∈ L a := fun a b => hmono (Nat.zero_le a) (hDigitSub (one_le_y b))
  have hyT : ∀ a b, y' b ∈ T a := fun a b => (hT _ _).2 ⟨hyL a b, Or.inl (y2 b)⟩
  choose u u1 hTransBound using fun a => Set.exists_max_image {u : Fin n → Ω | ∀ i, u i ∈ T a} (fun u => O.valuation (logJacobianDet2 D u))
    ((hf a).subset fun u hu i => ((hT _ _).1 (hu i)).1) ⟨y', hyT a⟩
  have u0 : ∀ a, logJacobianDet2 D (u a) ≠ 0 := fun a e => by
    have := hTransBound a y' (hyT a)
    rw [e, map_zero, le_zero_iff, map_eq_zero] at this
    exact SecondAuxIndex.log_jacobian_det_coords_ne_zero hy' this
  have hst := fun a => log_jacobian_inv_and_deriv_mem D y' (u a) hy' (u0 a) (R (a + 1)) (T a)
    (fun b => ⟨hyT a b, hgen _ _ (hyL _ b) (y2 b)⟩) fun g hg i => by
      have h1 : ∀ j, Function.update (u a) i g j ∈ T a := fun j => by
        by_cases e : j = i
        · subst e
          rwa [Function.update_self]
        · rw [Function.update_of_ne e]
          exact u1 a j
      exact hMemR _ _ (hDigitRatio a) _ ⟨_, fun j => ((hT _ _).1 (h1 j)).1, _, fun j => ((hT _ _).1 (u1 a j)).1, rfl⟩
        ((SecondAuxIndex.valuation_le_iff_div_mem3 O (u0 a)).1 (hTransBound a _ h1))
  have hρ : 1 ≤ O.valuation (logJacobianDet2 D (u N)) := by
    have := (SecondAuxIndex.valuation_le_iff_div_mem3 (x := 1) O (u0 N)).2 (by rw [one_div]; exact hRLe _ (hst N).1)
    rwa [map_one] at this
  refine ⟨u N, ?_, fun i => ((hT _ _).1 (u1 N i)).2, hρ, fun l hl => ?_⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun i => ((hT _ _).1 (u1 N i)).1, u0 N⟩
  refine (iterated_deriv_bounds_of_subrings D O R (fun a => logJacobianDet2 D (u a)) β _ N hρ hRMono hRLe (fun a ha => ⟨u0 a, (hst a).1,
    hTransBound N _ fun i => (hT _ _).2 ⟨hmono ha.le ((hT _ _).1 (u1 a i)).1, ((hT _ _).1 (u1 a i)).2⟩, fun g hg b => ?_⟩) h0
    (fun a _ b => (hst a).2 β ((hT _ _).2 ⟨hmono (Nat.zero_le a) (hDigitSub (Or.inl (Or.inl hβ))), Or.inr rfl⟩) b) l hl).imp_left
    fun h' g hg h => h' g (hMemR 0 _ hDigitSub g (Or.inl hg) h)
  have hClosureLe : Subring.closure {x | x ∈ L a ∧ O.valuation x = 1} ≤ R (a + 1) := hR a ▸ hRMono (Nat.le_succ a)
  rw [hR] at hg
  induction hg using Subring.closure_induction with
  | mem x hx =>
    have hx0 : x ≠ 0 := fun e => by simpa [e] using hx.2
    have := mul_mem ((hst a).2 x ((hT _ _).2 ⟨hx.1, Or.inl hx.2⟩) b) (hClosureLe (Subring.subset_closure hx))
    rwa [mul_assoc, div_mul_cancel₀ _ hx0] at this
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, mul_zero]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [map_add, mul_add]; exact add_mem h1 h2
  | neg x _ h1 => rw [map_neg, mul_neg]; exact neg_mem h1
  | mul x z hx hz h1 h2 =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, mul_left_comm _ z]
    exact add_mem (mul_mem (hClosureLe hx) h2) (mul_mem (hClosureLe hz) h1)

end

end
end BoundContext
