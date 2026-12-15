/- Reading edition
Builds linear coefficient functionals, shows Riemann–Roch space elements supported away
from P have bounded order at P, constructs local dual bases, and proves projection
corrections stay in R n 0.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace DualBasis

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_linear_coeff_of_additive (X : Frame k F) (n : ℤ) (z : F) (P : Place5 k F) (i : ℤ)
    (h1 : ∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g)
    (h2 : ∀ i (c : k) f, P.laurentCoeff z i (c • f) = c * P.laurentCoeff z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = differentialCoeff X n z P i q :=
  ⟨{ toFun := differentialCoeff X n z P i
     map_add' := fun f g => by simp only [differentialCoeff, add_div, h1]
     map_smul' := fun c f => by simp only [differentialCoeff, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [IsCurveFunctionField k F]

theorem upper_tail_smul2 (hC : FunctionFieldInputs) (P : Place5 k F) {m : ℤ} (c : k) {f : F} (hf : P.OrderAtLeast3 m f) :
    P.OrderAtLeast3 m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.upperTail_zero2 m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.order_const_mul hC.existence3 hC.valZero hc]; exact hf)

theorem orderGe_of_mem_R_single_ne (hC : FunctionFieldInputs) (X : Frame k F) (n : ℤ) {x P : Place5 k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.OrderAtLeast3 (-(n * X.K P)) f := by
  rw [Frame.R, hC.spaceMono k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem exists_local_dual_basis (hC : FunctionFieldInputs) (hLaurent4 : LaurentExpansionAxioms) (X : Frame k F) {n : ℤ} (hg : 2 ≤ genus2 k F)
    (hn : 2 ≤ n) (P : Place5 k F) (z : F) (hz : P.order3 z = 1) : ∃ e, IsPrincipalPartFamily X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, hValBound27, -⟩ := hLaurent4 k F X P z hz
  have hDz : X.D z ≠ 0 := X.derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv P hz
  have hBound130 := fun (i : ℤ) (f : F) => (hValBound27 n i f).trans (h5 i _)
  have hRBot : X.R 1 (-(n • X.K)) = ⊥ := by
    show riemannRochSpace2 k _ = ⊥
    refine hC.weightGluing k F _ ?_
    have hg' : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    rw [Divisor2.degree_add3, Divisor2.degree_neg2, Divisor2.degree_zsmul, Divisor2.degree_zsmul, hC.degreeAdd k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, differentialCoeff X n z P (negativeSucc i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.diffAux k F X (n • X.K) {P} fun _ => z ^ negativeSucc j * X.D z ^ n).mpr (by
    intro q hq
    rw [hRBot, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.basisData3 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, hBound130] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ negativeSucc j * X.D z ^ n) / X.D z ^ n + z ^ negativeSucc j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have hCoeff : ∀ l < 0, P.laurentCoeff z l (f / X.D z ^ n) = if l = negativeSucc j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.spaceMono k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - negativeSucc j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, negativeSucc]
        ring
      rw [hE, show -(n * X.K P - negativeSucc j) = negativeSucc j - n * X.K P by ring, hBound130]
      intro l hl
      rw [hCoeff l (by unfold negativeSucc at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.laurentCoeff z (negativeSucc i) (f / X.D z ^ n) = _
    rw [hCoeff _ (by unfold negativeSucc; omega)]
    by_cases hij : i = j <;> simp [hij, negativeSucc]

theorem sub_mem_lattice (hC : FunctionFieldInputs) (hLaurent4 : LaurentExpansionAxioms) (hL : DerivationPoleBounds) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (Place5 k F)} {z : Place5 k F → F} {N : ℕ}
    {e : Place5 k F → ℕ → F} (hl : ExtendsDerivation d a) (hp : DerivationLocalBound a D z N) (he : ∀ P ∈ D, IsPrincipalPartFamily X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    weightedLieDerivative X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.spaceMono k F] at hh ⊢
  have hE : ∀ P : Place5 k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, hzSpec⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, hValBound27, -⟩ := hLaurent4 k F X P (z P) hz
    have hBound130 := fun (i : ℤ) (f : F) => (hValBound27 n i f).trans (h5 i _)
    have hLP2 := ((hLP P (z P) hz).1 N hzSpec (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, hBound130] at hLP2
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, hBound130]
    intro l hlNeg
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = negativeSucc j' := ⟨(-l - 1).toNat, by unfold negativeSucc; omega⟩
    obtain ⟨φ, hφ⟩ := exists_linear_coeff_of_additive X n (z P) P (negativeSucc j') h1 h2
    change differentialCoeff X n (z P) P (negativeSucc j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact hLP2 _ (by rw [Finset.mem_range, not_lt] at hj; unfold negativeSucc; omega)
    · have h0 := orderGe_of_mem_R_single_ne hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, hBound130] at h0
      rw [show differentialCoeff X n (z P) P (negativeSucc j') (e x j) = 0 from h0 _ (by unfold negativeSucc; omega), mul_zero]
  · have hz := P.order_uniformizer hC.valNeZero
    have hLPParam := (((hLP P P.uniformizer5 hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.bounded_sub8 hC.existence3 hC.dualSpan hLPParam (P.bounded_sum27 hC.dualSpan _ _ _ fun x hx =>
      P.bounded_sum27 hC.dualSpan _ _ _ fun j _ => upper_tail_smul2 hC P _ ?_)
    exact orderGe_of_mem_R_single_ne hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end DualBasis

theorem local_dual_basis_assembly : DualBasisStep := by
  intro hC hLaurent4 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => DualBasis.exists_local_dual_basis hC hLaurent4 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      weightedLieDerivative X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine DualBasis.sub_mem_lattice hC hLaurent4 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end ArithmeticCore.ValuedFunctionFields.Conjugation
