/- Reading edition
Clears denominators of finitely many field elements and lifts partial ring homomorphisms
along specializations, then combines height bounds to obtain a local specialization
property.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.P.PartialRingHomEvaluations
import P.Varieties.H.HeightBoundsAndRationalSpecialization
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace ProjectiveVarieties2.D

namespace harmonicTransfer
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using HeightSpecialization.exists_quotient_repr2 t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : IsSpecialization2 x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : evalIsHomOn B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), evalIsHomOn A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : HeightSpecialization.localizedSubalgebra2 x u →+* K, ∀ a : HeightSpecialization.localizedSubalgebra2 x u, HeightSpecialization.ev x y a = φ a := ⟨HeightSpecialization.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ HeightSpecialization.localizedSubalgebra2 x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : HeightSpecialization.ev x y g = v := HeightSpecialization.ev_eq_of_related s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := ev_inv k (l g P e) (l _ P' e')
    exact (d (HeightSpecialization.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end harmonicTransfer

open harmonicTransfer in
theorem local_specialization_of_heights : CoreHypotheses → AlgebraicHeightComparison → BoundedHeightFiniteness3 → HeightBoundImpliesFiniteness := by
  intro _ hHyp no E ι _ _ _ s p x ψ τ t hLogBound50 K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, hLogBound50⟩ := hLogBound50 r
  obtain ⟨T', c', s', τ', l', hTSpec, h'⟩ := hHyp E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := hHyp K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, hzInl, hzMem, hzSurj⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have hAevalMul : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (hzMem i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← hAevalMul, hzInl], fun i => by
    rw [← hAevalMul, mul_div_cancel_left₀ _ u0]; exact l' _ (hzMem i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v hv F _ _ B ev fr hIntLift dec hAddLe hSubsetB
  have hDichotomy : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have hJointInput := log_abs_discr_nonneg54 (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have hUSubB : (U : Set K) ⊆ B := fun g m => hSubsetB (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev hUSubB hIntLift g m).trans (mul_add_le_mul_succ_mul d0 hrNonneg fr' hJointInput S0)
  obtain ⟨M, M0, hMInt, hM⟩ := den T ev
  have hLogMLe : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine hMInt.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, IsSpecialization2 x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      evalIsHomOn A e ∧ CoversOrPoles A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y hyMem36 ny hEvalEq62 => by
    obtain ⟨A, e, i, f, g⟩ := lift hyMem36 ny hIntLift hDichotomy
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (hAevalMul j) (hEvalEq62 j) (hSubsetB (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := hv ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, hA0Prop, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have hTSubA : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := hzSurj g m
    exact (z₀ i).1
  have hτ := hLogBound50 F M A₀ hA0Prop fr M0 (fun g m => hTSubA (s' m)) i₀ fun w e => by
    obtain ⟨O, hOMem, hOProp⟩ := ring hIntLift hDichotomy w
    obtain ⟨y, hyMem36, ny, ⟨gy, l, hyEq⟩, hEvalEq62⟩ := hv O fun g m => (hOMem g).2 ⟨hUSubB (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, hAProp, xA⟩ := L y hyMem36 ny hEvalEq62
    have hGyMem := fun i => (hOMem _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (hGyMem i).1).1, by rw [(xA i (hGyMem i).1).2]; exact (hGyMem i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := hzSurj g (s' m)
      exact ⟨(hAProp i).1, (hAProp i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (hGyMem i).1).2
      rw [o, ← (aeval_mem_and_ev_aeval hIntLift (fun i => (hGyMem i).1) _).2]
      exact hOProp _ hyEq
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ hA0Prop hTSubA i₀ _ (hzMem i))).trans
      ((mul_add_le_mul_add_mul hTSpec hrNonneg fr' hJointInput S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (mul_one_add_le_abs_mul (Real.log_natCast_nonneg M) hJointInput S0 hLogMLe)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end ProjectiveVarieties2.D
