/- Reading edition
Defines an upper rate predicate for tensors via restrictions to decomposable targets.
Proves monotonicity, additivity, multiplicativity and cancellation properties, then
defines a functional as an infimum of rates that is monotone and normalized at the unit.
-/

module

public import P.Auxiliary.T.TensorValuationDataWeightsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.ExtensionClass.ComparisonData
open FirstMomentExtension

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ComparisonData P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def upperRate (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ AsympRestricts D.O (tensor2 (push Sum.inl B) U) T ∧ D.HasIntegralDecomposition T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem upperRate.mono (h : D.upperRate U r) (hr : r ≤ r') : D.upperRate U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.phi_pos B])⟩

omit [∀ v, Fintype (Y v)] in
theorem upperRate.nonneg2 (h : D.upperRate U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.phi_pos B)).1 hP.nonneg2

variable [Nonempty P]

theorem upperRate.upper_companion {W : (∀ v, Y' v) → ℚ} (h : D.upperRate U r) (hW : RatRestricts W U) : D.upperRate W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    AsympRestricts.ratRestricts_trans hP.curve_coordinates_integral_over_x ((RatRestricts.refl2 _).tensor2 hW) hT, hP⟩

theorem exists_integral_equiv {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ RatRestricts T T' ∧ RatRestricts T' T := by
  obtain ⟨q, hq, hT⟩ := exists_integral_scaling T
  refine ⟨_, hT, ?_, RatRestricts.smul _ T⟩
  simpa [hq.ne'] using RatRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem upperRate.self (U : (∀ v, Y v) → ℚ) : D.upperRate U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := exists_integral_equiv U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).tensor2 hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    AsympRestricts.of_ratRestricts hI ((RatRestricts.refl2 _).tensor2 h),
    (HasIntegralDecomposition.self hI).mono (le_of_eq ?_)⟩
  rw [D.u_tensor, D.u_push_inl_eq_phi one_ne_zero, (D.u_mono_of_ratRestricts h').antisymm (D.u_mono_of_ratRestricts h), mul_comm]

theorem upperRate.add (h : D.upperRate U r) (h' : D.upperRate U' r') : D.upperRate (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg2)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg2)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', hTPrimeNeZero, hT', hP'⟩ := h'
  have hTNeZero : T ≠ 0 := fun e => tensor_ne_zero (push_ne_zero h0 _) hU (eq_zero_of_asympRestricts_zero (e ▸ hT))
  have hTPrimeNeZero2 : T' ≠ 0 := fun e => tensor_ne_zero (push_ne_zero hTPrimeNeZero _) hU' (eq_zero_of_asympRestricts_zero (e ▸ hT'))
  obtain ⟨V, hV, hVComparison⟩ := (hP.tensor2 (hB'.push Sum.inl)).asymp_restricts_add (hP'.tensor2 (hB.push Sum.inl))
    (tensor_ne_zero hTNeZero (push_ne_zero hTPrimeNeZero _)) (tensor_ne_zero hTPrimeNeZero2 (push_ne_zero h0 _))
    (S := tensor2 (push Sum.inl (tensor2 B B')) U) (S' := tensor2 (push Sum.inl (tensor2 B B')) U')
    (AsympRestricts.ratRestricts_trans (hP.curve_coordinates_integral_over_x.tensor2 (hB'.push _)) (RatRestricts.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.tensor2 _ (hB'.push Sum.inl)))
    (AsympRestricts.ratRestricts_trans (hP'.curve_coordinates_integral_over_x.tensor2 (hB.push _)) (RatRestricts.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.tensor2 _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, tensor2 B B', _, inferInstance, V, hB.tensor2 hB',
    tensor_ne_zero h0 hTPrimeNeZero, ?_, hVComparison.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [tensor2, mul_add]
  · rw [D.u_push_inl_eq_phi h0, D.u_push_inl_eq_phi hTPrimeNeZero, D.phi_tensor h0 hTPrimeNeZero]; ring

theorem upperRate.tensor_left (h : D.upperRate U r) (W : (∀ v, Y' v) → ℚ) :
    D.upperRate (tensor2 W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', hWPrimeToW⟩ := exists_integral_equiv W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    AsympRestricts.ratRestricts_trans (hP.curve_coordinates_integral_over_x.tensor2 hW') ((RatRestricts.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold tensor2; ring).trans
    ((RatRestricts.refl2 _).tensor2 hWW')) (hT.tensor2 _ hW'), (hP.tensor2 hW').mono (le_of_eq ?_)⟩
  rw [(D.u_mono_of_ratRestricts hWPrimeToW).antisymm (D.u_mono_of_ratRestricts hWW')]; ring

theorem upperRate.cancel_factor {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.upperRate (tensor2 (push Sum.inl T) U) r) : D.upperRate U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', hTPrimeToT⟩ := exists_integral_equiv T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have hTPrimeNeZero : T' ≠ 0 := hTT'.ne_zero_of_ne_zero h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.u_push_inl_eq_phi hTPrimeNeZero, ← D.u_push_inl_eq_phi h0,
      (D.u_mono_of_ratRestricts (hTPrimeToT.push _)).antisymm (D.u_mono_of_ratRestricts (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, tensor2 B T', _, inferInstance, S, hB.tensor2 hT',
    tensor_ne_zero hB0 hTPrimeNeZero, AsympRestricts.ratRestricts_trans hP.curve_coordinates_integral_over_x
    ((RatRestricts.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((RatRestricts.refl2 _).tensor2 ((hTPrimeToT.push _).tensor2 (RatRestricts.refl2 _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.phi_tensor hB0 hTPrimeNeZero, hφ]; field_simp [(D.phi_pos T).ne']

theorem upperRate.of_asympRestricts {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : AsympRestricts D.O S T)
    (h : D.upperRate (tensor2 T U) r) : D.upperRate (tensor2 S U) r := by
  obtain ⟨U₁, hU₁, hUOneEquiv, hUOneToU⟩ := exists_integral_equiv U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := AsympRestricts.ratRestricts_trans hP.curve_coordinates_integral_over_x (((RatRestricts.refl2 T).tensor2 ((RatRestricts.refl2 _).tensor2 hUOneToU)).trans
    (RatRestricts.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, AsympRestricts.ratRestricts_trans hP.curve_coordinates_integral_over_x ((RatRestricts.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((RatRestricts.refl2 S).tensor2 ((RatRestricts.refl2 _).tensor2 hUOneEquiv)))
    ((hST.tensor2 _ ((hB.push Sum.inl).tensor2 hU₁)).trans hP.curve_coordinates_integral_over_x h2), hP⟩

theorem upperRate.one_le_height (h : D.upperRate (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.phi_pos B)).1 (hP.le h0 (AsympRestricts.ratRestricts_trans hP.curve_coordinates_integral_over_x
    (RatRestricts.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : TensorRestrictions.FiniteTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.upperRate U.f r}

variable {D} {A A' : TensorRestrictions.FiniteTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem nu_le_of_asympRestricts (h : D.upperRate A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => upperRate.nonneg2 hr⟩ h

theorem le_nu_of_forall (h : ∀ r', D.upperRate A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, upperRate.self A.f⟩ h

theorem nu_le_mul_of_forall {c : ℝ} (hc : 0 < c) (h : ∀ r, D.upperRate A.f r → D.upperRate A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (le_nu_of_forall fun r hr => (div_le_iff₀' hc).2 (nu_le_of_asympRestricts (h r hr)))

theorem asympRestriction_nu : TensorRestrictions.AsympRestriction D.ν where
  mono S T H := le_nu_of_forall fun r hr => nu_le_of_asympRestricts (hr.upper_companion H)
  add X _ F G := sub_le_iff_le_add.1 (le_nu_of_forall fun r hr =>
    sub_le_comm.1 (le_nu_of_forall fun r' hr' => sub_le_iff_le_add'.2 (nu_le_of_asympRestricts (hr.add hr'))))
  zero X _ := le_antisymm (nu_le_of_asympRestricts ((upperRate.self 0).mono D.u_zero.le)) (le_nu_of_forall fun _ hr => hr.nonneg2)

theorem nu_one : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.u_of_ne_zero (by exact one_ne_zero), firstMoment_one]; simp
  exact le_antisymm (nu_le_of_asympRestricts (hu ▸ upperRate.self _)) (le_nu_of_forall fun _ hr => hr.one_le_height)

end AuxiliaryTheory.ExtensionClass.ComparisonData
