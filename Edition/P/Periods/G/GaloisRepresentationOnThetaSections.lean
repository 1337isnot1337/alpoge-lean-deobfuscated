/- Reading edition
Builds the submodule of functions admitting Galois conjugates, shows it is stable under
translations and rescaling and contains theta translates, then derives a semilinear Galois
action and common eigenvalue for torsion-fixing elements.
-/

import P.Periods.R.RationalSymplecticLabelsAndThetaSections

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RationalCoordinatePair (Fin g))}
    {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ τ : Γ} {a a' t t' : RationalCoordinatePair (Fin g)}

def IsWeakLatticeSection (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RationalCoordinatePair (Fin g))) (q : ℕ)
    (F : RealCoordinatePair (Fin g) → ℂ) : Prop :=
  IsThetaForm Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    twisted_translate q (rationalToRealPair (N • l)) F = F

theorem IsLatticeSection.to_weak (h : IsLatticeSection Ω L q F) : IsWeakLatticeSection Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem IsWeakLatticeSection.smul (h : IsWeakLatticeSection Ω L q F) (c : ℂ) : IsWeakLatticeSection Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [twisted_translate, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem IsWeakLatticeSection.add (h : IsWeakLatticeSection Ω L q F) (h' : IsWeakLatticeSection Ω L q G) :
    IsWeakLatticeSection Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [twisted_translate, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem IsWeakLatticeSection.scale_transfer_props (h : IsWeakLatticeSection Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : IsWeakLatticeSection Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ holomorphic_of_scaled_argument h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, translate_scaled_argument2, mul_smul, rat_to_real_nsmul, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← rat_to_real_nsmul, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ L)}

theorem ConjugateOnRationalClasses.both (c : ConjugateOnRationalClasses s u F F') (c' : ConjugateOnRationalClasses s u G G')
    (a : RationalCoordinatePair (Fin g)) :
    ∃ n ≠ 0, ∀ a', HasLabelSymmetry u n a a' → s (F (rationalToRealPair a)) = F' (rationalToRealPair a') ∧
      s (G (rationalToRealPair a)) = G' (rationalToRealPair a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem ConjugateOnRationalClasses.add (c : ConjugateOnRationalClasses s u F F') (c' : ConjugateOnRationalClasses s u G G') :
    ConjugateOnRationalClasses s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem ConjugateOnRationalClasses.smul (c : ConjugateOnRationalClasses s u F F') (z : ℂ) :
    ConjugateOnRationalClasses s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem ConjugateOnRationalClasses.scale_transfer_props (h : ConjugateOnRationalClasses s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    ConjugateOnRationalClasses s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [rat_to_real_nsmul, rat_to_real_smul, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.scale_inv_pow.shift_nsmul c)

end

namespace ArithmeticThetaSystem

theorem conjugate_mul (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1
    (X.action σ) G G') :
    ConjugateOnRationalClasses σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem translate_shift_period2 (hN : ∀ l ∈ X.lattice,
    twisted_translate q (rationalToRealPair (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      twisted_translate q (rationalToRealPair (t + (2 * n * N) • l)) F = twisted_translate q
      (rationalToRealPair t) F ∧
      expPiI ((q : ℝ) * symplecticPairing3 (rationalToRealPair t) (rationalToRealPair ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := rat_symp_integral_of_mem_lattice ht hl
  have e : symplecticPairing3 (rationalToRealPair t) (rationalToRealPair ((2 * n * N) • l)) = 2 * N * z := by
    rw [rat_symp_nsmul_left] at hz
    rw [symp_rat_to_real, rat_symp_nsmul_right]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (exp_pi_i_eq_of_add_two_int (q * N * z) (by rw [e]; push_cast; ring)).trans exp_pi_i_zero⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), twisted_translate_comp, smul_smul,
    mul_comm N, symplectic_skew, e]
  rw [exp_pi_i_eq_of_add_two_int (t := 0) (-(q * N * z)) (by push_cast; ring), exp_pi_i_zero, one_smul, rat_to_real_add]

theorem weak_translate (h : IsWeakLatticeSection X.Ω X.lattice q F) (t : RationalCoordinatePair (Fin g)) :
    IsWeakLatticeSection X.Ω X.lattice q (twisted_translate q (rationalToRealPair t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_of_finiteIndex t
  refine ⟨h.1.twisted_translate X.siegelProof _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [twisted_translate_comp, (ArithmeticThetaSystem.translate_shift_period2 e ht hl).2, one_smul,
    add_comm, ← rat_to_real_add, (ArithmeticThetaSystem.translate_shift_period2 e ht hl).1]

private theorem conj_eval_of_weak_period (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    twisted_translate q (rationalToRealPair (N • l)) F' = F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : HasLabelSymmetry (X.action σ) (2 * n * N) a a') :
      σ.1 (F (rationalToRealPair a)) = F' (rationalToRealPair a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_action_realizing_frame (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.sub_mem_lattice (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [twisted_translate, symplecticPairing3, exp_pi_i_zero] using congrFun
    (ArithmeticThetaSystem.translate_shift_period2 hN (h.smul_mem_of_mem_integral_lattice n₁ ha) hl).1 0

theorem conj_eval_of_section (h' : IsLatticeSection X.Ω X.lattice q F') (c : ConjugateOnRationalClasses σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : HasLabelSymmetry (X.action σ) (2 * n) a a') :
      σ.1 (F (rationalToRealPair a)) = F' (rationalToRealPair a') :=
  conj_eval_of_weak_period one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem conjugate_translate_of_weak (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    twisted_translate q (rationalToRealPair (N • l)) F' = F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : HasLabelSymmetry (X.action σ) (2 * n * N) t t') :
      ConjugateOnRationalClasses σ.1 (X.action σ) (twisted_translate q (rationalToRealPair t) F)
      (twisted_translate q (rationalToRealPair t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.exists_smul_mem_of_finiteIndex a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_action_realizing_frame (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.sub_mem_lattice (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := nsmul_mem_of_dvd2 ha (dvd_mul_left m n)
  have ht' := nsmul_mem_of_dvd2 ht (dvd_mul_right n m)
  have p := action_symp_phase_of_label_symmetry (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).shift_nsmul q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (ArithmeticThetaSystem.translate_shift_period2 hN (h.smul_mem_of_mem_integral_lattice n₁ ht) hl).1, ← e, twisted_translate,
    twisted_translate, map_mul, ← rat_to_real_add, ← rat_to_real_add,
    conj_eval_of_weak_period N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [symp_rat_to_real, rat_symp_nsmul_left, -nsmul_eq_mul] using Or.inl p

theorem conjugate_translate_of_section (h' : IsLatticeSection X.Ω X.lattice q F') (c : ConjugateOnRationalClasses σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : HasLabelSymmetry (X.action σ) (2 * n) t t') :
    ConjugateOnRationalClasses σ.1 (X.action σ) (twisted_translate q (rationalToRealPair t) F)
      (twisted_translate q (rationalToRealPair t') F') :=
  conjugate_translate_of_weak one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem conjugate_unique_of_weak (h' : IsWeakLatticeSection X.Ω X.lattice q F')
    (h'' : IsWeakLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine eq_zero_of_vanish_on_rational_points X.siegelProof (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_of_finiteIndex a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := exists_label_preimage_preserving_order (X := X) σ n₁ a'
  simp [← conj_eval_of_weak_period N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← conj_eval_of_weak_period M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem conjugate_unique_of_section (h' : IsLatticeSection X.Ω X.lattice q F')
    (h'' : IsLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1 (X.action σ) F F'') :
      F' = F'' :=
  conjugate_unique_of_weak h'.to_weak h''.to_weak c c'

theorem section_of_conjugate (h : IsLatticeSection X.Ω X.lattice q F)
    (h' : IsWeakLatticeSection X.Ω X.lattice q F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') : IsLatticeSection X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := exists_label_preimage_preserving_order (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := conjugate_translate_of_weak N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact conjugate_unique_of_weak (weak_translate h' l') h' c' c

theorem conjugate_one (h : IsLatticeSection X.Ω X.lattice q F) :
    ConjugateOnRationalClasses (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_of_finiteIndex a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := HasLabelSymmetry.sub_mem_lattice (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [twisted_translate, symplecticPairing3, exp_pi_i_zero] using congrFun
    (ArithmeticThetaSystem.translate_shift_period2 (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem conjugate_comp2 (h' : IsLatticeSection X.Ω X.lattice q F')
    (h'' : IsLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses τ.1 (X.action τ) F' F'') :
    ConjugateOnRationalClasses (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_smul_mem_of_finiteIndex a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := exists_action_realizing_frame (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← conj_eval_of_section h'' c' n₀ (h.smul_mem_of_mem_integral_lattice n₁ ha) (e.of_const_mul_error h), ← conj_eval_of_section h' c n₀ ha h]
  rfl

end ArithmeticThetaSystem

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {g k q r : ℕ} {F : RealCoordinatePair (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : ArithmeticThetaSystem g k Γ} {σ : Γ}

namespace ArithmeticThetaSystem

variable (X σ q) in
def conjugableSubmodule : Submodule ℂ (RealCoordinatePair (Fin g) → ℂ) where
  carrier := {F | ∃ F', IsWeakLatticeSection X.Ω X.lattice q F' ∧ ConjugateOnRationalClasses σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, IsLatticeSection.to_weak (latticeSectionSpace _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem translate_mem_conjugable (h : F ∈ X.conjugableSubmodule q σ) (t : RationalCoordinatePair (Fin g)) :
    twisted_translate q (rationalToRealPair t) F ∈ X.conjugableSubmodule q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_smul_mem_of_finiteIndex t
  obtain ⟨t', m⟩ := exists_action_realizing_frame (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, weak_translate h t', conjugate_translate_of_weak N₀ e c n₀ ht m⟩

private theorem rescale_mem_conjugable {s : ℕ} (h : F ∈ X.conjugableSubmodule (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.conjugableSubmodule (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.scale_transfer_props r s₀ (by push_cast; field_simp), c.scale_transfer_props r s₀⟩

theorem theta_translate_mem_conjugable (σ : Γ) (r : ℕ) (t : RationalCoordinatePair (Fin g)) :
    uniformCoordIndex X.Ω r t ∈ X.conjugableSubmodule (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := rescale_mem_conjugable ⟨F', h'.to_weak, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    exists_coeffs_of_fibrewise_span (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ holomorphic_of_scaled_argument h.1 _, fun l hl => by
      rw [e, translate_scaled_argument2, ← rat_to_real_nsmul, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : uniformCoordIndex X.Ω (2 * s) (boundedToRationalPair b) ∈ X.conjugableSubmodule ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (ArithmeticThetaSystem.translate_mem_conjugable m _)
  have m₂ := ArithmeticThetaSystem.translate_mem_conjugable m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - boundedToRationalPair b))
  rw [translate_scaled_theta2, Submodule.smul_mem_iff _ (exp_pi_i_ne_zero _), nsmul_inv_nat_cast_smul s₁,
    sub_add_cancel] at m₂
  convert rescale_mem_conjugable m₂ s₁ r using 2 with x
  rw [uniformCoordIndex, uniformCoordIndex, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem exists_chart_preimage_for_index (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', IsLatticeSection X.Ω X.lattice (r ^ 2) F' ∧ ConjugateOnRationalClasses σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := exists_coeffs_of_fibrewise_span r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.conjugableSubmodule (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (theta_translate_mem_conjugable σ r _)
  exact ⟨F', section_of_conjugate h h' c, c⟩

variable (X) in
theorem exists_galois_rep_on_sections (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (latticeSectionSpace X.Ω X.lattice (r ^ 2)),
      (∀ σ F, ConjugateOnRationalClasses σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : latticeSectionSpace X.Ω X.lattice (r ^ 2)) : ∃ F' : latticeSectionSpace X.Ω X.lattice (r ^ 2),
      ConjugateOnRationalClasses σ.1 (X.action σ) F.1 F'.1 :=
        (exists_chart_preimage_for_index σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : latticeSectionSpace X.Ω X.lattice (r ^ 2)) (c : ConjugateOnRationalClasses σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (conjugate_unique_of_section (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (conjugate_one F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (conjugate_comp2 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem exists_eigenvalue_of_fixing_torsion (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, IsScaledDualVector X.lattice r t →
      ConjugateOnRationalClasses σ.1 (X.action σ) (uniformCoordIndex X.Ω r t) (d • uniformCoordIndex X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := exists_chart_preimage_for_index σ r₀ hr
    (scaled_theta_is_lattice_section (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [rationalSymplecticPairing]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := conjugate_translate_of_section (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      nsmul_inv_nat_cast_smul (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := eq_smul_theta_of_translation_law X.siegelProof r₀ h.1 fun a ha => by
    have c' := move a (nsmul_mem_of_dvd2 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_integral_lattice_iff_int_pair.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, intPairToRat2, dotProduct]
    rw [translate_theta_of_integral_multiple2 X.siegelProof ha, show rationalSymplecticPairing 0 (r • a) = 0 by
      simp [rationalSymplecticPairing], mul_zero, add_zero, e, exp_pi_i_int] at c'
    rw [e, exp_pi_i_int]
    exact conjugate_unique_of_weak (weak_translate h.to_weak a)
      (h.to_weak.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => scaled_theta_translate_ne_zero X.siegelProof r₀ 0 (eq_zero_of_vanish_on_rational_points X.siegelProof
    (scaled_theta_is_lattice_section (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [rationalSymplecticPairing]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_action_realizing_frame (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ integerLattice2 _ :=
      mem_lattice_of_integral_rat_symp fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [rat_symp_skew2, rat_symp_nsmul_left, Int.cast_neg, ← hz, rat_symp_nsmul_right, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, nsmul_inv_nat_cast_smul r₀, mul_smul]
      exact X.exponent _ mem)
    have e : twisted_translate (r ^ 2 : ℕ) (rationalToRealPair ((r : ℚ)⁻¹ • t))
      (uniformCoordIndex X.Ω r 0) = uniformCoordIndex X.Ω r t := by
      rw [translate_scaled_theta2, nsmul_inv_nat_cast_smul r₀, add_zero, show rationalSymplecticPairing 0 t = 0 by
        simp [rationalSymplecticPairing], Rat.cast_zero, exp_pi_i_zero,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [twisted_translate, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end ArithmeticThetaSystem

end PeriodLatticeRealization

end
