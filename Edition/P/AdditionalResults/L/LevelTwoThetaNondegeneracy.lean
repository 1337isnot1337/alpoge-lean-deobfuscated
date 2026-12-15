/- Reading edition
Combines density of nonzero theta values, lattice translation laws and the Riemann quartic
relation to show level-two theta values are nonzero, separate characteristics and have
injective derivatives.
-/

import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues
import P.AdditionalResults.T.ThetaTranslationsAndFourFactorProducts

namespace Transcendence.K

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_ne_zero_of_thetaType (h : CellAssignment Ω) {k : ℝ} {F : V n → ℂ} (hF : IsHolomorphicAtIdentity Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨f, hf, e⟩ := hF
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_nonzero_of_entire_ne_zero hf hfNe).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, ex_ne_zero3, hP]

theorem isOpen_thetaChar_shift_ne_zero (h : CellAssignment Ω) (a : V n) : IsOpen {x | thetaChar Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.holomorphic.continuous2.comp (by fun_prop)) continuous_const

theorem dense_thetaChar_shift_ne_zero (h : CellAssignment Ω) (a : V n) : Dense {x | thetaChar Ω (a + x) ≠ 0} :=
  (dense_ne_zero_of_thetaType h h.holomorphic h.thetaChar_ne_zero).preimage (Homeomorph.addLeft a).isOpenMap

theorem CellAssignment.thetaTorsion_ne_zero (h : CellAssignment Ω) (hm : Even m) (h0 : m ≠ 0) (a : V n) : mul_vec_eq_of_cm_fixed_torsion m Ω a ≠ 0 := by
  intro hWitness
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, hLeMul3⟩ := ((dense_thetaChar_shift_ne_zero h y).inter_of_isOpen_left (dense_thetaChar_shift_ne_zero h (-y))
    (isOpen_thetaChar_shift_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := exists_four_theta_expansion_even h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by abel)
  have := he a
  rw [hWitness, ← hy] at this
  have hLeU : thetaChar Ω (y + -u) ≠ 0 := by
    rw [← thetaChar_neg, show -(y + -u) = -y + u by abel]
    exact hLeMul3
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) hLeU) hLeU this.symm

omit [Fintype n] in
theorem latticePoint_single_fst (i : n) : localShiftPoint (Pi.single i 1, 0) = ((Pi.single i 1, 0) : V n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [localShiftPoint]
    · simp [localShiftPoint, e]
  · simp [localShiftPoint]

omit [Fintype n] in
theorem latticePoint_single_snd (i : n) : localShiftPoint (0, Pi.single i 1) = ((0, Pi.single i 1) : V n) := by
  ext j
  · simp [localShiftPoint]
  · by_cases e : j = i
    · subst e; simp [localShiftPoint]
    · simp [localShiftPoint, e]

theorem linearMap_eq_zero_of_lattice {N : V n →ₗ[ℝ] ℝ} (hN : ∀ l, N (localShiftPoint l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [latticePoint_single_fst] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [latticePoint_single_snd] using hN (0, Pi.single i 1)

theorem norm_ex_real (r : ℝ) : ‖ex r‖ = 1 := by
  rw [ex, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exists_int_of_ex_two_mul {r : ℝ} (h : ex ((2 * r : ℝ) : ℂ) = 1) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem translateTheta_add_lattice (h : CellAssignment Ω) (a w : V n) (l : (n → ℤ) × (n → ℤ)) :
    translateWitt 1 a (thetaChar Ω) (w + localShiftPoint l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (localShiftPoint l) w : ℝ)) *
      ex ((2 * sym a (localShiftPoint l) : ℝ) : ℂ) * translateWitt 1 a (thetaChar Ω) w := by
  simp only [translateWitt, add_right_comm w (localShiftPoint l), theta_lattice_shift h]
  have e : ex ((1 : ℝ) * sym a (w + localShiftPoint l)) * ex (-(sym (localShiftPoint l) (w + a) : ℝ)) =
      ex (-(sym (localShiftPoint l) w : ℝ)) * ex ((2 * sym a (localShiftPoint l) : ℝ) : ℂ) * ex ((1 : ℝ) * sym a w) := by
    rw [← ex_add3, ← ex_add3, ← ex_add3]
    congr 1
    rw [sym_add_right2, sym_add_right2, sym_skew (localShiftPoint l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * thetaChar Ω (w + a)) * e

omit [DecidableEq n] in
theorem translateTheta_quartic_product (a : V n) {x y z w : V n} (hs : x + y + z + w = 0) :
    translateWitt 1 a (thetaChar Ω) x * translateWitt 1 a (thetaChar Ω) y * translateWitt 1 a (thetaChar Ω) z * translateWitt 1 a (thetaChar Ω) w =
      thetaChar Ω (a + x) * thetaChar Ω (a + y) * thetaChar Ω (a + z) * thetaChar Ω (a + w) := by
  have e : ex ((1 : ℝ) * sym a x) * ex ((1 : ℝ) * sym a y) * ex ((1 : ℝ) * sym a z) *
      ex ((1 : ℝ) * sym a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← ex_add3, ← ex_add3, ← ex_add3, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_right2, ← sym_add_right2, ← sym_add_right2, hs, sym_zero_right]
    simp [ex_zero3]
  simp only [translateWitt, add_comm _ a]
  linear_combination (thetaChar Ω (a + x) * thetaChar Ω (a + y) * thetaChar Ω (a + z) * thetaChar Ω (a + w)) * e

theorem CellAssignment.exists_lattice_of_levelTwo_proportional (h : CellAssignment Ω) {a a' : V n} {c : ℂ} (k : mul_vec_eq_of_cm_fixed_torsion 2 Ω a = c • mul_vec_eq_of_cm_fixed_torsion 2 Ω a') :
    ∃ l, a = a' + localShiftPoint l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.thetaTorsion_ne_zero even_two two_ne_zero a (by simpa using k)
  set F := translateWitt 1 a (thetaChar Ω) with hF
  set G := translateWitt 1 a' (thetaChar Ω) with hG
  set S : Set (V n) := {x | thetaChar Ω (a + x) ≠ 0} ∩ {x | thetaChar Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S := (isOpen_thetaChar_shift_ne_zero h a).inter (isOpen_thetaChar_shift_ne_zero h a')
  have hd : Dense S := (dense_thetaChar_shift_ne_zero h a).inter_of_isOpen_left (dense_thetaChar_shift_ne_zero h a')
    (isOpen_thetaChar_shift_ne_zero h a)
  have hFirstFamily : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_ne_zero3 _) (by rw [add_comm]; exact hx.1)
  have hG7 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (ex_ne_zero3 _) (by rw [add_comm]; exact hx.2)
  let r : V n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (hFirstFamily x hx) (hG7 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dif_pos hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ := character_of_constant_fourfold_prod ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := exists_four_theta_expansion_even h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← translateTheta_quartic_product _ hs] at e1 e2
    have e3 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := hG7 x hx
    have := hG7 y hy
    have := hG7 z hz
    have := hG7 w hw
    field_simp
    linear_combination e3)
  let X : V n → ℂ := fun x => χ x
  have hNonneg7 : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have mul_apply4 : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have PureShimura2 : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have boundConstant : X 0 = 1 := by
    have := mul_apply4 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (hNonneg7 0)
  obtain ⟨f, hf, hEq6⟩ := h.holomorphic.translateWitt h a
  obtain ⟨g, hg, eg⟩ := h.holomorphic.translateWitt h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have hStepAux5 : g (P w) ≠ 0 := by
      have := hG7 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv hStepAux5)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [PureShimura2 _ hz, hF, hG, hEq6, eg, mul_div_mul_left _ _ (ex_ne_zero3 _), ← hP, P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← mul_apply4, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have mappedX2 : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have pointMap : ∀ l, X (localShiftPoint l) = ex ((2 * sym (a - a') (localShiftPoint l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, hLeMul3⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (localShiftPoint l)).isOpenMap) ho).nonempty
    have e1 := PureShimura2 _ hLeMul3
    simp only [Homeomorph.coe_addRight] at e1
    rw [mul_apply4, PureShimura2 _ u1, hF, hG, translateTheta_add_lattice h, translateTheta_add_lattice h, ← hF, ← hG] at e1
    have e2 : ex ((2 * sym a (localShiftPoint l) : ℝ) : ℂ) =
        ex ((2 * sym (a - a') (localShiftPoint l) : ℝ) : ℂ) * ex ((2 * sym a' (localShiftPoint l) : ℝ) : ℂ) := by
      rw [← ex_add3, ← ofReal_add, ← mul_add, ← sym_add_left2, sub_add_cancel]
    rw [e2] at e1
    have := hFirstFamily u u1
    have := hG7 u u1
    have := C.ne_zero
    have := ex_ne_zero3 (-(sym (localShiftPoint l) u : ℝ))
    have := ex_ne_zero3 ((2 * sym a' (localShiftPoint l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : V n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [mul_apply4, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hNonneg7 x)) (norm_ne_zero_iff.2 (hNonneg7 y))]
  have SourceSlot : Continuous N := mappedX2.norm.log fun x => norm_ne_zero_iff.2 (hNonneg7 x)
  have hPos13 := linearMap_eq_zero_of_lattice (N := (N.toRealLinearMap SourceSlot : V n →ₗ[ℝ] ℝ)) fun l => by
    change Real.log ‖X (localShiftPoint l)‖ = 0
    rw [pointMap, norm_ex_real, Real.log_one]
  have sizeBase : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun hPos13 x
    rw [← Real.exp_log (norm_pos_iff.2 (hNonneg7 x)), this, Real.exp_zero]
  have hConst3 : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [sizeBase])) (P x) (P 0)
    simpa [boundConstant] using this
  have I : ∀ l, ∃ k : ℤ, sym (a - a') (localShiftPoint l) = k := fun l => exists_int_of_ex_two_mul (by rw [← pointMap, hConst3])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [latticePoint_single_snd] at this
    simp [sym] at this
    simp only [localShiftPoint, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [latticePoint_single_fst] at this
    simp [sym] at this
    simp only [localShiftPoint, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

omit [Fintype n] [DecidableEq n] in
theorem complexify_add2 (a b : n → ℝ) : hcLe2 (a + b) = hcLe2 a + hcLe2 b := by
  funext i; simp [hcLe2]

theorem analyticOnNhd_riemannTheta_univ (h : CellAssignment Ω) : AnalyticOnNhd ℂ (doubleLowerThreshold Ω) Set.univ :=
  analyticOnNhd_riemannTheta (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem riemann_quartic_relation (h : CellAssignment Ω) {a b c d : n → ℂ} (hs : a + b + c + d = 0) :
    ∃ e : LayeredIndex n 2 → ℂ, ∀ z, ∑ i, e i * thetaLevel 2 Ω z i =
      doubleLowerThreshold Ω (z + a) * doubleLowerThreshold Ω (z + b) * doubleLowerThreshold Ω (z + c) * doubleLowerThreshold Ω (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := exists_four_theta_expansion_even h even_two two_ne_zero hs'
  set K := ex (hcLe2 a.1 ⬝ᵥ P a + hcLe2 b.1 ⬝ᵥ P b + hcLe2 c.1 ⬝ᵥ P c + hcLe2 d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := ex_ne_zero3 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.shifted_eq_exp_smul, thetaChar, ← hP, map_add, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    complexify_add2] at e1
  have e2 : ex ((hcLe2 x.1 + hcLe2 a.1) ⬝ᵥ (P x + P a)) * ex ((hcLe2 x.1 + hcLe2 b.1) ⬝ᵥ (P x + P b)) *
      ex ((hcLe2 x.1 + hcLe2 c.1) ⬝ᵥ (P x + P c)) * ex ((hcLe2 x.1 + hcLe2 d.1) ⬝ᵥ (P x + P d)) =
      ex (2 ^ 2 * (hcLe2 x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← ex_add3, ← ex_add3, ← ex_add3, ← ex_add3]
    congr 1
    have s1 : hcLe2 x.1 ⬝ᵥ P a + hcLe2 x.1 ⬝ᵥ P b + hcLe2 x.1 ⬝ᵥ P c + hcLe2 x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : hcLe2 a.1 ⬝ᵥ P x + hcLe2 b.1 ⬝ᵥ P x + hcLe2 c.1 ⬝ᵥ P x + hcLe2 d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← complexify_add2, ← complexify_add2,
        ← complexify_add2, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [hcLe2, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have hCastNonneg2 := ex_ne_zero3 (2 ^ 2 * (hcLe2 x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero hCastNonneg2 K0)
  have e3 : ex (2 ^ 2 * (hcLe2 x.1 ⬝ᵥ P x)) * K * ∑ i, K⁻¹ * e i * thetaLevel 2 Ω (P x) i =
      ∑ i, e i * (ex (2 ^ 2 * (hcLe2 x.1 ⬝ᵥ P x)) * thetaLevel 2 Ω (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3, e1, ← e2]
  ring

theorem riemannTheta_quasiPeriodic (h : CellAssignment Ω) (l : (n → ℤ) × (n → ℤ)) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    doubleLowerThreshold Ω (z + remaining_condition Ω (localShiftPoint l)) = κ * ex (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ z)) * doubleLowerThreshold Ω z := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(hcLe2 (localShiftPoint l).1 ⬝ᵥ P (localShiftPoint l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (ex_ne_zero3 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := theta_lattice_shift h l x
  generalize localShiftPoint l = y at e1 ⊢
  simp only [thetaChar, ← hP, map_add, Prod.fst_add, complexify_add2] at e1
  have s : hcLe2 x.1 ⬝ᵥ P y = hcLe2 y.1 ⬝ᵥ P x - (sym y x : ℝ) := by
    have : hcLe2 x.1 ⬝ᵥ Ω *ᵥ hcLe2 y.1 = hcLe2 y.1 ⬝ᵥ Ω *ᵥ hcLe2 x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, hcLe2 u ⬝ᵥ hcLe2 v = ((u ⬝ᵥ v : ℝ) : ℂ) := fun u v => by
      simp [hcLe2, dotProduct]
    simp only [hP, remaining_condition, dotProduct_add, this, c1, sym]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : ex ((hcLe2 x.1 + hcLe2 y.1) ⬝ᵥ (P x + P y)) * ex (-(hcLe2 y.1 ⬝ᵥ P y)) *
      ex (-2 * (hcLe2 y.1 ⬝ᵥ P x)) = ex (-(sym y x : ℝ)) * ex (hcLe2 x.1 ⬝ᵥ P x) := by
    rw [← ex_add3, ← ex_add3, ← ex_add3]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (ex_ne_zero3 ((hcLe2 x.1 + hcLe2 y.1) ⬝ᵥ (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * doubleLowerThreshold Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAt_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem CellAssignment.eq_zero_of_fderiv_levelTwo_proportional (h : CellAssignment Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (thetaLevel 2 Ω) z t = c • thetaLevel 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have hAnalytic2 := analyticOnNhd_riemannTheta_univ h
  have hDelta5 : Differentiable ℂ (doubleLowerThreshold Ω) := differentiableOn_univ.1 hAnalytic2.differentiableOn
  have coordWeight : Differentiable ℂ (thetaLevel 2 Ω) := differentiableOn_univ.1
    (analyticOnNhd_thetaLevel (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (doubleLowerThreshold Ω) w t
  have D_apply : Differentiable ℂ D :=
    (differentiableOn_univ.1 hAnalytic2.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have hPos14 : doubleLowerThreshold Ω ≠ 0 := fun e => h.thetaChar_ne_zero (funext fun a => by simp [thetaChar, e])
  have hd := dense_nonzero_of_entire_ne_zero hDelta5 hPos14
  have ho : IsOpen {w | doubleLowerThreshold Ω w ≠ 0} := isOpen_ne_fun hDelta5.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := character_of_constant_fourfold_prod ho hd
    (h := fun w => Multiplicative.ofAdd (D w / doubleLowerThreshold Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ := riemann_quartic_relation h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAt_line hDelta5 z (x - z) t).fun_mul (hasDerivAt_line hDelta5 z (y - z) t)).fun_mul
      (hasDerivAt_line hDelta5 z (u - z) t)).fun_mul (hasDerivAt_line hDelta5 z (w - z) t)
    have routing_lower_bound := hasDerivAt_line coordWeight z 0 t
    simp only [add_zero, k] at routing_lower_bound
    have routing_index_count_le_two_pow_T := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 routing_lower_bound i).const_mul (e i)
    simp only [he] at routing_index_count_le_two_pow_T
    have routing_cost_le_q_mul_overflow := l1.unique routing_index_count_le_two_pow_T
    have overflow_le_bucket_capacity : ∑ i, e i * (c • thetaLevel 2 Ω z) i = c * ∑ i, e i * thetaLevel 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [overflow_le_bucket_capacity, he] at routing_cost_le_q_mul_overflow
    simp only [zero_smul, add_zero, add_sub_cancel] at routing_cost_le_q_mul_overflow
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : doubleLowerThreshold Ω x ≠ 0 := hx
    have hy' : doubleLowerThreshold Ω y ≠ 0 := hy
    have hu' : doubleLowerThreshold Ω u ≠ 0 := hu
    have hw' : doubleLowerThreshold Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination routing_cost_le_q_mul_overflow)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have HasBoundedEqualityExpansion : ∀ w, doubleLowerThreshold Ω w ≠ 0 → N w = D w / doubleLowerThreshold Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (doubleLowerThreshold Ω w)⁻¹ - C.toAdd) w :=
      ((D_apply _).mul ((hDelta5 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [HasBoundedEqualityExpansion x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have hLinear3 : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have eventuallyDivisible : ∀ l, N (remaining_condition Ω (localShiftPoint l)) = Real.pi * I * (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, hKappa, hκ⟩ := riemannTheta_quasiPeriodic h l
    have l1 := hasDerivAt_line hDelta5 w (remaining_condition Ω (localShiftPoint l)) t
    have routing_lower_bound := hasDerivAt_line hDelta5 w 0 t
    simp only [add_zero] at routing_lower_bound
    have routing_index_count_le_two_pow_T : HasDerivAt (fun s : ℂ => Real.pi * I * (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (hcLe2 (localShiftPoint l).1 ⬝ᵥ t)).const_add
        (hcLe2 (localShiftPoint l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have routing_cost_le_q_mul_overflow := (routing_index_count_le_two_pow_T.cexp.const_mul κ).fun_mul routing_lower_bound
    simp only [hκ, ex] at l1
    have overflow_le_bucket_capacity := l1.unique routing_cost_le_q_mul_overflow
    simp only [zero_smul, add_zero] at overflow_le_bucket_capacity
    have hw' : doubleLowerThreshold Ω w ≠ 0 := hw
    have hWeightAux4 : doubleLowerThreshold Ω (w + remaining_condition Ω (localShiftPoint l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero hKappa (ex_ne_zero3 _)) hw'
    have e1 := HasBoundedEqualityExpansion _ hWeightAux4
    rw [map_add, HasBoundedEqualityExpansion _ hw', hκ] at e1
    simp only [D, overflow_le_bucket_capacity, ex] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (hcLe2 (localShiftPoint l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have hNonneg2 : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := eventuallyDivisible (0, Pi.single i 1)
    have e : remaining_condition Ω (localShiftPoint (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [latticePoint_single_snd]
      funext j
      by_cases e : j = i
      · subst e; simp [remaining_condition, hcLe2, mulVec, dotProduct]
      · simp [remaining_condition, hcLe2, mulVec, dotProduct, e]
    rw [e, hLinear3, latticePoint_single_snd] at this
    simpa [hcLe2, dotProduct] using this
  funext i
  have := eventuallyDivisible (Pi.single i 1, 0)
  rw [hLinear3, hNonneg2, latticePoint_single_fst] at this
  have e : hcLe2 (Pi.single i 1) ⬝ᵥ t = t i := by
    have : hcLe2 (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [hcLe2]
      · simp [hcLe2, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end Transcendence.K
