/- Reading edition
Studies complex multivariable power series through powers of the maximal ideal, the Euler
derivation, lifting along nilpotent or adically complete ideals, and constant-preserving
substitutions, including flat connection solutions.
-/

import P.PureShimura.A.AdicCompletenessOfMultivariatePowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.M
open MvPowerSeries PureShimura2.LatticeModel.AuxiliaryHypothesis Matrix Ideal.Quotient
open Finsupp (degree single)

section
variable {P R B : Type} [CommRing P] [CommRing R] [CommRing B] {f : P →+* R} (e : f.Etale) {I : Ideal B} {g g' : R →+* B}
include e
theorem ringHom_eq_of_nilpotent_diff (n : IsNilpotent I) (a : g.comp f = g'.comp f) (h : ∀ r, g r - g' r ∈ I) : g = g' := by
  let := f.toAlgebra; let := (g.comp f).toAlgebra; have := e.toAlgebra
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext (R := P) I n (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (RingHom.congr_fun a r).symm⟩) fun r => Ideal.Quotient.eq.2 (h r))
theorem sub_mem_pow_of_comp_eq {k : ℕ} (a : ((mk (I ^ k)).comp g).comp f = ((mk (I ^ k)).comp g').comp f) (h : ∀ r, g r - g' r ∈ I) (r : R) :
    g r - g' r ∈ I ^ k := Ideal.Quotient.eq.1 (RingHom.congr_fun (ringHom_eq_of_nilpotent_diff e (I := I.map (mk (I ^ k)))
  ⟨k, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩ a fun r =>
    (map_sub (mk (I ^ k)) (g r) (g' r) ▸ Ideal.mem_map_of_mem _ (h r) :)) r)
theorem exists_lift_of_adic_complete (c : IsAdicComplete I B) (j : P →+* B) (h : ((mk I).comp g).comp f = (mk I).comp j) :
    ∃ ψ : R →+* B, (∀ z, ψ (f z) = j z) ∧ ∀ r, ψ r - g r ∈ I := by
  let := f.toAlgebra; let := j.toAlgebra; have := e.toAlgebra
  obtain ⟨ψ, k⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := P) (I := I)
    ⟨(mk I).comp g, RingHom.congr_fun h⟩
  exact ⟨ψ, ψ.commutes, fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun k r)⟩
open TrivSqZeroExt in
theorem eq_zero_of_derivation_kills_image {δ : R →+ B} (h : ∀ a b, δ (a * b) = g a * δ b + g b * δ a) (z : ∀ a, δ (f a) = 0) (r : R) : δ r = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : R →+* DualNumber B, ∀ r, y r = inl (g r) + inr (δ r) :=
    ⟨{ toFun r := inl (g r) + inr (δ r)
       map_one' := by simp [show δ 1 = 0 by simpa using h 1 1]
       map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp [h, mul_comm])
       map_zero' := by simp
       map_add' a b := TrivSqZeroExt.ext (by simp) (by simp) }, fun _ => rfl⟩
  simpa [hy] using congrArg (fun z : R →+* DualNumber B => (z r).snd) (ringHom_eq_of_nilpotent_diff e (g := y) (g' := (inlHom B B).comp g)
    (I := kerIdeal B B) ⟨2, kerIdeal_sq B B⟩ (RingHom.ext fun a => by simp [hy, z]) fun r => by simp [hy, kerIdeal])
end

def derivationOfLeibniz2 {B : Type} [CommRing B] (f : B →+ B) (h : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℤ B B :=
  .mk' f.toIntLinearMap h
abbrev ComplexPowerSeries (σ : Type) := MvPowerSeries σ ℂ
variable {σ τ ι : Type} [Fintype σ] [Fintype τ] {f : ComplexPowerSeries σ} {k : ℕ}
theorem mem_pow_iff_coeff_low_degree : f ∈ varIdeal σ ℂ ^ k ↔ ∀ d, degree d < k → coeff d f = 0 := by
  have := mem_map_C_sup_pow_iff_coeff ⊥ k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun d => ?_)
  rcases lt_or_ge (degree d) k with h | h
  · simp [h, Ideal.bot_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [Nat.sub_eq_zero_of_le h, h]
theorem mem_maxIdeal_iff_constantCoeff : f ∈ varIdeal σ ℂ ↔ constantCoeff f = 0 := by
  rw [← pow_one (varIdeal σ ℂ), mem_pow_iff_coeff_low_degree]; simp [Finsupp.degree_eq_zero_iff]
theorem torsion_bound_of_projection_inputs : IsAdicComplete (varIdeal σ ℂ) (ComplexPowerSeries σ) := by
  simpa using isAdicComplete_sup_varIdeal (σ := σ) (P := (⊥ : Ideal ℂ)) inferInstance
def eulerDerivation3 (σ : Type) [Fintype σ] : Derivation ℂ (ComplexPowerSeries σ) (ComplexPowerSeries σ) := ∑ i, (X i : ComplexPowerSeries σ) • pderiv i
theorem euler_apply (f : ComplexPowerSeries σ) : eulerDerivation3 σ f = ∑ i, X i * pderiv i f :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := ComplexPowerSeries σ) (M := ComplexPowerSeries σ)) _ _) f).trans (Finset.sum_apply _ _ _)
theorem coeff_euler (d : σ →₀ ℕ) (f : ComplexPowerSeries σ) : coeff d (eulerDerivation3 σ f) = degree d * coeff d f := by
  rw [euler_apply, map_sum, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := exists_add_of_le h
    rw [one_mul, add_tsub_cancel_left, coeff_pderiv, add_comm e, mul_comm]; simp [add_comm]
  · rw [show d i = 0 by simpa using h, Nat.cast_zero, zero_mul]
theorem coeff_natCast_mul2 (d : σ →₀ ℕ) (c : ℕ) (f : ComplexPowerSeries σ) : coeff d ((c : ComplexPowerSeries σ) * f) = c * coeff d f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem euler_mem_maxIdeal (f : ComplexPowerSeries σ) : eulerDerivation3 σ f ∈ varIdeal σ ℂ := euler_apply f ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (X_mem_augmentationIdeal i)
theorem euler_sub_mul_mem_pow_succ (h : f ∈ varIdeal σ ℂ ^ k) : eulerDerivation3 σ f - k * f ∈ varIdeal σ ℂ ^ (k + 1) := mem_pow_iff_coeff_low_degree.2 fun d l => by
  rw [map_sub, coeff_euler, coeff_natCast_mul2]
  rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
  exacts [by rw [l, sub_self], by rw [mem_pow_iff_coeff_low_degree.1 h d l, mul_zero, mul_zero, sub_self]]
theorem mem_pow_of_euler_add_mem {c : ℕ} (z : c = 0 → f ∈ varIdeal σ ℂ) (h : eulerDerivation3 σ f + c * f ∈ varIdeal σ ℂ ^ k) : f ∈ varIdeal σ ℂ ^ k := mem_pow_iff_coeff_low_degree.2 fun d l => by
  have := mem_pow_iff_coeff_low_degree.1 h d l
  rw [map_add, coeff_euler, coeff_natCast_mul2, ← add_mul, ← Nat.cast_add, mul_eq_zero, Nat.cast_eq_zero, add_eq_zero,
    Finsupp.degree_eq_zero_iff] at this
  exact this.elim (fun ⟨a, b⟩ => a ▸ mem_maxIdeal_iff_constantCoeff.1 (z b)) id
theorem pderiv_euler (i : σ) (f : ComplexPowerSeries σ) : pderiv i (eulerDerivation3 σ f) = eulerDerivation3 σ (pderiv i f) + pderiv i f := MvPowerSeries.ext fun d => by
  simp only [map_add, coeff_pderiv, coeff_euler, Finsupp.degree_single]; push_cast; ring

section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω Y : Matrix n n (ComplexPowerSeries σ)}
omit [Fintype σ] [DecidableEq n] in
theorem map_derivation_mul (δ : Derivation ℂ (ComplexPowerSeries σ) (ComplexPowerSeries σ)) (M N : Matrix n n (ComplexPowerSeries σ)) : (M * N).map δ = M.map δ * N + M * N.map δ :=
  Matrix.ext fun i j => by simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
omit [DecidableEq n] in
theorem eq_zero_of_euler_equation (o : ∀ i j, Ω i j ∈ varIdeal σ ℂ) {c : ℕ} (z : c = 0 → Y.map constantCoeff = 0) (h : Y.map (eulerDerivation3 σ) + c • Y = Ω * Y) :
    Y = 0 := Matrix.ext fun i j => eq_zero_of_dvd_all_pow torsion_bound_of_projection_inputs fun k => by
  induction k generalizing i j with
  | zero => simp
  | succ k ih => exact mem_pow_of_euler_add_mem (c := c) (fun e => mem_maxIdeal_iff_constantCoeff.2 (congrFun₂ (z e) i j)) (by
      rw [← nsmul_eq_mul, show eulerDerivation3 σ (Y i j) + c • Y i j = _ from congrFun₂ h i j]
      exact sum_mem fun l _ => mul_mem_pow_succ (o i l) (ih l j))
theorem exists_fundamental_solution (o : ∀ i j, Ω i j ∈ varIdeal σ ℂ) : ∃ Y : Matrix n n (ComplexPowerSeries σ), Y.map constantCoeff = 1 ∧ Y.map (eulerDerivation3 σ) = Ω * Y := by
  choose S s using fun f : ComplexPowerSeries σ => exists_of_coeff fun d => coeff d f / degree d
  obtain ⟨u, e⟩ := exists_fixed_of_contracting torsion_bound_of_projection_inputs (fun (u : n × n → ComplexPowerSeries σ) q => C ((1 : Matrix n n ℂ) q.1 q.2) + S (∑ l, Ω q.1 l * u (l, q.2)))
    fun k u v h q => mem_pow_iff_coeff_low_degree.2 fun d l => by
      rw [add_sub_add_left_eq_sub, map_sub, s, s, ← sub_div, ← map_sub, ← Finset.sum_sub_distrib,
        mem_pow_iff_coeff_low_degree.1 (sum_mem fun l _ => mul_sub (Ω q.1 l) _ _ ▸ mul_mem_pow_succ (o _ l) (h _)) d l, zero_div]
  refine ⟨of fun i j => u (i, j), Matrix.ext fun i j => ?_, Matrix.ext fun i j => MvPowerSeries.ext fun d => ?_⟩
  · rw [map_apply, of_apply, ← congrFun e (i, j), map_add, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, s]; simp
  · rw [map_apply, of_apply, ← congrFun e (i, j), map_add, show eulerDerivation3 σ (C _) = 0 from (eulerDerivation3 σ).map_algebraMap _, zero_add, coeff_euler, s]
    obtain rfl | n := eq_or_ne d 0
    · rw [map_zero, Nat.cast_zero, zero_mul]
      exact (mem_maxIdeal_iff_constantCoeff.1 (sum_mem fun l _ => Ideal.mul_mem_right _ _ (o i l))).symm
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 n))
theorem flat {A : σ → Matrix n n (ComplexPowerSeries σ)} (h : ∀ i j, (A j).map (pderiv i) - (A i).map (pderiv j) = A i * A j - A j * A i) :
    ∃ Y : Matrix n n (ComplexPowerSeries σ), Y.map constantCoeff = 1 ∧ ∀ i, Y.map (pderiv i) = A i * Y := by
  classical
  have o : ∀ i j, (∑ l, (X l : ComplexPowerSeries σ) • A l) i j ∈ varIdeal σ ℂ := fun i j => by
    rw [Matrix.sum_apply]; exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (X_mem_augmentationIdeal l)
  obtain ⟨Y, y, e⟩ := exists_fundamental_solution o
  refine ⟨Y, y, fun i => sub_eq_zero.1 (eq_zero_of_euler_equation o (c := 1) (fun z => absurd z one_ne_zero) ?_)⟩
  have a : (Y.map (eulerDerivation3 σ)).map (pderiv i) = (Y.map (pderiv i)).map (eulerDerivation3 σ) + Y.map (pderiv i) := Matrix.ext fun _ _ => pderiv_euler i _
  have b : (∑ l, (X l : ComplexPowerSeries σ) • A l).map (pderiv i) - (A i).map (eulerDerivation3 σ) =
      A i + (A i * ∑ l, (X l : ComplexPowerSeries σ) • A l - (∑ l, (X l : ComplexPowerSeries σ) • A l) * A i) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, ← h]
    ext1 p q
    simp [Matrix.sum_apply, euler_apply, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, mul_sub]
    ring
  rw [e, map_derivation_mul] at a
  rw [Matrix.map_sub _ (map_sub _), map_derivation_mul, e, one_smul]
  linear_combination (norm := noncomm_ring) b * Y - a
end

def IsAugmentationPreserving (η : ComplexPowerSeries σ →+* ComplexPowerSeries τ) : Prop := (∀ c, η (C c) = C c) ∧ ∀ f, constantCoeff (η f) = constantCoeff f
theorem exists_admissible_hom_of_constantCoeff {b : σ → ComplexPowerSeries τ} (h : ∀ i, constantCoeff (b i) = 0) : ∃ η, IsAugmentationPreserving η ∧ ∀ i, η (X i) = b i := by
  obtain ⟨η, c, e⟩ := exists_ringHom_extend_of_adicComplete torsion_bound_of_projection_inputs C b fun i => mem_maxIdeal_iff_constantCoeff.2 (h i)
  exact ⟨η, ⟨c, RingHom.congr_fun (ringHom_ext_of_adicComplete (I := ⊥) (f := constantCoeff.comp η) inferInstance (by simp [e, h]) (by simp [c])
    (by simp [e, h]))⟩, e⟩
variable {η : ComplexPowerSeries σ →+* ComplexPowerSeries τ}
theorem IsAugmentationPreserving.pow (h : IsAugmentationPreserving η) (m : f ∈ varIdeal σ ℂ ^ k) : η f ∈ varIdeal τ ℂ ^ k :=
  map_mem_pow_of_le_comap (f := η) (I' := varIdeal τ ℂ) (fun g a => mem_maxIdeal_iff_constantCoeff.2 ((h.2 g).trans (mem_maxIdeal_iff_constantCoeff.1 a))) m
theorem IsAugmentationPreserving.chain_of_normal (h : IsAugmentationPreserving η) (δ : Derivation ℂ (ComplexPowerSeries τ) (ComplexPowerSeries τ)) (f : ComplexPowerSeries σ) : δ (η f) = ∑ i, δ (η (X i)) * η (pderiv i f) :=
  LatticeModel.AuxiliaryHypothesis.chain_of_normal torsion_bound_of_projection_inputs η (fun i => mem_maxIdeal_iff_constantCoeff.2 ((h.2 _).trans (constantCoeff_X i))) (derivationOfLeibniz2 δ.toLinearMap.toAddMonoidHom δ.leibniz)
    (fun c => (congrArg δ (h.1 c)).trans (δ.map_algebraMap c)) f
abbrev ratio_scalar_descends (G : ι → ComplexPowerSeries σ) : Matrix ι σ ℂ := of fun a k => coeff (single k 1) (G a)
omit [Fintype σ] in
theorem constantCoeff_pderiv (i : σ) (f : ComplexPowerSeries σ) : constantCoeff (pderiv i f) = coeff (single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
theorem IsAugmentationPreserving.ratio_scalar_descends (h : IsAugmentationPreserving η) (G : ι → ComplexPowerSeries σ) : ratio_scalar_descends (η ∘ G) = ratio_scalar_descends G * ratio_scalar_descends (η ∘ X) := Matrix.ext fun a k => by
  simpa [constantCoeff_pderiv, h.2, mul_comm, mul_apply] using congrArg constantCoeff (h.chain_of_normal (pderiv k) (G a))
theorem jacobian_X_eq_one [DecidableEq σ] : ratio_scalar_descends (X : σ → ComplexPowerSeries σ) = 1 := Matrix.ext fun a k => by
  simp [← constantCoeff_pderiv, pderiv_X, Pi.single_apply, one_apply, apply_ite constantCoeff]
theorem inv2 {G : σ → ComplexPowerSeries σ} (h : ∀ i, constantCoeff (G i) = 0) (u : Function.Injective (ratio_scalar_descends G).mulVec) :
    ∃ φ : ComplexPowerSeries σ →+* ComplexPowerSeries σ, IsAugmentationPreserving φ ∧ Function.Injective φ ∧ ∀ i, φ (G i) = X i := by
  classical
  obtain ⟨η, l, e⟩ := exists_admissible_hom_of_constantCoeff h
  have c := torsion_bound_of_projection_inputs (σ := σ)
  have j : (varIdeal σ ℂ).map η = varIdeal σ ℂ := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun g a => mem_maxIdeal_iff_constantCoeff.2 ((l.2 g).trans (mem_maxIdeal_iff_constantCoeff.1 a)))
      (Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range _))
        (IsAdicComplete.le_jacobson_bot (varIdeal σ ℂ)) (Ideal.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, q⟩ := (mulVec_injective_iff_isUnit.1 u).exists_left_inv
    refine Submodule.mem_sup.2 ⟨∑ a, C (Q i a) * G a, sum_mem fun a _ => Ideal.mul_mem_left _ _
      (e a ▸ Ideal.mem_map_of_mem _ (X_mem_augmentationIdeal a)), _, ?_, add_sub_cancel _ _⟩
    rw [Ideal.smul_eq_mul, ← sq]
    refine mem_pow_iff_coeff_low_degree.2 fun d l => ?_
    rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
    · obtain ⟨k, rfl⟩ := (Finsupp.range_single_one (σ := σ)).ge l
      rw [map_sub, show coeff _ _ = _ from congrFun₂ (jacobian_X_eq_one.trans q.symm) i k]
      simp [mul_apply]
    · rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 l)]; simp [h]
  have s : Function.Surjective η := surjective_of_mk_map_comp_surjective (I := varIdeal σ ℂ) η (haus := j.symm ▸ c.toIsHausdorff) fun y => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    exact ⟨C (constantCoeff y), Ideal.Quotient.eq.2 (j.symm ▸ mem_maxIdeal_iff_constantCoeff.2 (by simp [l.2]))⟩
  obtain ⟨n, st⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherianRing (ComplexPowerSeries σ))
    ⟨fun n => RingHom.ker (η ^ n), monotone_nat_of_le_succ fun n x a => by
      rw [RingHom.mem_ker] at a ⊢; rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, a, map_zero]⟩
  let φ := RingEquiv.ofBijective η ⟨(injective_iff_map_eq_zero η).2 fun x z => by
    obtain ⟨y, rfl⟩ := (RingHom.coe_pow η n ▸ s.iterate n : Function.Surjective (η ^ n)) x
    exact (st (n + 1) n.le_succ).ge (show (η ^ (n + 1)) y = 0 by rw [pow_succ']; exact z), s⟩
  exact ⟨φ.symm, ⟨fun c => φ.symm_apply_eq.2 (l.1 c).symm, fun f => (l.2 _).symm.trans (congrArg _ (φ.apply_symm_apply f))⟩,
    φ.symm.injective, fun i => φ.symm_apply_eq.2 (e i).symm⟩
omit [Fintype σ] [Fintype τ] in
theorem IsAugmentationPreserving.comp {ρ : Type} {η' : ComplexPowerSeries τ →+* ComplexPowerSeries ρ} (h' : IsAugmentationPreserving η') (h : IsAugmentationPreserving η) : IsAugmentationPreserving (η'.comp η) :=
  ⟨fun c => (congrArg η' (h.1 c)).trans (h'.1 c), fun f => (h'.2 _).trans (h.2 f)⟩
def IsLineSpecialization (v : σ → ℂ) (η : ComplexPowerSeries σ →+* ComplexPowerSeries Unit) : Prop := IsAugmentationPreserving η ∧ ∀ i, η (X i) = X () * C (v i)
theorem exists_line_restriction (v : σ → ℂ) : ∃ η, IsLineSpecialization v η := exists_admissible_hom_of_constantCoeff (by simp)
theorem IsLineSpecialization.eq_zero_of_zsmul_eq_zero {v : σ → ℂ} {η} (h : IsLineSpecialization v η) {G : ι → ComplexPowerSeries σ} (z : ratio_scalar_descends G *ᵥ v = 0) (a : ι) :
    η (G a) - C (constantCoeff (G a)) ∈ varIdeal Unit ℂ ^ 2 := mem_pow_iff_coeff_low_degree.2 fun d l => by
  rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
  · obtain ⟨k, rfl⟩ := (Finsupp.range_single_one (σ := Unit)).ge l
    change coeff (single k 1) _ = _
    rw [map_sub, show coeff _ (η (G a)) = _ from congrFun₂ (h.1.ratio_scalar_descends G) a k, ← constantCoeff_pderiv, pderiv_C, map_zero, sub_zero]
    simpa [mul_apply, h.2, mulVec, dotProduct, coeff_X] using congrFun z a
  · rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 l)]; simp [h.1.2]
theorem eq_zero_of_X_pow_mul_C_mem {c : ℂ} (h : X () ^ k * C c ∈ varIdeal Unit ℂ ^ (k + 1)) : c = 0 := by
  simpa [coeff_X_pow] using mem_pow_iff_coeff_low_degree.1 h (single () k) (by simp)
theorem eq_zero_of_specializations_vanish (h : ∀ v η, IsLineSpecialization v η → η f = 0) : f = 0 := eq_zero_of_dvd_all_pow torsion_bound_of_projection_inputs fun k => by
  induction k with
  | zero => simp
  | succ k ih =>
    have t : f - truncTotal (k + 1) f ∈ varIdeal σ ℂ ^ (k + 1) := mem_pow_iff_coeff_low_degree.2 fun d l => by simp [coeff_truncTotal f l]
    suffices z : truncTotal (k + 1) f = 0 by simpa [z] using t
    refine MvPolynomial.funext fun v => ?_
    obtain ⟨η, l⟩ := exists_line_restriction v
    have := l.1.pow t
    rw [map_sub, h v η l, zero_sub, neg_mem_iff, show η (truncTotal (k + 1) f) = _ from RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := η.comp MvPolynomial.coeToMvPowerSeries.ringHom) (g := MvPolynomial.eval₂Hom C fun i => X () * C (v i))
      (by simp [l.1.1]) (by simp [l.2])) (truncTotal (k + 1) f)] at this
    refine eq_zero_of_X_pow_mul_C_mem (k := k) ((congrArg (· ∈ _) ?_).mp this)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d m => ?_
    have l : degree d < k + 1 := not_le.1 fun l => MvPolynomial.mem_support_iff.1 m (coeff_truncTotal_eq_zero f l)
    rw [← (Nat.lt_succ_iff.1 l).eq_or_lt.resolve_right fun o =>
      MvPolynomial.mem_support_iff.1 m ((coeff_truncTotal f l).trans (mem_pow_iff_coeff_low_degree.1 ih d o))]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_left_comm]
theorem exists_injective_square_submatrix {d : ℕ} {M : Matrix ι (Fin d) ℂ} [Fintype ι] (h : Function.Injective M.mulVec) :
    ∃ I : Fin d → ι, Function.Injective (M.submatrix I id).mulVec := by
  obtain ⟨κ, a, i, s, l⟩ := exists_linearIndependent' ℂ M.row
  have := Fintype.ofInjective a i
  have c : Fintype.card κ = d := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 l, Set.finrank, s, ← rank_eq_finrank_span_row, rank,
      LinearMap.finrank_range_of_inj h, Module.finrank_fin_fun]
  exact ⟨a ∘ (Fintype.equivFinOfCardEq c).symm, mulVec_injective_iff_isUnit.2
    (linearIndependent_rows_iff_isUnit.1 (l.comp _ (Equiv.injective _)))⟩

end PureShimura2.TangentSymplecticCorrespondence.M
