/- Reading edition
Localizes polynomials at those nonvanishing at 0 and 1 to define endpoint evaluations, and
defines the submonoid of matrices reachable from the identity by bracket-compatible
invertible paths, showing they fix zero-weight vectors.
-/

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Polynomial

variable {ι R k : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k]
theorem det_eq_prod_of_triangular (ν : ι → ℚ) {M : Matrix ι ι R} (h : ∀ a b, a ≠ b → ν a ≤ ν b → M a b = 0) : M.det = ∏ a, M a a := by
  rw [det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨a, ha, hν⟩ : ∃ a, σ a ≠ a ∧ ν (σ a) ≤ ν a := by
      by_contra! c
      obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by by_contra! e; exact hσ (Equiv.ext e)
      have : ∑ a, ν a < ∑ a, ν (σ a) := Finset.sum_lt_sum
        (fun a _ => (eq_or_ne (σ a) a).elim (fun e => by rw [e]) fun e => (c a e).le) ⟨b, Finset.mem_univ _, c b hb⟩
      exact this.ne (Equiv.sum_comp σ ν).symm
    rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ a) (h _ _ ha hν), smul_zero]
  · simp
theorem map_comp_mulVec2 {S : Type} [CommRing S] (φ : R →+* S) (g : Matrix ι ι R) (y : ι → R) : φ ∘ (g *ᵥ y) = g.map φ *ᵥ (φ ∘ y) :=
  funext fun i => φ.map_mulVec g y i
theorem change_support_weight_bound [IsDomain R] (e₀ e₁ : R →+* k) (hu : ∀ r, e₀ r ≠ 0 → e₁ r ≠ 0 → IsUnit r) (A : (ι → R) → Matrix ι ι R)
    (A₀ : (ι → k) → Matrix ι ι k) (h₀ : ∀ x, (A x).map e₀ = A₀ (e₀ ∘ x)) (h₁ : ∀ x, (A x).map e₁ = A₀ (e₁ ∘ x)) (ν : ι → ℚ)
    (up : ∀ x, (∀ i, ν i < 0 → x i = 0) → ∀ a b, a ≠ b → ν a ≤ ν b → A x a b = 0)
    (down2 : ∀ x, (∀ i, 0 < ν i → x i = 0) → ∀ a b, a ≠ b → ν b ≤ ν a → A x a b = 0)
    {η : Matrix ι ι R} (u : IsUnit η) (hm : ∀ x, η * A x = A (η *ᵥ x) * η) (z0 : η.map e₀ = 1)
    (hg : ∀ a b, ν a ≠ ν b → e₁ (η a b) = 0) (i : ι) (hi : ν i = 0) (b : ι) :
    A₀ (η.map e₁ *ᵥ Pi.single i 1) b b = A₀ (Pi.single i 1) b b := by
  let M : Matrix ι ι R := of fun a c => if 0 < ν a then η a c else (1 : Matrix ι ι R) a c
  have m0 : M.map e₀ = 1 := by
    ext a c
    have := congrFun (congrFun z0 a) c
    simp only [M, map_apply, of_apply, one_apply] at this ⊢
    split_ifs at this ⊢ <;> simp [this]
  have mv : ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : ι → S) (a), (M.map φ *ᵥ x) a = if 0 < ν a then (η.map φ *ᵥ x) a else x a :=
    fun φ x a => by
      split_ifs with p
      · simp [M, mulVec, dotProduct, p]
      · simp [M, mulVec, dotProduct, p, one_apply, apply_ite φ]
  have u1 : (η.map e₁).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (u.map e₁.mapMatrix)).ne_zero
  have m1 : (M.map e₁).det ≠ 0 := fun z => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 z
    have f : ∀ a, ¬ 0 < ν a → x a = 0 := fun a p => by simpa [mv, p] using congrFun hx a
    refine x0 (eq_zero_of_mulVec_eq_zero u1 (funext fun a => ?_))
    by_cases p : 0 < ν a
    · simpa [mv, p] using congrFun hx a
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases q : 0 < ν c
      · simp [hg a c fun e => p (e ▸ q)]
      · simp [f c q]
  have hMDetUnit : IsUnit M.det := hu _ (by rw [e₀.map_det]; simp [m0]) (by rw [e₁.map_det]; exact m1)
  obtain ⟨x, hx⟩ : ∃ x, M *ᵥ x = Pi.single i 1 := ⟨M⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ hMDetUnit, one_mulVec]⟩
  have sg : ∀ e : R →+* k, e ∘ Pi.single i 1 = (Pi.single i 1 : ι → k) := fun e => funext fun a => by
    simp [Pi.single_apply, apply_ite e]
  have x0 : e₀ ∘ x = Pi.single i 1 := by rw [← sg e₀, ← hx, map_comp_mulVec2, m0, one_mulVec]
  have x1 : e₁ ∘ x = Pi.single i 1 := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero m1 (by
    rw [mulVec_sub, ← map_comp_mulVec2, hx, sg, sub_eq_zero]
    funext a
    rw [mv]
    split_ifs with p
    · have : a ≠ i := fun e => by simp [e, hi] at p
      simp [this, hg a i (by rw [hi]; exact p.ne')]
    · rfl))
  have hx' : ∀ a, (Pi.single i 1 : ι → R) a = if 0 < ν a then (η *ᵥ x) a else x a := fun a => hx ▸ mv (RingHom.id R) x a
  have ne : ∀ a, ν a ≠ 0 → (Pi.single i 1 : ι → R) a = 0 := fun a p => Pi.single_eq_of_ne (fun e => p (by rw [e, hi])) _
  set r := A (η *ᵥ x) b b with hr
  have d1 : (r • (1 : Matrix ι ι R) - A (η *ᵥ x)).det = 0 := by
    rw [det_eq_prod_of_triangular (-ν) fun a c p q => by
      simp [p, down2 _ (fun j s => by rw [← ne j s.ne', hx', if_pos s]) a c p (neg_le_neg_iff.1 q)]]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hr])
  have d2 : η.det * (r • (1 : Matrix ι ι R) - A x).det = 0 := by
    rw [← det_mul, mul_sub, hm, mul_smul_comm, mul_one, ← one_mul η, ← smul_mul_assoc, one_mul η, ← sub_mul, det_mul, d1, zero_mul]
  rw [((isUnit_iff_isUnit_det _).1 u).mul_right_eq_zero, det_eq_prod_of_triangular ν fun a c p q => by
      simp [p, up _ (fun j s => by rw [← ne j s.ne, hx', if_neg s.not_gt]) a c p q], Finset.prod_eq_zero_iff] at d2
  obtain ⟨a, -, ha⟩ := d2
  have ha : r = A x a a := by simpa [sub_eq_zero] using ha
  have p0 := congrFun (congrFun (h₀ (η *ᵥ x)) b) b
  have p1 := congrFun (congrFun (h₁ (η *ᵥ x)) b) b
  have q0 := congrFun (congrFun (h₀ x) a) a
  have hDiagEntryEq := congrFun (congrFun (h₁ x) a) a
  rw [map_apply, ← hr, map_comp_mulVec2, ha] at p0 p1
  rw [x0, z0, one_mulVec] at p0
  rw [x1] at p1 hDiagEntryEq
  rw [x0] at q0
  exact p1.symm.trans (hDiagEntryEq.trans (q0.symm.trans p0))

variable (k) in
def WeightedMaximum : Submonoid k[X] := ⟨⟨{f | f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0}, fun a b => by simp [a.1, a.2, b.1, b.2]⟩, by simp⟩
variable (k) in
abbrev hVolumeBound := Localization (WeightedMaximum k)
instance : IsDomain (hVolumeBound k) := IsLocalization.isDomain_localization fun f h =>
  mem_nonZeroDivisors_of_ne_zero fun e => h.1 (by simp [e])
variable (k) in
def evalZero3 : hVolumeBound k →ₐ[k] k := IsLocalization.liftAlgHom (M := WeightedMaximum k) (f := aeval 0) fun y => by simpa [coeff_zero_eq_eval_zero] using y.2.1
variable (k) in
def evalOne2 : hVolumeBound k →ₐ[k] k := IsLocalization.liftAlgHom (M := WeightedMaximum k) (f := aeval 1) fun y => by simpa using y.2.2
theorem evalZero_algebraMap (f : k[X]) : evalZero3 k (algebraMap _ _ f) = f.eval 0 := by simp [evalZero3, coeff_zero_eq_eval_zero]
theorem evalOne_algebraMap (f : k[X]) : evalOne2 k (algebraMap _ _ f) = f.eval 1 := by simp [evalOne2]
theorem isUnit_of_evals_ne_zero (r : hVolumeBound k) (a : evalZero3 k r ≠ 0) (b : evalOne2 k r ≠ 0) : IsUnit r := by
  obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj (WeightedMaximum k) r
  have us := IsLocalization.map_units (hVolumeBound k) s
  have : f ∈ WeightedMaximum k := ⟨by rw [← evalZero_algebraMap, ← h, map_mul]; exact mul_ne_zero a (us.map _).ne_zero,
    by rw [← evalOne_algebraMap, ← h, map_mul]; exact mul_ne_zero b (us.map _).ne_zero⟩
  exact isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units (hVolumeBound k) ⟨f, this⟩)

variable (c : ι → Matrix ι ι ℤ)
def structureMatrix3 (R : Type) [CommRing R] (x : ι → R) : Matrix ι ι R := ∑ i, x i • (c i).map (Int.cast : ℤ → R)
def structureMatrixLinear (R : Type) [CommRing R] : (ι → R) →ₗ[R] Matrix ι ι R := Fintype.linearCombination R fun i => (c i).map (Int.cast : ℤ → R)
variable {c}
theorem structureMatrix_eq_linear (x : ι → R) : structureMatrix3 c R x = structureMatrixLinear c R x := rfl
theorem ad_map_ringHom {S : Type} [CommRing S] (φ : R →+* S) (x : ι → R) : (structureMatrix3 c R x).map φ = structureMatrix3 c S (φ ∘ x) := by
  ext; simp [structureMatrix3, Matrix.sum_apply]
variable (c k) in
def LocalChartModel : Submonoid (Matrix ι ι k) where
  carrier := {g | ∃ η : Matrix ι ι (hVolumeBound k), IsUnit η ∧ (∀ x, η * structureMatrix3 c _ x = structureMatrix3 c _ (η *ᵥ x) * η) ∧ η.map (evalZero3 k) = 1 ∧ η.map (evalOne2 k) = g}
  one_mem' := ⟨1, isUnit_one, by simp, by simp, by simp⟩
  mul_mem' := fun ⟨η, a, b, d, e⟩ ⟨η', a', b', d', e'⟩ => ⟨η * η', a.mul a', fun x => by
    rw [mul_assoc, b', ← mul_assoc, b, mulVec_mulVec, mul_assoc], by rw [Matrix.map_mul, d, d', one_mul],
    by rw [Matrix.map_mul, e, e']⟩
theorem mulVec_col_eq_of_weight_zero (inj : ∀ x, structureMatrix3 c k x = 0 → x = 0) {P P' g : Matrix ι ι k} (e : P * P' = 1) (ν : ι → ℚ)
    (inducedMap : ∀ i a b, (P' * structureMatrix3 c k (Pᵀ i) * P) a b ≠ 0 → ν a = ν i + ν b ∧ (ν i = 0 → a = b)) (h : g ∈ LocalChartModel k c)
    (hg : ∀ a b, ν a ≠ ν b → (P' * g * P) a b = 0) (i : ι) (hi : ν i = 0) : g *ᵥ Pᵀ i = Pᵀ i := by
  obtain ⟨η, u, hm, z0, hProp⟩ := h
  have e' := mul_eq_one_comm.1 e
  let A : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S), Matrix ι ι S := fun φ x => P'.map φ * structureMatrix3 c _ (P.map φ *ᵥ x) * P.map φ
  have hA : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S) a b, A φ x a b = ∑ j, x j * φ ((P' * structureMatrix3 c k (Pᵀ j) * P) a b) :=
    fun φ x a b => by
      have : P.map φ *ᵥ x = ∑ j, x j • φ ∘ Pᵀ j := by ext; simp [mulVec, dotProduct, mul_comm]
      simp only [A, this, structureMatrix_eq_linear, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, mul_smul_comm, smul_mul_assoc,
        Matrix.smul_apply, smul_eq_mul]
      simp only [← structureMatrix_eq_linear, ← ad_map_ringHom, ← Matrix.map_mul, map_apply]
  have z : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S) a b, a ≠ b → (∀ j, ν j ≠ 0 → ν a = ν j + ν b → x j = 0) → A φ x a b = 0 :=
    fun φ x a b p q => (hA φ x a b).trans (Finset.sum_eq_zero fun j _ => by
      by_cases t : (P' * structureMatrix3 c k (Pᵀ j) * P) a b = 0
      · rw [t, map_zero, mul_zero]
      · rw [q j (fun s => p ((inducedMap j a b t).2 s)) (inducedMap j a b t).1, zero_mul])
  let ι₀ := algebraMap k (hVolumeBound k)
  have cm : ∀ (f : hVolumeBound k →ₐ[k] k) (M : Matrix ι ι k), (M.map ι₀).map f = M := fun f M => by ext; simp [ι₀]
  have sp : ∀ (f : hVolumeBound k →ₐ[k] k) x, (A ι₀ x).map f.toRingHom = A (RingHom.id k) (f.toRingHom ∘ x) := fun f x => by
    ext a b; simp [hA, ι₀]
  have hMapMulEqOne : P.map ι₀ * P'.map ι₀ = 1 := by rw [← Matrix.map_mul, e]; simp
  have m1 : (P'.map ι₀ * η * P.map ι₀).map (evalOne2 k).toRingHom = P' * g * P := by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ _ (congrArg₂ _ (cm _ _) hProp) (cm _ _)
  have K := change_support_weight_bound (evalZero3 k).toRingHom (evalOne2 k).toRingHom isUnit_of_evals_ne_zero (A ι₀) (A (RingHom.id k)) (sp _) (sp _) ν
    (fun x p a b q s => z _ x a b q fun j t w => p j (lt_of_le_of_ne (by linarith) t))
    (fun x p a b q s => z _ x a b q fun j t w => p j (lt_of_le_of_ne (by linarith) t.symm))
    (η := P'.map ι₀ * η * P.map ι₀) (((IsUnit.of_mul_eq_one_right _ hMapMulEqOne).mul u).mul (.of_mul_eq_one _ hMapMulEqOne)) (fun x => by
      simp only [A, mulVec_mulVec, ← mul_assoc, hMapMulEqOne, one_mul]
      simp only [mul_assoc, ← mul_assoc (P.map ι₀), hMapMulEqOne, one_mul]
      rw [← mul_assoc η, hm, mulVec_mulVec, mul_assoc])
    (by rw [Matrix.map_mul, Matrix.map_mul]
        exact (congrArg₂ _ (congrArg₂ _ (cm _ _) z0) (cm _ _)).trans (by rw [mul_one, e']))
    (fun a b p => (congrFun (congrFun m1 a) b).trans (hg a b p)) i hi
  rw [m1] at K
  have K : A (RingHom.id k) ((P' * g * P) *ᵥ Pi.single i 1) = A (RingHom.id k) (Pi.single i 1) := by
    ext a b
    rcases eq_or_ne a b with rfl | p
    · exact K a
    · rw [z _ _ a b p fun j t _ => by simpa using hg j i (hi ▸ t), z _ _ a b p fun j t _ => Pi.single_eq_of_ne (fun s => t (by rw [s, hi])) _]
  have K := congrArg (P * · * P') K
  simp only [A, RingHom.coe_id, Matrix.map_id, mulVec_mulVec, ← mul_assoc, e, one_mul] at K
  simp only [mul_assoc, e, mul_one, ← mulVec_mulVec, mulVec_single_one] at K
  exact sub_eq_zero.1 (inj _ (by rw [structureMatrix_eq_linear, map_sub]; exact sub_eq_zero.2 K))

end PureShimura2.BinaryField
