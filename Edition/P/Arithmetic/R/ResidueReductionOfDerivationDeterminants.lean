/- Reading edition
Studies residue evaluation on a valuation ring, its compatibility with sums, products and
determinants, and uses expansions along a uniformizer to reduce derivation determinants of
forms to the residue field.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace wedge_derivative_integrality_reduction

open ArithmeticCore.V.SchemeSetting2

section CenterCompat

variable {F : Type} [Field F]

theorem det_eq_mul_of_first_col_combination {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem derivation_prod_eq_prod_mul_sum_div (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (hWitness : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => hWitness _)]
    simp only [smul_eq_mul]
    field_simp [hWitness 0]
    ring

theorem det_cons_div_prod {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (hWitness : ∀ k, v k ≠ 0) :
    jacobianDet7 D (Fin.cons (g / ∏ k, v k) v) = jacobianDet7 D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hWitness k
  unfold jacobianDet7
  refine Eq.trans (det_eq_mul_of_first_col_combination _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, derivation_prod_eq_prod_mul_sum_div _ v hWitness]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem det_cons_uniformizer_eq {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    jacobianDet7 E (Fin.cons π u) = jacobianDet7 (fun r : Fin q => E r.succ) u := by
  unfold jacobianDet7
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem det_cons_cons_uniformizer_eq_sign {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    jacobianDet7 E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * jacobianDet7 (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold jacobianDet7
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end CenterCompat


section ResidueFields

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem ev_of_mem (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem ev_coe (w : O) : ev O φ w = φ w := ev_of_mem O φ _ w.2

theorem ev_one2 : ev O φ 1 = 1 := by
  rw [ev_of_mem O φ 1 O.one_mem]
  exact map_one φ

theorem ev_add {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [ev_of_mem O φ _ hx, ev_of_mem O φ _ hy, ev_of_mem O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem ev_mul {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [ev_of_mem O φ _ hx, ev_of_mem O φ _ hy, ev_of_mem O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem ev_neg {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [ev_of_mem O φ _ hx, ev_of_mem O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem sum_mem_and_ev_sum {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, ev_coe, map_sum]
  exact Finset.sum_congr rfl fun a _ => (ev_of_mem O φ _ (h a)).symm

theorem prod_mem_and_ev_prod {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, ev_coe, map_prod]
  exact Finset.prod_congr rfl fun a _ => (ev_of_mem O φ _ (h a)).symm

theorem det_mem_and_ev_det {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let intMatrix3 : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val intMatrix3.det := by
    rw [show Subtype.val intMatrix3.det = O.toSubring.subtype intMatrix3.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact intMatrix3.det.2, ?_⟩
  rw [e, ev_coe, RingHom.map_det]
  congr 1
  ext r j
  simp [intMatrix3, ev_of_mem O φ _ (h r j)]

variable {O φ}

theorem ev_div_of_valuation_eq_one (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have huMem2 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have hNonzero : ev O φ u ≠ 0 := by
    rw [ev_of_mem O φ _ huMem2]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨huMem2, hNonzero, hxu, eq_div_of_mul_eq hNonzero ?_⟩
  rw [← ev_mul O φ hxu huMem2, div_mul_cancel₀ x hu0]

theorem ev_eq_zero_iff_valuation_lt_one (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [ev_of_mem O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [ev_mul O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [ev_one2]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [ev_add O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [ev_of_mem O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [ev_neg O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have hWitness : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((ev_eq_zero_iff_valuation_lt_one hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hWitness
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, hWitness, inv_one]
        have hInvMem50 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← ev_mul O φ hInvMem50 hx, inv_mul_cancel₀ hx0, ev_one2]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hInvMem50, he ▸ h⟩
    · right
      have hInvMem50 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨hInvMem50, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 hInvMem50
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(ev_eq_zero_iff_valuation_lt_one hφ hInvMem50).2 hlt]
      exact V.zero_mem

theorem mem_comp_iff (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end ResidueFields

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem triple_form_append {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    wedgeSum L (Fin.append c c') (Fin.append y y') = wedgeSum L c y + wedgeSum L c' y' := by
  simp [wedgeSum, Fin.sum_univ_add]

theorem sum_coeff_mul_det_append {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * jacobianDet7 Δ (Fin.append y y' a) =
      ∑ a, c a * jacobianDet7 Δ (y a) + ∑ a, c' a * jacobianDet7 Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem diagonal_sum_append {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    wedgeDerivativeEvaluation D (Fin.append c c') (Fin.append y y') = wedgeDerivativeEvaluation D c y + wedgeDerivativeEvaluation D c' y' := by
  simp [wedgeDerivativeEvaluation, Fin.sum_univ_add]

end Append

section IntegralModels

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem mem_of_valuation_eq_one {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem ne_zero_of_valuation_eq_one3 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem valuation_prod_units_eq_one {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem cons_mem {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure CompatibleResidueDerivations (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  hPiNe22 : π ≠ 0
  hPiMem : π ∈ O
  hValLt18 : O.valuation π < 1
  hDerivMem25 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem det_mem_of_preserving {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : jacobianDet7 E u ∈ O := by
  let intMatrix3 : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : jacobianDet7 E u = Subtype.val intMatrix3.det := by
    unfold jacobianDet7
    rw [show Subtype.val intMatrix3.det = O.toSubring.subtype intMatrix3.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact intMatrix3.det.2

theorem ev_det_eq_residue_det (S : CompatibleResidueDerivations O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (jacobianDet7 (fun r => D (i.succAbove (E r))) u) =
      jacobianDet7 (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (det_mem_and_ev_det O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.hDerivMem25 _ _ (hu k)).2
  unfold jacobianDet7
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem ev_uniformizer_mul_sum_eq (S : CompatibleResidueDerivations O φ D D' π i) (hRecursion3 : WedgeRepresentationAndExtensionality) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : wedgeSum ℂ c y = wedgeSum ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      wedgeSum ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * jacobianDet7 (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * jacobianDet7 (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (triple_form_append _ _ _ _).symm
  have hESpecApp := ((hRecursion3 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [hESpecApp, sum_coeff_mul_det_append, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * jacobianDet7 Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * jacobianDet7 (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [det_cons_uniformizer_eq Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.hPiNe22]
    rfl
  simp only [hα]
  have huMem2 : ∀ a k, u a k ∈ O := fun a k => mem_of_valuation_eq_one ((hg a).2 k)
  have huMem : ∀ a k, u' a k ∈ O := fun a k => mem_of_valuation_eq_one ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := ev_div_of_valuation_eq_one S.hφ (hg a).1 (valuation_prod_units_eq_one _ (hg a).2)
    exact ⟨h1, by rw [h2, (prod_mem_and_ev_prod O φ _ (huMem2 a)).2]⟩
  have hDetMem : ∀ a, jacobianDet7 (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    det_mem_of_preserving _ (fun r => S.hDerivMem25 _) _ (huMem2 a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (ev_div_of_valuation_eq_one S.hφ (hg' b).1 (valuation_prod_units_eq_one _ (hg' b).2)).2.2.1
  have hDeltaDetMem : ∀ b, jacobianDet7 Δ (u' b) ∈ O := fun b => det_mem_of_preserving _ (fun r => S.hDerivMem25 _) _ (huMem b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * jacobianDet7 Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * jacobianDet7 Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (hDeltaDetMem b)
    refine ⟨mul_mem S.hPiMem h1, ?_⟩
    rw [ev_mul O φ S.hPiMem h1, (ev_eq_zero_iff_valuation_lt_one S.hφ S.hPiMem).2 S.hValLt18, zero_mul]
  have hQuotMem : ∀ a, g a / (∏ k, u a k) * jacobianDet7 (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (hDetMem a)
  rw [ev_add O φ (sum_mem_and_ev_sum O φ _ hQuotMem).1 (sum_mem_and_ev_sum O φ _ fun b => (hβ b).1).1, (sum_mem_and_ev_sum O φ _ hQuotMem).2,
    (sum_mem_and_ev_sum O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ev_mul O φ (hA a).1 (hDetMem a), (hA a).2, ev_det_eq_residue_det S J (u a) (huMem2 a)]

end IntegralModels

end wedge_derivative_integrality_reduction

theorem wedge_derivative_integrality_reduction : WedgeDerivativeIntegralityReduction := by
  intro hDiscr hRecursion3 hReduction25 hLocalReduction hSplit hRF K _ _ X p t O D z c y i hEvalConv hTraceHeight hPD hD hEvalMem hDerivMem25
    hu hlog
  obtain ⟨hDiscrSpec, hDiscrBound, hPiNe22⟩ := hDiscr ℂ K X O hPD
  have hValLt18 : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : IsDiscreteUniformizer O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := hPiNe22.2 a ha
    have h1 : O.valuation hDiscrBound < 1 := (hPiNe22.1.2 hDiscrBound).2 le_rfl
    have e : O.valuation hDiscrBound = O.valuation (z i) :=
      le_antisymm ((hu.2 hDiscrBound).1 h1) ((hPiNe22.1.2 (z i)).1 hValLt18)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, hReducedPhi, hReducedD, hReducedData, hReducedEq, hD'⟩ :=
    hRF ℂ K X (p + 1) O D (fun l => ⟨z l, hEvalMem l⟩) i hDerivMem25 hTraceHeight hPD hD hu
  have S : wedge_derivative_integrality_reduction.CompatibleResidueDerivations O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      hPiNe22 := hu.1
      hPiMem := hEvalMem i
      hValLt18 := hValLt18
      hDerivMem25 := hDerivMem25
      hD' := fun a w hw => by
        rw [wedge_derivative_integrality_reduction.ev_of_mem O φ _ hw, wedge_derivative_integrality_reduction.ev_of_mem O φ _ (hDerivMem25 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, hTorsionCompat, hGridMem, hg1, hgAux, hOmega2⟩ :=
    hSplit ℂ K p O O (z i) (wedgeSum ℂ c y) hdisc (hlog O hDiscrSpec)
  have huMem2 : ∀ a k, u1 a k ∈ O := fun a k => wedge_derivative_integrality_reduction.mem_of_valuation_eq_one ((hg1 a).2 k)
  have hIntegral : IsGlobalLogForm (wedgeSum ℂ (fun a => wedge_derivative_integrality_reduction.ev O φ (g1 a) /
      ∏ k, wedge_derivative_integrality_reduction.ev O φ (u1 a k)) (fun a k => wedge_derivative_integrality_reduction.ev O φ (u1 a k))) := by
    intro V hV
    have hConstMem : ∀ a : ℂ, algebraMap ℂ K a ∈ wedge_derivative_integrality_reduction.comp O φ hφ V := fun a =>
      ⟨hDiscrSpec a, by rw [wedge_derivative_integrality_reduction.ev_of_mem O φ _ (hDiscrSpec a), hReducedPhi]; exact hV a⟩
    obtain ⟨s2, s2', g2, hLeMul, hE2Bound, hTauEq, hg2, hG2Ge, hOmega⟩ :=
      hSplit ℂ K p O (wedge_derivative_integrality_reduction.comp O φ hφ V) (z i) (wedgeSum ℂ c y) hdisc
        (hlog _ hConstMem)
    have hgTwoIntegral : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (hLeMul a k) = 1 := fun a =>
      ⟨((wedge_derivative_integrality_reduction.mem_comp_iff O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have hgPrimeIntegral : ∀ a, hE2Bound a ∈ O ∧ ∀ k, O.valuation (hTauEq a k) = 1 := fun a =>
      ⟨((wedge_derivative_integrality_reduction.mem_comp_iff O φ hφ V _).1 (hG2Ge a).1).1, (hG2Ge a).2⟩
    have heq : wedgeSum ℂ (fun a => wedge_derivative_integrality_reduction.ev O φ (g1 a) /
        ∏ k, wedge_derivative_integrality_reduction.ev O φ (u1 a k)) (fun a k => wedge_derivative_integrality_reduction.ev O φ (u1 a k)) =
        wedgeSum ℂ (fun a => wedge_derivative_integrality_reduction.ev O φ (g2 a) / ∏ k, wedge_derivative_integrality_reduction.ev O φ (hLeMul a k))
          (fun a k => wedge_derivative_integrality_reduction.ev O φ (hLeMul a k)) := by
      refine ((hRecursion3 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), hEvalMem _⟩) hReducedEq (fun J _ => ?_)
      exact (wedge_derivative_integrality_reduction.ev_uniformizer_mul_sum_eq S hRecursion3 c y g1 u1 hTorsionCompat hGridMem hg1 hgAux hOmega2 J).symm.trans
        (wedge_derivative_integrality_reduction.ev_uniformizer_mul_sum_eq S hRecursion3 c y g2 hLeMul hE2Bound hTauEq hgTwoIntegral hgPrimeIntegral hOmega J)
    rw [heq]
    exact ⟨s2, fun a => wedge_derivative_integrality_reduction.ev O φ (g2 a), fun a k => wedge_derivative_integrality_reduction.ev O φ (hLeMul a k),
      fun a => ((wedge_derivative_integrality_reduction.mem_comp_iff O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have hReducedResult := hEvalConv κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), hEvalMem _⟩) hReducedD hReducedData hIntegral
    hReducedEq
  have happ := hOmega2.trans (wedge_derivative_integrality_reduction.triple_form_append _ _ _ _).symm
  have hsrc : wedgeDerivativeEvaluation D c y = wedgeDerivativeEvaluation D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => hTorsionCompat a / ∏ k, hGridMem a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) hGridMem) := by
    rw [← hLocalReduction ℂ K (p + 1) t D z c y hD, ← hLocalReduction ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hReduction25 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, wedge_derivative_integrality_reduction.diagonal_sum_append]
  refine add_mem ?_ ?_
  · show ∑ a, jacobianDet7 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have hDetCons : ∀ a, jacobianDet7 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (jacobianDet7 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have hWitness : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using wedge_derivative_integrality_reduction.ne_zero_of_valuation_eq_one3 ((hg1 a).2 k)
      have h := wedge_derivative_integrality_reduction.det_cons_div_prod D (g1 a) _ hWitness
      rw [Fin.prod_cons] at h
      rw [h, wedge_derivative_integrality_reduction.det_cons_cons_uniformizer_eq_sign D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [hDetCons]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => wedge_derivative_integrality_reduction.cons_mem (hg1 a).1 (huMem2 a)
    have hDetQuot : ∀ a, jacobianDet7 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        wedge_derivative_integrality_reduction.ev O φ (jacobianDet7 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        jacobianDet7 D' (Fin.cons (wedge_derivative_integrality_reduction.ev O φ (g1 a)) fun k => wedge_derivative_integrality_reduction.ev O φ (u1 a k)) /
          ∏ k, wedge_derivative_integrality_reduction.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := wedge_derivative_integrality_reduction.ev_div_of_valuation_eq_one hφ
        (wedge_derivative_integrality_reduction.det_mem_of_preserving _ (fun r => hDerivMem25 _) _ (hcons a))
        (wedge_derivative_integrality_reduction.valuation_prod_units_eq_one _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := wedge_derivative_integrality_reduction.ev_det_eq_residue_det S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (wedge_derivative_integrality_reduction.prod_mem_and_ev_prod O φ _ (huMem2 a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := wedge_derivative_integrality_reduction.sum_mem_and_ev_sum O φ _ fun a => (hDetQuot a).1
    have hEvalSum : wedge_derivative_integrality_reduction.ev O φ (∑ a, jacobianDet7 (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← hReducedResult]
      unfold wedgeDerivativeEvaluation
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hDetQuot a).2]
      have hNonzero : ∀ k, wedge_derivative_integrality_reduction.ev O φ (u1 a k) ≠ 0 := fun k =>
        (wedge_derivative_integrality_reduction.ev_div_of_valuation_eq_one hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (wedge_derivative_integrality_reduction.det_cons_div_prod D' _ _ hNonzero).symm
    have hlt := (wedge_derivative_integrality_reduction.ev_eq_zero_iff_valuation_lt_one hφ hsum.1).1 hEvalSum
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, jacobianDet7 D (Fin.cons (hTorsionCompat b / ∏ k, hGridMem b k) (hGridMem b)) ∈ O
    refine sum_mem fun b _ => ?_
    have hWitness : ∀ k, hGridMem b k ≠ 0 := fun k => wedge_derivative_integrality_reduction.ne_zero_of_valuation_eq_one3 ((hgAux b).2 k)
    rw [wedge_derivative_integrality_reduction.det_cons_div_prod D (hTorsionCompat b) (hGridMem b) hWitness]
    exact (wedge_derivative_integrality_reduction.ev_div_of_valuation_eq_one hφ (wedge_derivative_integrality_reduction.det_mem_of_preserving D hDerivMem25 _
      (wedge_derivative_integrality_reduction.cons_mem (hgAux b).1 fun k => wedge_derivative_integrality_reduction.mem_of_valuation_eq_one ((hgAux b).2 k)))
      (wedge_derivative_integrality_reduction.valuation_prod_units_eq_one _ (hgAux b).2)).2.2.1


end ArithmeticCore.imports
