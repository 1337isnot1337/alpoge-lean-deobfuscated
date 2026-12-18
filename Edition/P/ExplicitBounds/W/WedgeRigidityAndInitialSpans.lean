/- Reading edition
Establishes wedge transformation laws, rigidity criteria for initial spans of independent
vectors, a logarithmic sum bound from successive ratio estimates, and explicit lower
bounds for a product size factor.
-/

import P.ExplicitBounds.L.LocalSchemesAndExteriorCoordinates
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem wedge_smul_eq_prod_smul {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    wedge2 (fun a => c a • u a) = (∏ a, c a) • wedge2 u := by
  funext I
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem wedge_linear_combination_eq_det_smul {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    wedge2 (fun b => ∑ a, P a b • u a) = P.det • wedge2 u := by
  funext I
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (minorIndices n s I a)) =
      (Matrix.of fun a b => u b (minorIndices n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem selected_wedge_smul_eq_prod_smul {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    selectedWedge (fun r => m r • L r) J = (∏ a, m (J a)) • selectedWedge L J :=
  wedge_smul_eq_prod_smul (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem wedge_kernel_space_smul_forms {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    wedgeRelationSpace (fun r => m r • L r) om = wedgeRelationSpace L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext omega2
  show (∀ J : Fin k → Fin R, selectedWedge (fun r => m r • L r) J ⬝ᵥ om = 0 →
      selectedWedge (fun r => m r • L r) J ⬝ᵥ omega2 = 0) ↔
    ∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ om = 0 → selectedWedge L J ⬝ᵥ omega2 = 0
  simp only [selected_wedge_smul_eq_prod_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem wedge_kernel_space_smul_vector {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : wedgeRelationSpace L (c • om) = wedgeRelationSpace L om := by
  ext omega2
  show (∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ (c • om) = 0 → selectedWedge L J ⬝ᵥ omega2 = 0) ↔
    ∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ om = 0 → selectedWedge L J ⬝ᵥ omega2 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem rigid_of_basis_wedge_span {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : wedgeRelationSpace L (wedge2 u) = Submodule.span K {wedge2 u}) : IsDeterminedByWedgeRelations L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have hLinIndep : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ hLinIndep (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : subspaceBasis T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc subspaceBasis T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have hDetUnit : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, wedge_linear_combination_eq_det_smul, wedge_kernel_space_smul_vector L hDetUnit.ne_zero, hE,
    Submodule.span_singleton_smul_eq hDetUnit]

omit [NumberField K] in
theorem span_initial_vectors_eq_initial_span (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (initialFamily x k hk)) = spanFirstVectors x k := by
  unfold spanFirstVectors initialFamily
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_initial_span {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (spanFirstVectors x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_initial_vectors_eq_initial_span x hk, finrank_span_eq_card (b := initialFamily x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem initial_span_mono (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : spanFirstVectors x k ≤ spanFirstVectors x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem initial_span_zero (x : Fin n → Fin n → K) : spanFirstVectors x 0 = ⊥ := by
  simp [spanFirstVectors]

theorem initial_span_eq_top {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : spanFirstVectors x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [spanFirstVectors, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem initial_vector_mem_initial_span (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    initialFamily x k hk a ∈ spanFirstVectors x k := by
  rw [← span_initial_vectors_eq_initial_span x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem initial_span_rigid_of_wedge_span {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (hkPos : 1 ≤ k)
    (hE : wedgeRelationSpace L (wedge2 (initialFamily x k hk.le)) =
      Submodule.span K {wedge2 (initialFamily x k hk.le)}) : IsDeterminedByWedgeRelations L (spanFirstVectors x k) := by
  have hfr := finrank_initial_span hli hk.le
  refine rigid_of_basis_wedge_span L hfr (initial_vector_mem_initial_span x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem sum_log_le_of_successive_ratio_bound {n startIndex : ℕ} (lam : Fin n → ℝ) (hLamPos : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (hOneLeIndex : 1 ≤ startIndex) (hIndexLe : startIndex ≤ n) (hLastLeOne : ∀ h : startIndex - 1 < n, lam ⟨startIndex - 1,
        h⟩ ≤ 1)
    {q : ℝ} (hqNonneg : 0 ≤ q)
    (hE : ∀ k (hk : k < n), startIndex ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hLogLamLe : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (hLastLeOne (by omega))
      simpa using Real.log_nonpos (hLamPos _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < startIndex
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (hLastLeOne (by omega))
        have h2 := Real.log_nonpos (hLamPos _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hqNonneg
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (hLamPos _).ne' (hLamPos _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have hSumRangeTwice : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => hLogLamLe j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [hSumRangeTwice n]
  rw [h2] at h1
  linarith

theorem explicit_size_factor_bounds (c₃ c7 cs3 exponent11 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (cs3 : ℝ) + 1 + R * (n + cs3 + exponent11) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((c7 : ℝ) * ((cs3 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRLePow : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ hOneLeR (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ c7 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ cs3 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ exponent11 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hOneLeProd : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have hMEq : M = ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + c7 + exponent11 + 1 → a * ((cs3 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((cs3 : ℝ) + 1) ≤ ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have hProdLeM : ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) ≤ M := by
      rw [hMEq]
      exact le_mul_of_one_le_right (by positivity) hOneLeProd
    linarith
  have hC3LeM : ((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have hC7LeM : (c7 : ℝ) * ((cs3 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have hMNonneg : 0 ≤ M := le_trans (by positivity) hC3LeM
  have hSizeLeM : (cs3 : ℝ) + 1 + R * (n + cs3 + exponent11) ≤ M := by
    have e1 : 0 ≤ ((cs3 : ℝ) + 1) * ((exponent11 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((cs3 : ℝ) + 1 + R * (n + cs3 + exponent11)) := by
      ring_nf
      positivity
    have g1 : ((exponent11 : ℝ) + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (exponent11 : ℝ) + 1 ≤ (c₃ : ℝ) + c7 + exponent11 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have hMulLe := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have hOneLeEight : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg hMNonneg (by linarith)) hOneLeEight
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨hMNonneg, hSizeLeM, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) hMNonneg
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hC7LeM
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have hLinearLe : (n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1)) -
          ((n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have hMulBound := mul_le_mul_of_nonneg_left hC3LeM (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hNSuccLe : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have hMulRight := mul_le_mul_of_nonneg_right hNSuccLe hMNonneg
    have hChainLe := mul_le_mul_of_nonneg_left (hLinearLe.trans (hMulBound.trans hMulRight))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ArithBounds.SubspaceTheorem2
