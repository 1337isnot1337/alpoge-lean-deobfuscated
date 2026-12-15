/- Reading edition
Develops the linear map built from structure matrices, its bracket and base-change
identities, Killing-form injectivity of ad, and uses these to lift Lie-compatible frames
across square-zero ideals.
-/

import P.PureShimura.D.DifferentialChartsAndFrameLifting
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset PureShimura2.L
open normProduct (GradedPairingData)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → SquareMatrix N B} {L : LieLattice2 N}

theorem derivation_finset_sum_apply6 {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def structureCombination2 (c : Fin N → SquareMatrix N B) : Vec2 N B →ₗ[B] SquareMatrix N B := Fintype.linearCombination B c
theorem structureCombination_apply (c : Fin N → SquareMatrix N B) (x : Vec2 N B) : continuous_ad c x = structureCombination2 c x := rfl
theorem apply_single3 (c : Fin N → SquareMatrix N B) (j : Fin N) : continuous_ad c (Pi.single j 1) = c j := by simp [continuous_ad, Pi.single_apply]
theorem structureCombination_map (β : B →+* R) (c : Fin N → SquareMatrix N B) (x : Vec2 N B) : (continuous_ad c x).map β = continuous_ad (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [continuous_ad, Matrix.sum_apply]
theorem ad_map_ringHom (β : B →+* R) (x : Vec2 N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem comp_mulVec4 {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (structureCombination_map β c fun k => c i k j)⟩
theorem structureCombination_bracket (h : Lie c) (x y : Vec2 N B) : continuous_ad c (continuous_ad c x *ᵥ y) = continuous_ad c x * continuous_ad c y - continuous_ad c y * continuous_ad c x := by
  have e : ∀ i j, structureCombination2 c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [structureCombination_apply, continuous_ad, pi_eq_sum_univ' y]
  simp only [continuous_ad, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem intertwine_of_basis {c' : Fin N' → SquareMatrix N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = continuous_ad c' (g *ᵥ Pi.single j 1) * g)
    (x : Vec2 N B) : g * continuous_ad c x = continuous_ad c' (g *ᵥ x) * g := by
  conv_rhs => rw [structureCombination_apply, pi_eq_sum_univ' x]
  simp only [continuous_ad, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem intertwining_map_ringHom {c' : Fin N' → SquareMatrix N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * continuous_ad c x = continuous_ad c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * continuous_ad (fun i => (c i).map β) x = continuous_ad (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := intertwine_of_basis fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, apply_single3, structureCombination_map, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (killingMatrix2 L B).det)
include u
theorem matrix_eq_of_killing_pairing {S T : SquareMatrix N B} (h : ∀ z x, z ⬝ᵥ killingMatrix2 L B *ᵥ S *ᵥ x = z ⬝ᵥ killingMatrix2 L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (matrix_ext_of_dot_mul_vec fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem ad_injective2 {x y : Vec2 N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := killing_eq_trace_ad_mul (L := L) (Pi.single i 1) x
    rwa [e, ← killing_eq_trace_ad_mul, single_one_dotProduct, single_one_dotProduct] at this)
theorem tripleUltrafilter {δ : SquareMatrix N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : Vec2 N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ adLinear L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ killingMatrix2 L B *ᵥ y = (ad L B x * δ).trace := ⟨(killingMatrix2 L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, matrix_eq_of_killing_pairing u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [killing_eq_trace_ad_mul, ad_bracket_eq_commutator] at this
  rw [killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, d, ad_bracket_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem grading_map (s : GradedPairingData) (β : B →+* R) : (intervalGrading s B).map β = intervalGrading s R := by
  rw [intervalGrading, diagonal_map (map_zero β)]; simp [intervalGrading]
theorem grading_pow_three (s : GradedPairingData) : intervalGrading s B ^ 3 = intervalGrading s B := by
  rw [intervalGrading, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem ad_grading_mulVec_commutator (s : GradedPairingData) (x : Vec2 s.N B) : ad s.L B (intervalGrading s B *ᵥ x) = intervalGrading s B * ad s.L B x - ad s.L B x * intervalGrading s B := by
  ext p q
  simp only [intervalGrading, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.inducedMap a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem map_eq_zero_iff2 {S : SquareMatrix N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem mul_eq_zero_of_mem {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem mul_eq_zero_of_map_zero {S T : SquareMatrix N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => mul_eq_zero_of_mem hI (map_eq_zero_iff2.1 h i k) (map_eq_zero_iff2.1 h' k j))
theorem isUnit_of_map {g : SquareMatrix N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -mul_eq_zero_of_mem hI e e))

theorem exists_square_zero_conjugator (u : IsUnit (killingMatrix2 L B).det) (ρ : Vec2 N B →ₗ[B] SquareMatrix N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : SquareMatrix N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = adLinear L B + φ := ⟨ρ - adLinear L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← ad_eq_ad_linear] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (SquareMatrix N B)).compl₁₂ (adLinear L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ killingMatrix2 L B *ᵥ ((killingMatrix2 L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := map_eq_zero_iff2.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => map_eq_zero_iff2.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((killingMatrix2 L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (killingMatrix2 L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (map_eq_zero_iff2.1 p i j)
    refine ⟨?_, map_eq_zero_iff2.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => mul_eq_zero_of_mem hI (m i) (map_eq_zero_iff2.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, matrix_eq_of_killing_pairing u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [killing_eq_trace_ad_mul, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, killing_eq_trace_ad_mul, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := matrix_eq_of_killing_pairing u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, ad_add, map_add, (v _ (e x) y).1, ad_bracket_eq_commutator] at this
        linear_combination (norm := noncomm_ring) this + mul_eq_zero_of_map_zero hI (e x) (e y) - mul_eq_zero_of_map_zero hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [killing_eq_trace_ad_mul, ad_bracket_eq_commutator] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        killing_eq_trace_ad_mul, ← trace_add, ← mul_add, r, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_bracket_eq_commutator, ad_bracket_eq_commutator]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, ad_add]
    linear_combination (norm := noncomm_ring) p + mul_eq_zero_of_map_zero hI z (e x) - mul_eq_zero_of_map_zero hI (v _ z x).2 z
end

theorem square_zero_frame_lifting_holds : squareZeroFrameLifting := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, hG3⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have hCubeEq : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.inducedMap.1
    rwa [map_pow, RingHom.mapMatrix_apply, structureCombination_map] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => structureCombination_map _ _ x
  have hAux := grading_pow_three (B := B) s
  have hQuotZero : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - intervalGrading s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact hG3.trans (congrArg (· * _) (grading_map s _).symm)
  have hAdDeriv := structureCombination_bracket lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at hAdDeriv
  unfold IsCompatibleGauge
  generalize P.ad φ (φ ∘ P.h) = θ at hCubeEq hQuotZero hAdDeriv
  have de := ad_grading_mulVec_commutator (B := B) s
  generalize intervalGrading s B = η at hAux hQuotZero de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) hAux * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * hCubeEq)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * hCubeEq - hAux * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * hAux * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * hAux * g
      rw [← hW] at hQuotZero
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, hQuotZero, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := isUnit_of_map hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, hPsi⟩ := exists_square_zero_conjugator hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ structureCombination2 _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← structureCombination_apply]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, structureCombination_bracket lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← comp_mulVec4, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← ad_map_ringHom] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, hAdDeriv, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(isUnit_of_map hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    map_eq_zero_iff2.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := hPsi (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end PureShimura2.matrixSubring2.P
