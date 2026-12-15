/- Reading edition
Combines bounded-height period representatives with matrix images modulo an exponent to
encode polarized complex structures up to integral isomorphism and derive computable
counting bounds.
-/

import P.Periods.E.EffectivePeriodAndPolarizationConditions
import P.Periods.P.PeriodDataImpliesEffectiveFiniteness
import P.Periods.T.ThetaProportionalityAndPeriodMatrices
import P.Periods.S.SmallHeightThetaRelations

namespace PeriodLatticeRealization

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem exists_small_cover {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open Transcendence.K Module Height in
theorem exists_bounded_period_representatives (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) (level : twiceFactorialPeriodBound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ thetaHeightPigeonholeBound g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicThetaPoint g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * periodMatrix z.Ω = periodMatrix Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := exists_small_cover (Fintype.piFinset fun _ : LayeredIndex (Fin g) M × LayeredIndex (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => CellAssignment Ω' ∧ ∃ c : ℂ, thetaNullValue M Ω = c • thetaNullValue M Ω')
    (code := fun Ω t => CellAssignment Ω ∧ t = fun b => thetaNullValue M Ω b.1 / thetaNullValue M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero s (even_iff_two_dvd.2 (.trans (by decide) hNormOne10)) M₀ 0)
      replace hb : thetaNullValue M Ω b ≠ 0 := fun q => hb (by
        rw [theta_const_eq_translate s, translateWitt, zero_add, show thetaChar _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', thetaNullValue M Ω b / thetaNullValue M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [thetaHeightPigeonholeBound] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, hKappa, e⟩ := z.hMatchesClass
    obtain ⟨l, a, o, r⟩ := exists_bounded_annihilating_list z.i hd ((mul_height_ratio_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hKappa, Function.comp_apply] using r)
    ⟨z.siegelProof, rfl⟩
  exact ⟨Ω, mem, exists_symplectic_period_change z M₀ level s q⟩

omit [DecidableEq κ] in
theorem IsComplexStructure.intertwines_of_period_matrix_map {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : IsComplexStructure P j) (h' : IsComplexStructure P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : IntertwinesComplex j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem mul_eq_smul_one_of_reverse_mul {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def matrixImageMod (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem factor_of_eq_matrixImageMod {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : matrixImageMod k C = matrixImageMod k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def EncodesPolarizedStructure (k : ℕ) (x : Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (symplecticIndex g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ), IsUnit N.det ∧
    IsComplexStructure (N * (periodMatrix t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      matrixImageMod k C = t.2

theorem EncodesPolarizedStructure.uniqueness2 (k₀ : k ≠ 0) {x y : Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ} {t}
    (hx : EncodesPolarizedStructure k x t) (hy : EncodesPolarizedStructure k y t) : ∃ a, IsUnit a ∧ IntertwinesComplex x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := factor_of_eq_matrixImageMod (mul_eq_smul_one_of_reverse_mul k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := factor_of_eq_matrixImageMod (mul_eq_smul_one_of_reverse_mul k₀ d) (r'.trans r.symm)
  have hMulOne : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b hMulOne, p.intertwines_of_period_matrix_map p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem encode_of_symplectic_period_change {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} {j}
    (d : N.det ≠ 0) (p : IsComplexStructure (N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * periodMatrix Ω = periodMatrix Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : EncodesPolarizedStructure k (j, E) (Ω', matrixImageMod k (U * C)) := by
  have m (X Y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := periodMatrix Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (symplecticIndex g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (periodMatrix Ω'), ← m, mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2 in
theorem IsPeriodLatticeCommensurable.exists_numberField_of_algebraic_data {K : AbelianVarietyGalois.ComplexSubfield} [NumberField K] {A : AbelianVarietyGalois.AbelianVariety3 K} {σ : K →+* ℂ} {U}
    {t : Fin (AbelianVarietyGalois.dim A) → _} {u : _ →+ AbelianVarietyGalois.CoordinateFamily A σ} {b n : ℕ} {Ω} (h : IsPeriodLatticeCommensurable u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : AbelianVarietyGalois.dim A ≤ b)
    (good : ∀ (w : AbelianVarietyGalois.FinitePlace6 K) (E : AbelianVarietyGalois.CoordinateRankEmbedding w), n < E.p → AbelianVarietyGalois.GoodReduction3 A w)
    (x : AbelianVarietyGalois.IsNormalizedExponential (U := U) t u) : ∃ (L : AbelianVarietyGalois.ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ degreeDiscriminantBound (b + M + k) := by
  obtain ⟨hOmegaPos, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaPos hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) hNormOne10 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem exists_computable_arithmetic_bound {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, degreeDiscriminantBound (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := degree_discriminant_bound_computable
  ⟨fun x => degreeDiscriminantBound (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem computable_required_period_level : Computable twiceFactorialPeriodBound := by
  have h : Computable fun g => projectionBoundConstant g 2 := computable_projectionBound.comp .id (.const 2)
  unfold twiceFactorialPeriodBound
  exact Computable2.tailComplementSum.mul (.const 2) (Computable2.tailComplementSum.factorial2 (Computable2.tailComplementSum.mul (by fun_prop) h))

theorem exists_computable_period_code_bound {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = thetaHeightPigeonholeBound (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  simp only [thetaHeightPigeonholeBound, e]
  fun_prop

theorem counting_bound_of_height_bound {β : ℕ → ℕ} (hβ : Computable β) (l : EffectiveCoverThetaHeight β) : EffectivePolarizedRepresentatives β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := exists_computable_log_height_bound
  obtain ⟨M, hM, M₀, hNormOne10, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, twiceFactorialPeriodBound g ∣ M g :=
    ⟨fun g => 8 * twiceFactorialPeriodBound g, Computable2.tailComplementSum.mul (.const 8) computable_required_period_level,
      fun g => by unfold twiceFactorialPeriodBound; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := exists_computable_arithmetic_bound (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := exists_computable_period_code_bound (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => le_sum_map_range fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    exists_bounded_period_representatives (M₀ g) (hNormOne10 g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => exists_small_cover (S g ×ˢ Finset.univ)
    fun x y t => EncodesPolarizedStructure.uniqueness2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, hX, f⟩ := exists_polarized_period_normal_form F.periodLattice4 hE.alternating hE.positive
  obtain ⟨E', hExp⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hExp]
  have cast (m : symplecticIndex _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ periodMatrix Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← hX, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : IsPeriodLatticeCommensurable F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mul_eq_smul_one_of_reverse_mul k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((periodMatrix Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.uniformization2 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.exists_numberField_of_algebraic_data k₀ (M₀ (AbelianVarietyGalois.dim A)) (hNormOne10 _) hb hg good F.uniformization2
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_three_pow_of_log_height ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.siegelProof
      (small.mono (y _ ▸ le_add_right le_add_self)) (period_comparison_refl _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (encode_of_symplectic_period_change d (hX ▸ F.periodLattice4) f i t u)

end PeriodLatticeRealization
