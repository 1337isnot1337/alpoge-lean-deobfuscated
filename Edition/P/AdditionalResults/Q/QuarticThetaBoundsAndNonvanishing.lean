/- Reading edition
Uses quartic theta identities and character values of absolute value one to bound theta
values by two-torsion values and propagate nonvanishing to dyadic torsion.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.T.ThetaModelQuarticIdentity
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : RatCharSpace n → k} {a a' b b' : RatCharSpace n}

theorem satisfiesRiemannRelations_of_model {e : AlgNumbers →+* ℂ} {Ω c} {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} (h : ArithmeticThetaValues e Ω c E θ) : RiemannThetaRelations E θ :=
  ⟨AbstractTheta.transfer5 e.injective (RingHom.id _) (seriesOrderAtLeast.normalization_ne_zero h) (by
    simpa only [h.ex, ← h.exceptionRateNNReal] using complex_theta_system h.sg (r := 2) two_ne_zero), seriesOrderAtLeast.theta_model_quartic_identity h⟩

theorem RiemannThetaRelations.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : RatCharSpace n → R} {c : k} (c₀ : c ≠ 0)
    (h : RiemannThetaRelations (fun t => f (E t)) fun a => c * f (θ a)) : RiemannThetaRelations (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨AbstractTheta.transfer5 i φ c₀ h.thetaRel, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : LayeredIndex n 2, E (hyPolar (hpq2 b) (∑ j, a j)) * ∏ i, θ (a i + hpq2 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.exists_torsion_shift_prod_norm_le a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem character_is_root_of_unity (h : AbstractTheta 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (LatticeResidues.character_int_mul_and_ne_zero h _ t).1, ← TwistedTheta.char_two_mul_int h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem abs_val_root_of_unity {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem theta_eq_character_mul_torsion_rep (h : AbstractTheta 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ intLattice n) :
    ∃ (c : LayeredIndex n m) (t : ℚ), θ a = E t * θ (hpq2 c) := by
  obtain ⟨c, e⟩ := LatticeResidues.exists_residue_mod_lattice z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (hpq2 c) a).symm).trans (h.remaining_condition _ _ e)⟩

theorem exists_even_level_quartic_identity (h : RiemannThetaRelations E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : LayeredIndex n m → LayeredIndex n 2 → LayeredIndex n m) (w : LayeredIndex n m → LayeredIndex n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (hpq2 t) ^ 4 = ∑ b, E (w t b) * (θ (hpq2 (s t b)) * θ (hpq2 b) ^ 3) := by
  choose s w e using fun (x : LayeredIndex n m) (b : LayeredIndex n 2) =>
    theta_eq_character_mul_torsion_rep h.thetaRel z (a := 2 • hpq2 x + hpq2 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (TwistedTheta.nsmul_torsion_rep_mem z x) 2) (LatticeResidues.up d (TwistedTheta.nsmul_torsion_rep_mem two_ne_zero b)))
  refine ⟨s, fun t b => hyPolar (hpq2 b) (2 • hpq2 t) + w t b, fun t => ?_⟩
  have := h.exists_torsion_shift_prod_norm_le ![2 • hpq2 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • hpq2 t, 0, 0, 0] : Fin 4 → RatCharSpace n) j = 2 • hpq2 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • hpq2 t = hpq2 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.thetaRel.even,
    show 2 • hpq2 t - hpq2 t = hpq2 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.thetaRel.add]
  ring

theorem abs_bound_of_quartic_system {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem quartic_abs_bounds {K T : Type} [Field K] [Fintype T] {X : T → K} {a : LayeredIndex n 2 → K}
    {s : T → LayeredIndex n 2 → T} {w : T → LayeredIndex n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨abs_bound_of_quartic_system h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using abs_bound_of_quartic_system (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem exists_nsmul_mem_int_lattice (a : RatCharSpace n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ intLattice n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have hNNeZero : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ intLattice n := TwistedTheta.mem_int_lattice_iff.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 hNNeZero, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem RiemannThetaRelations.le (h : RiemannThetaRelations E θ) (v : AbsoluteValue k ℝ) (a : RatCharSpace n) :
    (∃ b : LayeredIndex n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (hpq2 b))) ∧
      (IsNonarchimedean v → ∃ b : LayeredIndex n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (hpq2 b))) := by
  obtain ⟨N, z, l⟩ := exists_nsmul_mem_int_lattice a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := exists_even_level_quartic_identity h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := theta_eq_character_mul_torsion_rep h.thetaRel z' (LatticeResidues.up (dvd_mul_left N 2) l)
  have := quartic_abs_bounds (X := fun t => θ (hpq2 t)) (a := fun b => θ (hpq2 b)) e v
    (fun t b => abs_val_root_of_unity v (character_is_root_of_unity h.thetaRel _)) c
  rwa [u, mul_left_comm, map_mul, abs_val_root_of_unity v (character_is_root_of_unity h.thetaRel _), one_mul]

theorem exists_half_shift_theta_ne_zero (h : RiemannThetaRelations E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → RatCharSpace n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ intLattice n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.exists_torsion_shift_prod_norm_le fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨hpq2 b, TwistedTheta.nsmul_torsion_rep_mem two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem RiemannThetaRelations.specMapOfRingHom (h : RiemannThetaRelations E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : HoldsOnEveryCoset fun b : LayeredIndex n r => θ (hpq2 b) ≠ 0) : SubFamily θ := by
  let P : RatCharSpace n → Prop := fun a => ∃ b, 2 • b ∈ intLattice n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have hSubClosed : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, hxMem16⟩ ⟨y, hyBound, y2⟩
    obtain ⟨b, hScaledLe, hCapacity⟩ := exists_half_shift_theta_ne_zero h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [hxMem16, hxMem16, y2, (h.thetaRel.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem hyBound x1) hScaledLe
    · convert hCapacity using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ intLattice n → ∃ b, 4 • b ∈ intLattice n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := LatticeResidues.exists_residue_mod_lattice z (LatticeResidues.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨hpq2 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ hSubClosed (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ intLattice n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have hFourSmul : ∀ {b}, 4 • b ∈ intLattice n → P b := fun {b} l => by
    obtain ⟨x, x1, hxMem16⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert hSubClosed (hSubClosed (p0 hxMem16) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 hxMem16) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, hxMem16⟩
    have := exists_half_shift_theta_ne_zero h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [hxMem16, f2, (h.thetaRel.even _).trans_ne f2, f2]) 0
    convert hSubClosed (hFourSmul (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end diagonalEqualizer.K

end
