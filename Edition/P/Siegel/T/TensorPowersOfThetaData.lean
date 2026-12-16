/- Reading edition
Builds block-diagonal tensor powers of theta functions and symplectic data, proving that
character twists, correspondences, and Galois transport properties are preserved under
taking tensor powers.
-/

import P.Siegel.D.DivisibleSequencesAndAffineBlockMatrices
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem exists_character_twist_vector (D : ActionCompatibilityData Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (logDeriv2 Ω (matrixCentralizer m) ((2 : ℂ)⁻¹ • matrixCentralizer e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.leftRightDotProduct m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.leftRightDotProduct]), mulVec_zero]
  rw [← intToComplex_mulVec_cast, ← mulVec_smul, D.form.dualValuation]
  refine additive_char_eq_exp (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := form_lattice_eq_int Ω (cast_mem_lattice x) (cast_mem_lattice z)
    have h1 := D.mul_eq_cocycle_mul_add (γ *ᵥ x) (γ *ᵥ z)
    rw [← intToComplex_mulVec_cast, ← intToComplex_mulVec_cast, form_mulVec_mulVec, ← intToComplex_transpose, ← map_mul, ← map_mul, hγ, ← logDeriv2, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.mul_eq_cocycle_mul_add x z, mul_mul_mul_comm, ← ex_add, add_halves, hn, ex_intCast, one_mul]
  · simp only [a, Pi.smul_apply, intVecToComplex_apply]
    split_ifs with h
    · simp [h, ex_zero, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.leftRightDotProduct, D.leftRightDotProduct, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem theta_pullback_eq_smul_translate (D : ActionCompatibilityData Ω χ J Θ) (D' : ActionCompatibilityData Ω χ J' thetaTwo2) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hIndexJ : realSquareMatrix γ * J = J' * realSquareMatrix γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (logDeriv2 Ω (matrixCentralizer m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, thetaTwo2 (hMem8 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (hMem8 γ)ᵀ * hMem8 Ω * hMem8 γ = hMem8 Ω := by rw [← intToComplex_transpose, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (matrixCentralizer m) (fun y => thetaTwo2 (hMem8 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => thetaTwo2 (hMem8 γ *ᵥ y) := fun m =>
    funext fun y => by rw [translate_comp_linear ha, intToComplex_mulVec_cast, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (translate_mem_thetaSpace F (comp_mem_thetaSpace ha (by rw [← ofReal_realMatrix, ← map_mul, ← map_mul, hIndexJ]) D'.holomorphic) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.leftRightDotProduct (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.leftRightDotProduct m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, translate_comp F, translate_comp F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.leftRightDotProduct, one_mul]
    rw [mul_comm (χ m), hx, ← ex_add, ← neg_one_smul ℂ x, form_smul_left, form_smul_right]
    congr 2; linear_combination (1 / 2) * F.mul_eq_smul_one_of_reverse x (matrixCentralizer m)
  have e := congrArg (L Ω x) hc
  rw [translate_comp F, add_neg_cancel, translate_zero4, ← neg_one_smul ℂ x, form_smul_right, F.self, mul_zero, zero_div, ex_zero, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (inverse_of_form_preserving F ha).2, -mul_neg] using congrFun e ((-(hMem8 Ω * (hMem8 γ)ᵀ * hMem8 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem AffineTransportCondition.pull {ρ' : Type} [Fintype ρ'] (l : AffineTransportCondition Ω σ Θ thetaTwo2 u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    AffineTransportCondition Ω σ Θ thetaTwo2 u κ (v * intToComplex3 μ) (v' * intToComplex3 μ) ((intToComplex3 μ)ᵀ * s * intToComplex3 μ) ((intToComplex3 μ)ᵀ * s' * intToComplex3 μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((intToComplex3 μ)ᵀ * X * intToComplex3 μ) *ᵥ m = (intToComplex3 μ *ᵥ m) ⬝ᵥ X *ᵥ intToComplex3 μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [intToComplex_mul, castMatrix_transpose, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (smul_mulVec_mem_lattice2 μ hm)

def column {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def singleColumn {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def blockDiag {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def scale2 {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (column y j)
omit [DecidableEq ι] in
theorem column_blockDiag_mulVec {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : column (blockDiag ρ X *ᵥ y) j = X *ᵥ column y j := by
  ext i; simp [column, blockDiag, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem blockDiag_map2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (blockDiag ρ X).map f = blockDiag ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem intToComplex_blockDiag (X : Matrix ι ι ℤ) : hMem8 (blockDiag ρ X) = blockDiag ρ (hMem8 X) := blockDiag_map2 (Int.castRingHom ℂ) X
theorem intToReal_blockDiag (X : Matrix ι ι ℤ) : realSquareMatrix (blockDiag ρ X) = blockDiag ρ (realSquareMatrix X) := blockDiag_map2 (Int.castRingHom ℝ) X
theorem realToComplex_blockDiag (X : Matrix ι ι ℝ) : local_rules (blockDiag ρ X) = blockDiag ρ (local_rules X) := blockDiag_map2 ofRealHom X
omit [DecidableEq ι] in
theorem blockDiag_mul2 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : blockDiag ρ X * blockDiag ρ Y = blockDiag ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem blockDiag_transpose5 {R : Type} [CommRing R] (X : Matrix ι ι R) : (blockDiag ρ X)ᵀ = blockDiag ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem blockDiag_neg_one {R : Type} [CommRing R] : blockDiag ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem pairing_blockDiag_eq_sum (x y : ι × ρ → ℂ) : logDeriv2 (blockDiag ρ Ω) x y = ∑ j, logDeriv2 Ω (column x j) (column y j) := by
  simp only [logDeriv2, intToComplex_blockDiag, ← column_blockDiag_mulVec]
  simp [dotProduct, Fintype.sum_prod_type_right, column]
theorem ex_sum5 {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem translate_tensorPow (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (blockDiag ρ Ω) x (scale2 ρ f) y = ∏ j, L Ω (column x j) f (column y j) := by
  simp only [translate_apply, Finset.prod_mul_distrib, ← ex_sum5, pairing_blockDiag_eq_sum, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem column_single {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : column (singleColumn j x) j' = if j' = j then x else 0 := by
  ext i; simp only [column, singleColumn]; split_ifs <;> rfl
theorem pairing_single_column (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : logDeriv2 (blockDiag ρ Ω) (singleColumn j x) y = logDeriv2 Ω x (column y j) := by
  rw [pairing_blockDiag_eq_sum, Finset.sum_eq_single j (fun b _ h => by rw [column_single, if_neg h, form_zero_left]) (by simp), column_single, if_pos rfl]
theorem smul_mem_lattice_iff_columns {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ integerLattice4 (ι × ρ) ↔ ∀ j, c • column y j ∈ integerLattice4 ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨column m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem ActionCompatibilityData.pow (D : ActionCompatibilityData Ω χ J Θ) : ActionCompatibilityData (blockDiag ρ Ω) (fun m => ∏ j, χ (column m j)) (blockDiag ρ J) (scale2 ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v hWitness y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [blockDiag_transpose5, D.form.fiberPerm]; exact blockDiagonal_neg _
  · rw [blockDiag_mul2, D.form.sq, blockDiag_neg_one]
  · rw [blockDiag_mul2, D.sq, blockDiag_neg_one]
  · rw [intToReal_blockDiag, blockDiag_transpose5, blockDiag_mul2, blockDiag_mul2, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.leftRightDotProduct, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, IsSeparatelyHolomorphic fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (column y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using isEntire_const 1
      | insert j t h ih =>
        have := (D.holomorphic.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [pairing_blockDiag_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum5, scale2, scale2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.holomorphic.2 (column v j) (by rw [← column_blockDiag_mulVec, ← realToComplex_blockDiag, hWitness]; rfl) _
  · rw [translate_tensorPow, Pi.smul_apply, scale2, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (column m j)) _
  · have hAdditive : ∀ (j : ρ) (x z : ι → ℂ), singleColumn j (x + z) = singleColumn j x + singleColumn j z := fun j x z => by
      ext p; simp only [singleColumn, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), column w j = 0 → ∃ c : ℂ, (fun z => f (singleColumn j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, column (singleColumn j z + w) j = z := fun z => by
        ext i; simpa [column, singleColumn] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨singleColumn j, hAdditive j⟩, fun c x => by ext p; simp [singleColumn]⟩ w, fun v hWitness z => ?_⟩
        fun m => translate_eq_smul_iff.2 fun z => ?_
      · have := hf.2 (singleColumn j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : column (local_rules (blockDiag ρ J) *ᵥ singleColumn j v) j' = I • column (singleColumn j v) j') i
          rw [realToComplex_blockDiag, column_blockDiag_mulVec, column_single]; split_ifs <;> simp [hWitness]) (singleColumn j z + w)
        rwa [pairing_single_column, e, add_right_comm, ← hAdditive] at this
      · have := translate_eq_smul_iff.1 (hl (singleColumn j m)) (singleColumn j z + w)
        rwa [show matrixCentralizer (singleColumn j m) = singleColumn j (matrixCentralizer m) by ext p; simp [singleColumn, intVecToComplex_apply], pairing_single_column, e, add_right_comm, ← hAdditive,
          Finset.prod_eq_single j (fun b _ h => by rw [column_single, if_neg h, D.char_zero_eq_one]) (by simp), column_single, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (column y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [column])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (column y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [singleColumn, column, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [singleColumn, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [scale2] using h2 y Finset.univ
theorem sameValueAt_blockDiag {N : ℕ} {X Y : Matrix ι ι ℤ} (h : sameValueAt N X Y) : sameValueAt N (blockDiag ρ X) (blockDiag ρ Y) :=
  congr_iff_limMatrix_eq.2 (by rw [zmodCast_eq, zmodCast_eq, blockDiag_map2, blockDiag_map2, congruent_iff_map_eq.1 h])
theorem Val.pow (h : Val σ Θ thetaTwo2 u κ) : Val σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) (fun N => blockDiag ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [scale2, map_prod, h.2 N K a b _ (smul_mem_lattice_iff_columns.1 hy _), Finset.prod_mul_distrib, intToComplex_blockDiag, column_blockDiag_mulVec, Finset.prod_const,
      Finset.card_univ]⟩
theorem GaloisThetaTransport.pow (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) : GaloisThetaTransport (blockDiag ρ Ω) σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) fun N => blockDiag ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => sameValueAt_blockDiag (h.action_entry_compatible N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [blockDiag_transpose5, blockDiag_mul2, blockDiag_mul2, show k • blockDiag ρ Ω = blockDiag ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact sameValueAt_blockDiag a.2
theorem transport_blockDiag {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, GaloisTransportAt Ω σ Θ thetaTwo2 u N (column y j) (column y' j) (c j)) :
    GaloisTransportAt (blockDiag ρ Ω) σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) (fun N => blockDiag ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [translate_tensorPow, map_prod, h _ _ (smul_mem_lattice_iff_columns.1 hx _), Finset.prod_mul_distrib, intToComplex_blockDiag, column_blockDiag_mulVec]
theorem GaloisThetaSystem3.tensor_pow (S : GaloisThetaSystem3 Ω σ Θ thetaTwo2 u κ) : TransportUniqueness (blockDiag ρ Ω) σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) fun N => blockDiag ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.exists_nonvanishing N (y := column y j) fun i => hy (i, j)
  have col : ∀ {p a}, GaloisTransportAt (blockDiag ρ Ω) σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) (fun N => blockDiag ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (column y j) (column p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (hMem8 (u (2 * (2 * N) ^ 2)) *ᵥ x l) thetaTwo2 (column p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (column y l)), fun z hz => ?_⟩
    have e : ∀ l, column (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (smul_mem_lattice_iff_columns.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [translate_tensorPow, map_prod, intToComplex_blockDiag, column_blockDiag_mulVec, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have hProdUpdate : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hProdUpdate fun l w => σ (L Ω w Θ (column y l)), hProdUpdate fun l w => L Ω (hMem8 (u (2 * (2 * N) ^ 2)) *ᵥ w) thetaTwo2 (column p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.exists_lattice_shift_of_bounded_entries hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have hWitness : (fun r : ι × ρ => w r.2 r.1) ∈ integerLattice4 (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact smul_mem_lattice_iff_columns.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, hWitness, rfl, (h2.const (h1.shift D'.pow hWitness) ⟨fun r => x r.2 r.1, smul_mem_lattice_iff_columns.2 hx, by
    rw [translate_tensorPow]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def vectorize {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def traceScalar {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem AffineTransportCondition.pow (l : AffineTransportCondition Ω σ Θ thetaTwo2 u κ v v' s s' B C) : AffineTransportCondition (blockDiag ρ Ω) σ (scale2 ρ Θ) (scale2 ρ thetaTwo2) (fun N => blockDiag ρ (u N))
    (κ ^ Fintype.card ρ) (vectorize v) (vectorize v') (traceScalar s) (traceScalar s') (fun K => vectorize (B K)) fun K => traceScalar (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, column (vectorize X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [column, vectorize, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ traceScalar X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [traceScalar, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have hTraceSub : traceScalar s' - intToComplex3 (traceScalar (C K)) = traceScalar (s' - intToComplex3 (C K)) := by ext; simp [traceScalar, intToComplex3, trace]
  obtain ⟨n, hn⟩ := hm
  convert transport_blockDiag (y := vectorize v *ᵥ m) (y' := vectorize (v' - intToComplex3 (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [intVecToComplex_apply, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [hTraceSub, e2, e2, pairing_blockDiag_eq_sum, show intToComplex3 (vectorize (B K)) = vectorize (intToComplex3 (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← ex_sum5, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end Siegel2.GaloisActionOnDomainPoints
