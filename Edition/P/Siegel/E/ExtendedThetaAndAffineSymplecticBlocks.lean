/- Reading edition
Builds an extended theta function on a triple index type and block matrices for affine
symplectic maps, characterising when such blocks are symplectic and how Galois transport
descends to the original theta.
-/

import P.Siegel.I.IntegerMatrixCongruencesAndRealness
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev lowWeightIndices (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev BlockMatrix (ι ρ R : Type) := Matrix (lowWeightIndices ι ρ) (lowWeightIndices ι ρ) R
def extendedForm {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : BlockMatrix ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def hInitialBound3 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    BlockMatrix ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev sumElimTriple {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : lowWeightIndices ι ρ → R := Sum.elim x (Sum.elim t n)
def tripleNormLimit (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : lowWeightIndices ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem extendedTheta_triple (x : ι → ℂ) (t m : ρ → ℂ) :
    tripleNormLimit Ω Θ v s (sumElimTriple x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((sumElimTriple x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [tripleNormLimit, this]; rfl
theorem exists_triple_decomp {ι ρ : Type} (y : lowWeightIndices ι ρ → ℂ) : ∃ x t m, y = sumElimTriple x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem triple_smul_mem_lattice_iff {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • sumElimTriple x t (-m) ∈ integerLattice4 (lowWeightIndices ι ρ) ↔ c • x ∈ integerLattice4 ι ∧ c • t ∈ integerLattice4 ρ ∧ c • m ∈ integerLattice4 ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨sumElimTriple a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem blockMatrix_mulVec_triple {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    hInitialBound3 a b q k c *ᵥ sumElimTriple x t (-m) = sumElimTriple (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [hInitialBound3, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem blockMatrix_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (hInitialBound3 a b q k c).map f = hInitialBound3 (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem extendedForm_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (extendedForm ρ a).map f = extendedForm ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [extendedForm, one_apply, apply_ite f]
theorem CoordDual.extended2 (F : CoordDual Ω) : CoordDual (extendedForm ρ Ω) :=
  ⟨by simp [extendedForm, fromBlocks_transpose, F.fiberPerm, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [extendedForm, fromBlocks_multiply, F.sq]⟩
theorem dotProduct_mulVec_eq_pairing (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * hMem8 Ω * a) *ᵥ x = logDeriv2 Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, logDeriv2]
theorem extendedTheta_blockMatrix_mulVec (F : CoordDual Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    tripleNormLimit Ω Θ v s (hInitialBound3 a b (-(bᵀ * hMem8 Ω * a)) k c *ᵥ sumElimTriple x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + logDeriv2 Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [blockMatrix_mulVec_triple, extendedTheta_triple, translate_apply, translate_apply, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← ex_add, ← ex_add, ← ex_add]
  congr 2
  have := F.mul_eq_smul_one_of_reverse (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_mulVec_eq_pairing, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [logDeriv2, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def IsFixedLastRows {R : Type} [CommRing R] (U : BlockMatrix ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem blockMatrix_lastRowsFixed {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : IsFixedLastRows (hInitialBound3 a b q k c) := fun j => by
  ext (i | i | i) <;> simp [hInitialBound3, one_apply, Pi.single_apply, eq_comm]
theorem IsFixedLastRows.mul_vec_eq_of_cm_fixed_torsion {U : BlockMatrix ι ρ ℤ} (h : IsFixedLastRows U) (y : lowWeightIndices ι ρ → ℂ) (j : ρ) : (hMem8 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, intToComplex_apply, h j, Pi.single_apply]
theorem IsFixedLastRows.mul {R : Type} [CommRing R] {U : BlockMatrix ι ρ R} (h : IsFixedLastRows U) (V : BlockMatrix ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem IsFixedLastRows.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : BlockMatrix ι ρ R} (h : IsFixedLastRows U) : IsFixedLastRows (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem extendedTheta_periodic (D : ActionCompatibilityData Ω χ J₀ Θ) {N : ℕ} {y w : lowWeightIndices ι ρ → ℂ} (hy : (N : ℂ) • y ∈ integerLattice4 _) (hw : w ∈ integerLattice4 _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : tripleNormLimit Ω Θ v s (y + (2 * N : ℂ) • w) = tripleNormLimit Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := exists_triple_decomp y
  obtain ⟨x', t', m', rfl⟩ := exists_triple_decomp w
  rw [← one_smul ℂ (sumElimTriple _ _ _), triple_smul_mem_lattice_iff, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := triple_smul_mem_lattice_iff.1 hy
  obtain ⟨n, hn⟩ := form_lattice_eq_int 1 c hw.2.1
  have : sumElimTriple x t (-m) + (2 * N : ℂ) • sumElimTriple x' t' (-m') = sumElimTriple (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, extendedTheta_triple, extendedTheta_triple, D.shift_invariant_by_twice_level a hw.1]
  congr 1; refine ex_add_int2 n ?_
  simp only [logDeriv2, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem extendedTheta_eq_of_congruent (D : ActionCompatibilityData Ω χ J₀ Θ) {N K : ℕ} {X Y : BlockMatrix ι ρ ℤ} (hX : IsFixedLastRows X) (hY : IsFixedLastRows Y) (h : sameValueAt K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : lowWeightIndices ι ρ → ℂ} (hy : (N : ℂ) • y ∈ integerLattice4 _) : tripleNormLimit Ω Θ v s (hMem8 X *ᵥ y) = tripleNormLimit Ω Θ v s (hMem8 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.mulVec_shift_two_mul_level hd hy
  rw [e, extendedTheta_periodic D (smul_mulVec_mem_lattice Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.mul_vec_eq_of_cm_fixed_torsion, hY.mul_vec_eq_of_cm_fixed_torsion, left_eq_add] at this
def topRightBlock {ι ρ R : Type} (U : BlockMatrix ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def bottomRightBlock {ι ρ R : Type} (U : BlockMatrix ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem blockMatrix_symplectic_iff {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * extendedForm ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • extendedForm ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, extendedForm, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem block_form_decomposition {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : BlockMatrix ι ρ R} (h : IsFixedLastRows U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * extendedForm ρ O * U = k • extendedForm ρ O) :
    U = hInitialBound3 U.toBlocks₁₁ (topRightBlock U) (-((topRightBlock U)ᵀ * O * U.toBlocks₁₁)) k (bottomRightBlock U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ bottomRightBlock U - (bottomRightBlock U)ᵀ = -((topRightBlock U)ᵀ * O * topRightBlock U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (topRightBlock U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (bottomRightBlock U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, blockMatrix_symplectic_iff] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, e3⟩, -, hBoundAux, hBoundMain⟩ := e
  have hBlockInvMul : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← hBlockInvMul, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at hBoundAux
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right hBoundMain⟩
  rw [hInitialBound3, ← hBoundAux, ← p0, ← eq_neg_of_add_eq_zero_right e3]; exact h1
theorem galois_exp_dotProduct {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ integerLattice4 ρ) (ht : (N : ℂ) • t ∈ integerLattice4 ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := form_lattice_eq_int 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [form_smul_left, form_smul_right, logDeriv2, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, galois_exp_zmul h]; congr 1; ring
theorem galois_exponents_inverse_mod {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := galois_exp_zmul h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := intCast_eq_of_exp_div_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem galois_exponent_of_dvd {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert galois_exp_zmul h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem congruent_iff_map_eq {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    MatrixModEq N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [MatrixModEq, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem zmodCast_eq (N : ℕ) (X : Matrix ι ι ℤ) : rho2 N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem map_neg_transpose_mul {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def integralSymplecticBlock (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : BlockMatrix ι ρ ℤ := hInitialBound3 a b (-(bᵀ * Ω * a)) k c
theorem castMatrix_intBlock (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    hMem8 (integralSymplecticBlock Ω a b k c) = hInitialBound3 (hMem8 a) (intToComplex3 b) (-((intToComplex3 b)ᵀ * hMem8 Ω * hMem8 a)) k (intToComplex3 c) :=
  (blockMatrix_map (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [map_neg_transpose_mul]; rfl)
theorem galois_extendedTheta_iff (F : CoordDual Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ integerLattice4 ρ)
    (ht : (N : ℂ) • t ∈ integerLattice4 ρ) : σ (tripleNormLimit Ω Θ v s (sumElimTriple x t (-m))) = κ * tripleNormLimit Ω thetaTwo2 v' s' (hMem8 (integralSymplecticBlock Ω a b k c) *ᵥ sumElimTriple x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - intToComplex3 c) *ᵥ m + logDeriv2 Ω (intToComplex3 b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (hMem8 a *ᵥ x) thetaTwo2 ((v' - intToComplex3 b) *ᵥ m) := by
  rw [castMatrix_intBlock, extendedTheta_blockMatrix_mulVec F, extendedTheta_triple, dotProduct_add, add_div, ex_add, map_mul, map_mul, galois_exp_dotProduct hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (ex_ne_zero _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (ex_ne_zero _)), mul_assoc κ, mul_comm (ex _)]

structure AffineThetaData (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → BlockMatrix ι ρ ℤ) : Prop where
  am : GaloisThetaTransport (extendedForm ρ Ω) σ (tripleNormLimit Ω Θ v s) (tripleNormLimit Ω thetaTwo2 v' s') U
  row : ∀ N, IsFixedLastRows (U N)
variable {U : ℕ → BlockMatrix ι ρ ℤ}
theorem AffineThetaData.block_form_decomposition (M : AffineThetaData Ω σ Θ thetaTwo2 v v' s s' U) (F : CoordDual Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    sameValueAt K (U K) (integralSymplecticBlock Ω (U K).toBlocks₁₁ (topRightBlock (U K)) k (bottomRightBlock (U K))) ∧ sameValueAt K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    MatrixModEq K (bottomRightBlock (U K) - (bottomRightBlock (U K))ᵀ) (-((topRightBlock (U K))ᵀ * Ω * topRightBlock (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := exists_galois_root_power σ.symm hK
  rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul, zmodCast_eq K (extendedForm _ _), extendedForm_map] at h2
  obtain ⟨a, b, c⟩ := GaloisActionOnDomainPoints.block_form_decomposition (by rw [← zmodCast_eq, ← map_mul, F.sq]; simp) ((M.row K).map _) (galois_exponents_inverse_mod hK h1 h3) h2
  refine ⟨k, h1, congr_iff_limMatrix_eq.2 ?_, congr_iff_limMatrix_eq.2 ?_, congruent_iff_map_eq.2 ?_⟩
  · rw [integralSymplecticBlock, zmodCast_eq K (hInitialBound3 _ _ _ _ _), blockMatrix_map, map_neg_transpose_mul]; exact a
  · rw [map_mul, map_mul, reduceMod_smul]; exact b
  · rw [map_neg_transpose_mul, Matrix.map_sub _ (map_sub _)]; exact c
theorem AffineThetaData.integralMatrixAction (M : AffineThetaData Ω σ Θ thetaTwo2 v v' s s' U) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (V : Val σ (tripleNormLimit Ω Θ v s) (tripleNormLimit Ω thetaTwo2 v' s') U κ) :
    Val σ Θ thetaTwo2 (fun N => (U N).toBlocks₁₁) κ ∧ GaloisThetaTransport Ω σ Θ thetaTwo2 (fun N => (U N).toBlocks₁₁) ∧
      AffineTransportCondition Ω σ Θ thetaTwo2 (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => topRightBlock (U N)) fun N => bottomRightBlock (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ integerLattice4 ρ := fun c => by simpa using zero_mem (integerLattice4 ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ integerLattice4 ι → (N : ℂ) • m ∈ integerLattice4 ρ → _ := fun N K hK hd x m hx hm =>
    (galois_extendedTheta_iff D'.form hK hd (M.block_form_decomposition D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (triple_smul_mem_lattice_iff.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (extendedTheta_eq_of_congruent D' (M.row K) (blockMatrix_lastRowsFixed _ _ _ _ _) (M.block_form_decomposition D'.form hK).choose_spec.2.1 hd (triple_smul_mem_lattice_iff.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ thetaTwo2 (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [translate_apply, sympForm_intCast, ex_zero] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.action_entry_compatible N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.block_form_decomposition D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.shift_eq_of_congruent_matrices (c _ _ hK hd) dvd_rfl hx]⟩
theorem exists_extended_transport (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → MatrixModEq N (B N) (B N') ∧ MatrixModEq N (C N) (C N'))
    (sk : ∀ N, 0 < N → MatrixModEq N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : AffineTransportCondition Ω σ Θ thetaTwo2 u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, AffineThetaData Ω σ Θ thetaTwo2 v v' s s' fun N => integralSymplecticBlock Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => congr_iff_limMatrix_eq.2 ?_, fun N hN => ⟨k N, h1 N hN, congr_iff_limMatrix_eq.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => blockMatrix_lastRowsFixed _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := intCast_eq_of_exp_div_eq hN ((h1 N hN).symm.trans (galois_exponent_of_dvd a b (h1 N' a)))
    simp only [integralSymplecticBlock, zmodCast_eq, blockMatrix_map, map_neg_transpose_mul, congruent_iff_map_eq.1 (action_entry_compatible N N' a b).1, congruent_iff_map_eq.1 (action_entry_compatible N N' a b).2,
      congruent_iff_map_eq.1 (h.action_entry_compatible N N' a b), eq_intCast, e]
  · have e1 := congr_iff_limMatrix_eq.1 (h2 N hN)
    have e2 := congruent_iff_map_eq.1 (sk N hN)
    have e3 : (rho2 N Ω)ᵀ = -rho2 N Ω := by rw [← reduceMod_transpose, D'.form.fiberPerm, map_neg]
    rw [map_neg_transpose_mul, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at e1 ⊢
    simp only [zmodCast_eq] at e1 e3
    simp only [integralSymplecticBlock, zmodCast_eq, blockMatrix_map, extendedForm_map, map_neg_transpose_mul, eq_intCast]
    rw [hInitialBound3, blockMatrix_symplectic_iff]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 e3 ⊢
    simp [e1, e2, e3, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := exists_triple_decomp y
    obtain ⟨a, b, c⟩ := triple_smul_mem_lattice_iff.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (galois_extendedTheta_iff D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem AffineThetaData.inv2 (M : AffineThetaData Ω σ Θ thetaTwo2 v v' s s' U) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2) :
    ∃ W, AffineThetaData Ω σ.symm thetaTwo2 Θ v' v s' s W ∧ ∀ N, 0 < N → rho2 N (W N) * rho2 N (U N) = 1 ∧ rho2 N (U N) * rho2 N (W N) = 1 := by
  have F := D'.form.extended2 (ρ := ρ)
  have : ∀ N, ∃ w, IsFixedLastRows w ∧ (0 < N → rho2 N (U N) * rho2 N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := exists_galois_root_power σ.symm hN
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at hu
    have h1 : rho2 N (U N) * rho2 N ((-k') • (extendedForm ρ Ω * ((U N)ᵀ * extendedForm ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [reduceMod_smul, map_mul, map_mul, reduceMod_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [galois_exponents_inverse_mod hN hk hk'])
    generalize (-k') • (extendedForm ρ Ω * ((U N)ᵀ * extendedForm ρ Ω)) = w at h1
    refine ⟨Matrix.of (sumElimTriple (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (rho2 N w) i, ← zmodCast_eq, h1]; simp [reduceMod_apply, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → sameValueAt N (U N * w N) 1 := fun N hN => congr_iff_limMatrix_eq.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, hKappaSpec⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := congr_iff_limMatrix_eq.1 ((cg N' hN').of_dvd3 hd)
    rw [map_mul, map_one, ← congr_iff_limMatrix_eq.1 (M.am.action_entry_compatible N N' hN' hd)] at h2
    rw [congr_iff_limMatrix_eq, ← mul_one (rho2 N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := exists_galois_root_power σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at hu ⊢
    calc _ = (k' : ZMod N) • ((rho2 N (w N))ᵀ * ((k : ZMod N) • rho2 N (extendedForm ρ Ω)) * rho2 N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, galois_exponents_inverse_mod hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((rho2 N (U N) * rho2 N (w N))ᵀ * rho2 N (extendedForm ρ Ω) * (rho2 N (U N) * rho2 N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := hKappaSpec N N' hN' hd _ (smul_mulVec_mem_lattice (w N') hy)
    rw [mulVec_mulVec, ← map_mul, extendedTheta_eq_of_congruent D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem extendedTheta_affine_change (F : CoordDual Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * hMem8 Ω * γ = hMem8 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : lowWeightIndices ι ρ → ℂ) : tripleNormLimit Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * hMem8 Ω * b - bᵀ * hMem8 Ω * (γ * v))))
      (hInitialBound3 γ b (-(bᵀ * hMem8 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * hMem8 Ω * b)) *ᵥ y) = tripleNormLimit Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := exists_triple_decomp y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * hMem8 Ω * q) *ᵥ m = logDeriv2 Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, logDeriv2]
  rw [extendedTheta_blockMatrix_mulVec F, extendedTheta_triple, translate_comp_linear hγ, add_sub_cancel_right, mulVec_mulVec, ← ex_add]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, form_add_right, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.mul_eq_smul_one_of_reverse (b *ᵥ m) ((γ * v) *ᵥ m)

end Siegel2.GaloisActionOnDomainPoints
