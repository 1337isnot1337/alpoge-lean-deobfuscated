/- Reading edition
Develops entrywise conjugation, block matrices and conjugation actions, proving Sylvester
equations vanish under positivity and that Lie membership of a structure difference is
equivalent to that of a lower block.
-/

import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.MemSubvarietyIffCoordInSlice
open Matrix Complex Siegel2
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem mem_of_add_self_mem (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem eq_zero_of_add_self (h : x + x = 0) : x = 0 := mem_of_add_self_mem (U := ⊥) h
theorem inj_mem [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem mul_comm_of_mul_eq_two {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem eq_zero_of_pos_def_sylvester {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (hkPosDef : k.PosDef)
    (hbkPosDef : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ hkPosDef.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker hkPosDef).add (h1.transpose.kronecker hbkPosDef)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem sylvester_eq_zero_of_posDef {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := eq_zero_of_pos_def_sylvester h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := eq_zero_of_pos_def_sylvester h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := eq_zero_of_pos_def_sylvester .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact eq_zero_of_add_self (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev GlobalSections2 : MatrixFamily G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : CoordinateFamily G →ₗ[ℂ] MatrixFamily G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (MatrixFamily G ℂ)} (hBracketMem4 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (hCommMem2 : ∀ A ∈ W, GlobalSections2 * A - A * GlobalSections2 ∈ W)
  {a b c d X C : CoordinateFamily G}
include hCommMem2
theorem off_diagonal_blocks_mem (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : CoordinateFamily G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => mem_of_add_self_mem (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using hCommMem2 _ h)
  exact ⟨mem_of_add_self_mem (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    mem_of_add_self_mem (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include hBracketMem4
theorem bracket_lower_mem (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using hBracketMem4 _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := bracket_lower_mem hBracketMem4 hCommMem2 h hX
  have v := add_mem (off_diagonal_blocks_mem hCommMem2 h).1 (off_diagonal_blocks_mem hCommMem2 u).1
  refine mem_of_add_self_mem (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (off_diagonal_blocks_mem hCommMem2 (bracket_lower_mem hBracketMem4 hCommMem2 u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem sub_diag_mem_iff_lower_mem {H : MatrixFamily G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * GlobalSections2)
    (hyPolar : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - GlobalSections2 ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, hE3, hE4⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) hE3 * C - hE4
  have u' := mul_comm_of_mul_eq_two u
  have v' := mul_comm_of_mul_eq_two v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine inj_mem (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => hyPolar y (eq_zero_of_add_self ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (off_diagonal_blocks_mem hCommMem2 (bracket_lower_mem hBracketMem4 hCommMem2 h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (off_diagonal_blocks_mem hCommMem2 h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (eq_zero_of_add_self ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - hE3 - hE3 - hE3 - hE3
  · obtain ⟨Y, hY⟩ : ∃ Y : MatrixFamily G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have hYMem : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have hYAnticomm : Y * GlobalSections2 = -(GlobalSections2 * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (inj_mem (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => eq_zero_of_add_self ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨mem_of_add_self_mem ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (hBracketMem4 _ z _ hYMem))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - GlobalSections2) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (hCommMem2 _ hYMem))
    · show Y * ((H - GlobalSections2) * (1 + Y)) + (H - GlobalSections2) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * hYAnticomm - hYAnticomm * Y
end

abbrev matrixConj {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem conj_conj3 (A : CoordinateFamily G) : matrixConj (matrixConj A) = A := by ext; simp
theorem conj_fromBlocks (a b c d : CoordinateFamily G) : matrixConj (fromBlocks a b c d) = fromBlocks (matrixConj a) (matrixConj b) (matrixConj c) (matrixConj d) := fromBlocks_map _ _ _ _ _
def chartFrame (e T : CoordinateFamily G) : MatrixFamily G ℂ := fromBlocks T (matrixConj T * e + (1 - e)) 1 e
def ev (T : CoordinateFamily G) : MatrixFamily G ℂ →ₗ[ℂ] CoordinateFamily G :=
  ⟨⟨fun A => periodGraphQuotient T * A * periodGraphInclusion T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def conjugationLinearMap (F : MatrixFamily G ℂ) : MatrixFamily G ℂ →ₗ[ℂ] MatrixFamily G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem conjugation_eq_of_intertwines {F A B : MatrixFamily G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : conjugationLinearMap F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem conjugation_mul {F : MatrixFamily G ℂ} (u : IsUnit F.det) (A : MatrixFamily G ℂ) : conjugationLinearMap F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem conjAct_commutator {F : MatrixFamily G ℂ} (u : IsUnit F.det) (A B : MatrixFamily G ℂ) : conjugationLinearMap F (A * B - B * A) = conjugationLinearMap F A * conjugationLinearMap F B - conjugationLinearMap F B * conjugationLinearMap F A :=
  conjugation_eq_of_intertwines u (by simp only [sub_mul, mul_sub, mul_assoc, conjugation_mul u]; simp only [← mul_assoc, conjugation_mul u])
theorem exists_blocks_conjugation_eq {F : MatrixFamily G ℂ} (u : IsUnit F.det) (B : MatrixFamily G ℂ) : ∃ a b c d, conjugationLinearMap F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (conjugation_eq_of_intertwines u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : CoordinateFamily G} (u : IsUnit (chartFrame e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - matrixConj T) * e) * X)
include u rel
omit u in
theorem periodInclusion_mul : periodGraphInclusion T' * (1 + e * X) = chartFrame e T * fromRows (1 : CoordinateFamily G) X := by
  rw [periodGraphInclusion, chartFrame, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem ev_conjAct_fromBlocks (a b c d : CoordinateFamily G) : ev T' (conjugationLinearMap (chartFrame e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - matrixConj T) * e) * (c + d * X - X * (a + b * X)) := by
  change periodGraphQuotient T' * conjugationLinearMap (chartFrame e T) (fromBlocks a b c d) * periodGraphInclusion T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, periodInclusion_mul rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (chartFrame e T), conjugation_mul u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    chartFrame, fromBlocks_mul_fromRows, periodGraphQuotient, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (MatrixFamily G ℂ)} (hBracketMem4 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : MatrixFamily G ℂ}
  (hH : H * chartFrame e T = chartFrame e T * GlobalSections2) (hCommMem2 : ∀ A ∈ W, H * A - A * H ∈ W)
include hBracketMem4 hH hCommMem2
theorem mem_map_eval_iff_exists_lower_block (hX : conjugationLinearMap (chartFrame e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : CoordinateFamily G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, conjugationLinearMap (chartFrame e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - matrixConj T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((ev_conjAct_fromBlocks u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := exists_blocks_conjugation_eq u A
  exact ⟨_, move (W := W.comap (conjugationLinearMap _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conjAct_commutator u A B) (hBracketMem4 _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (conjAct_commutator u _ A) ((conjugation_eq_of_intertwines u hH).symm ▸ hCommMem2 _ p)) hA hX, ev_conjAct_fromBlocks u rel a b c d⟩
theorem ratio_scalar_descends (hIdem4 : e * e = e) (ce : matrixConj e = e) (hGenericMem2 : ∀ A ∈ W, matrixConj A ∈ W) (hIntertwine6 : H' * chartFrame e T' = chartFrame e T' * GlobalSections2)
    (hyPolar : ∀ ζ, ζ * (1 - e * matrixConj X * e * X) + (1 - X * (e * matrixConj X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ conjugationLinearMap (chartFrame e T) (lo G X) ∈ W := by
  have r := congrArg matrixConj rel
  simp only [map_mul, map_sub, map_add, map_one, ce, conj_conj3] at r
  have f : chartFrame e T * fromBlocks 1 (e * matrixConj X * e) X 1 =
      chartFrame e T' * fromBlocks (1 + e * X) 0 0 (1 + e * matrixConj X * e - (1 - e) * matrixConj X * e) := by
    simp only [chartFrame, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - matrixConj T') * hIdem4 * matrixConj X * e + (1 - matrixConj T') * hIdem4 * matrixConj X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -hIdem4 * matrixConj X * e - hIdem4 * matrixConj X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (conjugationLinearMap (chartFrame e T)), GlobalSections2 * A - A * GlobalSections2 ∈ W.comap (conjugationLinearMap (chartFrame e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (conjAct_commutator u _ A) ((conjugation_eq_of_intertwines u hH).symm ▸ hCommMem2 _ p)
  obtain ⟨a, b, c, d, rfl⟩ := exists_blocks_conjugation_eq u H'
  rw [← conjugation_eq_of_intertwines u hH, ← map_sub]
  refine sub_diag_mem_iff_lower_mem (W := W.comap (conjugationLinearMap _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conjAct_commutator u A B) (hBracketMem4 _ p _ q)) n' (i ?_) hyPolar
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← conjugation_mul u, mul_assoc, f, ← mul_assoc, hIntertwine6, ← mul_assoc, f, mul_assoc (chartFrame e T'), mul_assoc (chartFrame e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := exists_blocks_conjugation_eq u (matrixConj (conjugationLinearMap (chartFrame e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * matrixConj X * e) 0 ((1 - e) * matrixConj X * e) := i (by
      have : chartFrame e T * fromBlocks 0 0 0 1 = matrixConj (chartFrame e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [chartFrame, conj_fromBlocks, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, conj_conj3]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * hIdem4, by simp,
          by linear_combination (norm := noncomm_ring) hIdem4⟩
      beta_reduce
      rw [← mul_assoc, ← conjugation_mul u, w, mul_assoc, this, ← mul_assoc, ← map_mul, conjugation_mul u]
      simp only [chartFrame, lo, LinearMap.coe_mk, AddHom.coe_mk, conj_fromBlocks, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, conj_conj3]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (matrixConj T - 1) * hIdem4 * matrixConj X * e, by simp,
        by linear_combination (norm := noncomm_ring) hIdem4 * matrixConj X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (off_diagonal_blocks_mem n' (show conjugationLinearMap _ (fromBlocks p q s t) ∈ W from w.symm ▸ hGenericMem2 _ h)).2
end

end MixedShimura2.MemSubvarietyIffCoordInSlice
