/- Reading edition
Equips real coordinate vectors with the Lie bracket from structure constants, relates
Engel subalgebra dimension to trailing degree of the adjoint characteristic polynomial,
and studies generic characteristic polynomial coefficients as rational polynomials.
-/

import Mathlib
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false

namespace PureShimura2.GeometricPointStabilizers
open Matrix Module

def RealLieAlgebra {n : ℕ} (_ : LieLattice2 n) : Type := Fin n → ℝ

section
variable {n : ℕ} (L : LieLattice2 n)

instance : AddCommGroup (RealLieAlgebra L) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
instance : Module ℝ (RealLieAlgebra L) := inferInstanceAs (Module ℝ (Fin n → ℝ))
instance : Module.Finite ℝ (RealLieAlgebra L) := inferInstanceAs (Module.Finite ℝ (Fin n → ℝ))
instance : LieRing (RealLieAlgebra L) where
  bracket u v := (ad L ℝ u *ᵥ v : Fin n → ℝ)
  add_lie u v w := (congrArg (· *ᵥ (w : Fin n → ℝ)) (PureShimura2.L.ad_add (L := L) (R := ℝ) u v)).trans
    (Matrix.add_mulVec _ _ _)
  lie_add u v w := Matrix.mulVec_add _ _ _
  lie_self u := PureShimura2.L.ad_mulVec_self (L := L) (R := ℝ) u
  leibniz_lie u v w := PureShimura2.L.base_scale_input (L := L) u v w
instance : LieAlgebra ℝ (RealLieAlgebra L) where
  lie_smul c u v := Matrix.mulVec_smul _ _ _

theorem bracket_eq_ad_mulVec2 (u v : RealLieAlgebra L) : ⁅u, v⁆ = (ad L ℝ u *ᵥ v : Fin n → ℝ) := rfl

theorem ad_pow_apply (u v : RealLieAlgebra L) (k : ℕ) :
    ((LieAlgebra.ad ℝ (RealLieAlgebra L) u) ^ k) v = ((ad L ℝ u) ^ k *ᵥ v : Fin n → ℝ) := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact (Matrix.one_mulVec _).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show ad L ℝ u *ᵥ (ad L ℝ u ^ k *ᵥ v) = _
    rw [pow_succ']
    exact Matrix.mulVec_mulVec _ _ _

theorem lieAd_eq_toLin (u : RealLieAlgebra L) :
    (LieAlgebra.ad ℝ (RealLieAlgebra L) u : Module.End ℝ (RealLieAlgebra L)) = Matrix.toLin' (ad L ℝ u) := by
  ext v
  rfl

theorem finrank_engel_eq_trailingDegree (u : RealLieAlgebra L) :
    finrank ℝ (LieSubalgebra.engel ℝ u) = (ad L ℝ u).charpoly.natTrailingDegree := by
  calc finrank ℝ (LieSubalgebra.engel ℝ u)
      = finrank ℝ ((LieAlgebra.ad ℝ (RealLieAlgebra L) u).maxGenEigenspace 0) := rfl
    _ = (LieAlgebra.ad ℝ (RealLieAlgebra L) u).charpoly.natTrailingDegree :=
        LinearMap.finrank_maxGenEigenspace_zero_eq _
    _ = (Matrix.toLin' (ad L ℝ u)).charpoly.natTrailingDegree :=
        congrArg (fun f => LinearMap.charpoly f |>.natTrailingDegree) (lieAd_eq_toLin L u)
    _ = (ad L ℝ u).charpoly.natTrailingDegree := congrArg Polynomial.natTrailingDegree (Matrix.charpoly_toLin' _)

theorem odd_pow_of_cube_eq_neg {A : SquareMatrix n ℝ} (h : A ^ 3 = -A) (m : ℕ) : A ^ (2 * m + 1) = (-1 : ℝ) ^ m • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, ih, smul_mul_assoc, (pow_succ' A 2).symm, h, pow_succ]
    simp [smul_neg, neg_smul, mul_comm]

theorem mulVec_zero_of_pow_mulVec_zero {A : SquareMatrix n ℝ} (h : A ^ 3 = -A) {v : Vec2 n ℝ} {k : ℕ} (hk : A ^ k *ᵥ v = 0) : A *ᵥ v = 0 := by
  have e : A ^ (2 * k + 1) *ᵥ v = 0 := by
    rw [show 2 * k + 1 = (k + 1) + k by ring, pow_add, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
  rw [odd_pow_of_cube_eq_neg h, Matrix.smul_mulVec] at e
  exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ (by norm_num))

theorem ad_mulVec_zero_of_regular (t x : Vec2 n ℝ) (htx : ad L ℝ t *ᵥ x = 0) (hx : ad L ℝ x ^ 3 = -ad L ℝ x)
    (hMinTrailing : ∀ a b : ℝ, (ad L ℝ t).charpoly.natTrailingDegree ≤ (ad L ℝ (a • t + b • x)).charpoly.natTrailingDegree)
    (v : Vec2 n ℝ) (hWitness : ad L ℝ t *ᵥ v = 0) : ad L ℝ x *ᵥ v = 0 := by
  let t' : RealLieAlgebra L := t
  let x' : RealLieAlgebra L := x
  have hxt : ⁅x', t'⁆ = 0 := by rw [← lie_skew]; show -(ad L ℝ t *ᵥ x) = 0; rw [htx, neg_zero]
  have hBracketZero : ⁅t', x'⁆ = 0 := htx
  let U : LieSubalgebra ℝ (RealLieAlgebra L) :=
    { (Submodule.span ℝ {t', x'} : Submodule ℝ (RealLieAlgebra L)) with
      lie_mem' := by
        intro u w hu hw
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hw
        have : ⁅a • t' + b • x', c • t' + d • x'⁆ = 0 := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxt, hBracketZero, smul_zero, add_zero]
        rw [this]
        exact Submodule.zero_mem _ }
  have mU : ∀ a b : ℝ, a • t' + b • x' ∈ U := fun a b => Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
  have hTMemU : t' ∈ U := by simpa using mU 1 0
  have xU : x' ∈ U := by simpa using mU 0 1
  have hLK : finrank ℝ (RealLieAlgebra L) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact (Cardinal.nat_lt_continuum _).le
  have hle : U ≤ LieSubalgebra.engel ℝ t' := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [LieSubalgebra.mem_engel_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, LieAlgebra.ad_apply]
    simp only [lie_add, lie_smul, lie_self, hBracketZero, smul_zero, add_zero]
  have hbot := LieAlgebra.engel_isBot_of_isMin hLK U ⟨LieSubalgebra.engel ℝ t', t', hTMemU, rfl⟩ hle (by
    rintro ⟨_, y, hy, rfl⟩ hSpanCondition
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    have h1 : LieSubalgebra.engel ℝ (a • t' + b • x') ≤ LieSubalgebra.engel ℝ t' := hSpanCondition
    have h2 : finrank ℝ (LieSubalgebra.engel ℝ t') ≤ finrank ℝ (LieSubalgebra.engel ℝ (a • t' + b • x')) := by
      rw [finrank_engel_eq_trailingDegree, finrank_engel_eq_trailingDegree]
      exact hMinTrailing a b
    have : (LieSubalgebra.engel ℝ (a • t' + b • x')).toSubmodule = (LieSubalgebra.engel ℝ t').toSubmodule :=
      Submodule.eq_of_le_of_finrank_le h1 h2
    show LieSubalgebra.engel ℝ t' ≤ LieSubalgebra.engel ℝ (a • t' + b • x')
    exact ((LieSubalgebra.toSubmodule_inj _ _).1 this).ge)
  have hv' : (show RealLieAlgebra L from v) ∈ LieSubalgebra.engel ℝ t' :=
    (LieSubalgebra.mem_engel_iff ℝ t' _).2 ⟨1, by rw [pow_one]; exact hWitness⟩
  have := hbot ⟨LieSubalgebra.engel ℝ x', x', xU, rfl⟩ hv'
  obtain ⟨k, hk⟩ := (LieSubalgebra.mem_engel_iff ℝ x' _).1 this
  rw [ad_pow_apply] at hk
  exact mulVec_zero_of_pow_mulVec_zero hx hk

end

noncomputable def charpolyCoeffPoly {n : ℕ} (L : LieLattice2 n) (j : ℕ) : MvPolynomial (Fin n) ℚ :=
  (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i)).charpoly.coeff j

theorem ad_map6 {n : ℕ} (L : LieLattice2 n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply]

theorem aeval_charpolyCoeffPoly {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (j : ℕ) (y : Fin n → K) :
    MvPolynomial.aeval y (charpolyCoeffPoly L j) = (ad L K y).charpoly.coeff j := by
  have e := Matrix.charpoly_map (ad L (MvPolynomial (Fin n) ℚ) (fun i => MvPolynomial.X i))
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom
  rw [ad_map6] at e
  have e2 : ((MvPolynomial.aeval y : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom ∘ fun i => MvPolynomial.X i) = y := by
    funext i
    simp
  rw [e2] at e
  rw [e, Polynomial.coeff_map]
  rfl

theorem aeval_eq_zero_on_real_span {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (P : MvPolynomial (Fin n) ℚ)
    (h : ∀ a ∈ V, MvPolynomial.eval a P = 0) (y : Fin n → ℝ)
    (hy : y ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ)))) :
    MvPolynomial.aeval y P = 0 := by
  classical
  let d := Module.finrank ℚ V
  let b := Module.finBasis ℚ V
  let v : Fin d → Fin n → ℚ := fun k => (b k : Fin n → ℚ)
  let Q : MvPolynomial (Fin d) ℚ := MvPolynomial.aeval (fun i => ∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k) P
  have hQ : ∀ (K : Type) [Field K] [CharZero K] (s : Fin d → K),
      MvPolynomial.aeval s Q = MvPolynomial.aeval (fun i => ∑ k, s k * (v k i : K)) P := by
    intro K _ _ s
    simp only [Q]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hf : (fun i => (MvPolynomial.aeval s) (∑ k, MvPolynomial.C (v k i) * MvPolynomial.X k)) =
        fun i => ∑ k, s k * (v k i : K) := by
      funext i
      simp [map_sum, mul_comm]
    rw [hf]
  have hQZero : Q = 0 := by
    apply MvPolynomial.funext
    intro s
    have := hQ ℚ s
    simp only [MvPolynomial.coe_aeval_eq_eval, map_zero] at this ⊢
    rw [show MvPolynomial.eval s Q = MvPolynomial.aeval s Q from rfl, this]
    refine h _ ?_
    have : (fun i => ∑ k, s k * (v k i : ℚ)) = ((∑ k, s k • b k : V) : Fin n → ℚ) := by
      funext i
      simp [v, Finset.sum_apply]
    simp only [Rat.cast_id]
    rw [this]
    exact Submodule.coe_mem _
  have hRealSpanLe : Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (V : Set (Fin n → ℚ))) ≤
      Submodule.span ℝ (Set.range fun k i => (v k i : ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have e := b.sum_repr ⟨a, ha⟩
    have e' : a = ∑ k, (b.repr ⟨a, ha⟩ k) • v k := by
      have := congrArg Subtype.val e
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e']
    have : (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) = ∑ k, ((b.repr ⟨a, ha⟩ k : ℚ) : ℝ) • fun i => (v k i : ℝ) := by
      funext i
      simp [Finset.sum_apply]
    show (fun i => ((∑ k, (b.repr ⟨a, ha⟩ k) • v k) i : ℝ)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hRealSpanLe hy)
  have := hQ ℝ s
  rw [hQZero, map_zero] at this
  rw [← hs]
  have hSumSmulEq : (∑ k, s k • fun i => (v k i : ℝ)) = fun i => ∑ k, s k * (v k i : ℝ) := by
    funext i
    simp [Finset.sum_apply]
  rw [hSumSmulEq]
  exact this.symm

end PureShimura2.GeometricPointStabilizers
