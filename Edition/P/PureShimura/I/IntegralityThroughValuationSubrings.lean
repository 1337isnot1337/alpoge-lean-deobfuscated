/- Reading edition
Characterizes integrality by membership in all dominating valuation subrings, relates
degree-one extensions to surjectivity, and uses these to show graded ratios are integral
over the coordinate algebra.
-/

import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup Matrix Polynomial
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem degree_one_iff_surjective {χ : κ' →+* κ} : HasSpanningSetOfCard χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem isIntegralElem_iff_forall_valuationSubring {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => AsympMonotone.T.mem_valuation_subring_of_integral3 h O, AsympMonotone.T.isIntegral_of_valuation⟩
theorem hMax2 {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (exists_div_mem_valuationSubring O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (valuation_eq_one_iff6.1 e).2.1 (a.2 i)⟩

theorem isIntegralElem_of_pow_mul_mem (G : TaggedIndex m V p) (R : LevelFunction r) (cp : m.MonomialRadical V) {j : ℕ} {b : κ} (d : iteratedPderiv4 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, monomial_mem3 G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (isIntegralElem_iff_forall_valuationSubring r).2 fun O o => by
  obtain ⟨l, relativeMass, l1, hEq54⟩ := hMax2 O (fun i => r (intCastMatrixHom m V i)) (exists_weightedProjectiveTriple_ne_zero R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := exists_unit_coeff G cp (.id κ) _ (fun a _ => o a) hEq54 l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := exists_graded_scaling (O := O.toSubring) (.id κ) _ (fun a _ => o a) hEq54 a
  rw [(weightedRatio_iff_monomial_mul R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, relativeMass] using mul_mem (mem_of_mul_mem_of_valuation_eq_one2 (by rw [map_pow, k, one_pow]) this) (pow_mem (o (intCastMatrixHom m V l)) j)

theorem columnIntegralityAndRationality_of_inputs (hBranch7 : exists_dual_derivation_frame) (hProd5 : GaloisEquivThetaRatios) : ExistsIntegralTransfer := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp hSpec χ g
  have CongruenceApproxOfExp := fun c hc I => hBranch7 T m m V p κ κ r r G G R R can c hc I ⟨_, monomial_mem3 G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := exists_monomial_ne_zero2 G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := exists_monomial_ne_zero2 G' R'
  obtain ⟨D₀, d₀⟩ := CongruenceApproxOfExp c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := hBranch7 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (image_factorization (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (image_factorization (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, jacobian_mem_coordAlgebra G I₀⟩ * (of fun i b => D₀ i (χ (r' (intCastMatrixHom m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, jacobian_mem_coordAlgebra G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, right2 p r c I D → ∀ I', θ * χ (r' ⟨_, jacobian_mem_coordAlgebra G' I'⟩) =
      r ⟨_, jacobian_mem_coordAlgebra G I⟩ * (of fun i b => D i (χ (r' (intCastMatrixHom m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := vanishing_of_lattice_translates d (.id κ) D₀ fun b => χ (r' (intCastMatrixHom m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, jacobian_mem_coordAlgebra G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, jacobian_mem_coordAlgebra G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, vanishing_of_lattice_translates d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have hTheta : iteratedPderiv4 r 0 θ := e₀ ▸ weighted_div (weighted_mul3 (weighted_of_homogeneous (homogeneous_degree_of_index I₀)) (zero_mul T.k ▸ weighted_pow (weighted_det_zero fun i b =>
    weighted_deriv_pred d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (weighted_map_of_control R g (weighted_of_homogeneous (homogeneous_degree_of_index I₁)))
  refine ⟨θ, ?_, hTheta, fun j => isIntegralElem_of_pow_mul_mem G R cp (weighted_mul3 hTheta (g.1 j)) fun c hc I => (hProd5 T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => degree_one_iff_surjective.1 g.2.1 (r (intCastMatrixHom m V (I₀ b)))
    have := vanishing_of_lattice_translates d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := CongruenceApproxOfExp c hc I (valuation_eq_one_iff6.1 u).1
  have hDReg : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, monomial_mem3 G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    mem_of_mul_mem_of_valuation_eq_one2 (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have hDStable : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', hb, hbPrime⟩ := f y a
    have := hDReg i b
    rw [← hbPrime, Derivation.leibniz] at this
    exact mem_of_mul_mem_of_valuation_eq_one2 hb (by simpa using sub_mem this (mul_mem a (hDReg i b')))
  rw [image_factorization G] at u
  obtain ⟨l, relativeMass, l1, hEq54⟩ := hMax2 O (fun i => χ (r' (intCastMatrixHom m' V i))) ((exists_weightedProjectiveTriple_ne_zero R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (valuation_eq_one_of_mul2 (o _) (o _) (valuation_eq_one_of_mul2 (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : iteratedPderiv4 r 0 _ := weighted_div (weighted_of_homogeneous (a := intCastMatrixHom m V (I 0)) (m.hOneLeZ2 _)) (g.1 l)
  generalize r (intCastMatrixHom m V (I 0)) / χ (r' (intCastMatrixHom m' V l)) = t at l1 hEq54 t0
  obtain ⟨-, -, I', -, k⟩ := exists_unit_coeff G' hSpec χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) hEq54 l l1
  refine mem_of_mul_mem_of_valuation_eq_one2 k ?_
  convert mul_mem (mul_mem (hEq54 j) (o ⟨_, jacobian_mem_coordAlgebra G I⟩)) (pow_mem (det_mem3 (A := of fun i b => D i (χ (r' (intCastMatrixHom m' V (I' b))) * t))
    fun i b => hDStable i _ (hEq54 _)) T.k) using 1
  rw [det_deriv_mul_weight_zero d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (intCastMatrixHom m' V j)) * key d I'

end PureShimura2.ModPFrobenius.P
