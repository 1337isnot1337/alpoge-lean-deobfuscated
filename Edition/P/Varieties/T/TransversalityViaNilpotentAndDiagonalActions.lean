/- Reading edition
Shows nilpotent and diagonal infinitesimal actions annihilating a form must vanish under
characteristic bounds, and combines these with Jordan decomposition to produce an
invertible transversality matrix with explicit size bounds.
-/

import P.Varieties.P.PolynomialValuationAndUnipotentLift
import P.Varieties.T.TorusActionLevelBounds
import P.Varieties.N.NonvanishingJacobianMinorSelection

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.Estimates28
open MvPolynomial IsLocalRing SmoothHypersurfaces2
variable {s N d : ℕ} {k : Type} [Field k]
theorem nilpotent_stabilizer_eq_zero [IsAlgClosed k] (hAction12 : ActionLaws) (F : MultiForm s N k) (Y : Matrix (Fin N) (Fin N) k) (hm : ∀ m : ℕ, m < N + N * ((s + 1) * d) → (m : k) + 1 ≠ 0)
    (hF : IsMultihomogeneous d F) (hT : StabilizerIntegral F) (hY : IsNilpotent Y) (hact : matrixAction2 Y F = 0) : Y = 0 := by
  obtain ⟨K, _, _, O, u, _, hO, hu⟩ := ExpPoly2.exists_valuationSubring_perfect_not_mem k
  obtain ⟨g, hgSpec2, h0, hD, h1⟩ := ExpPoly2.exists_polynomial_solution_of_nilpotent Y hY fun m h => hm m (by omega)
  let c : k →+* Polynomial k := Polynomial.C
  let φ : Polynomial k →+* K := (Polynomial.aeval u : Polynomial k →ₐ[k] K).toRingHom
  let D : Derivation k (Polynomial k) (Polynomial k) := Polynomial.derivative'
  have hφ : map φ (map c F) = map (algebraMap k K) F := by
    rw [map_map]
    congr 2
    ext a
    simp [φ, c]
  obtain ⟨hMinWeight, -, -, -, -, hMinAux, -⟩ := hAction12 s N k F
  obtain ⟨-, -, -, -, -, a2, -, a3, -, hMapMin⟩ := hAction12 s N (Polynomial k) (map c F)
  obtain ⟨-, -, -, e1, -, -, -, -, e2, -⟩ := hAction12 s N K (map (algebraMap k K) F)
  have hz : ∀ h : Matrix (Fin N) (Fin N) (Polynomial k), linearSubst4 h (0 : MultiForm s N (Polynomial k)) = 0 := fun h => map_zero _
  have hDMapZero : derivCoeffs2 D (map c F) = 0 := by
    ext1 α
    rw [(hMapMin k D).1, coeff_map]
    exact Polynomial.derivative_C
  have hd : derivCoeffs2 D (linearSubst4 g.val (map c F)) = 0 := by
    rw [(hMapMin k D).2.2.2 g, hDMapZero, hz, zero_add, a3, hD, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv,
      mul_one, ← (hMinAux _ c).2.1, hact, map_zero, hz]
  have hB : ∀ α, ((linearSubst4 g.val (map c F)).coeff α).natDegree ≤ N * ((s + 1) * d) := by
    intro α
    rw [← ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu]
    have h2 := e2 O.toSubring (u⁻¹ ^ N • g.val.map φ) (fun β => by
      rw [coeff_map]
      exact hO _) (fun i j => (ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu _ _).2 (hgSpec2 i j)) α
    rw [(e1 d ((hMinAux K (algebraMap k K)).2.2.2.2 d hF)).2.1, coeff_C_mul, ← pow_mul, ← hφ, ← (a2 K φ).1, coeff_map] at h2
    exact h2
  have hP : linearSubst4 g.val (map c F) = map c F := by
    have h3 : map (Polynomial.constantCoeff : Polynomial k →+* k) (map c F) = F := by
      ext α
      simp [coeff_map, c]
    have h2 := (a2 k Polynomial.constantCoeff).1 g.val
    rw [h0, h3, hMinWeight] at h2
    ext1 α
    have h4 : Polynomial.derivative ((linearSubst4 g.val (map c F)).coeff α) = 0 := by
      have h5 := ((hAction12 s N (Polynomial k) (linearSubst4 g.val (map c F))).2.2.2.2.2.2.2.2.2 k D).1 α
      rw [hd] at h5
      exact h5.symm
    have hCoeffEq : ((linearSubst4 g.val (map c F)).coeff α).coeff 0 = F.coeff α := by
      rw [← Polynomial.constantCoeff_apply, ← coeff_map, h2]
    rw [ExpPoly2.const (fun m h => hm m (by omega)) (hB α) h4, hCoeffEq, coeff_map]
  have hg := hT K O (Units.map (φ.mapMatrix : Matrix (Fin N) (Fin N) (Polynomial k) →+* _).toMonoidHom g) hO (by
    have h2 := (a2 K φ).1 g.val
    rw [hP, hφ] at h2
    exact h2.symm)
  ext i j
  have h2 : (g.val i j).natDegree ≤ 0 := by
    rw [← ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu, pow_zero, one_mul]
    exact hg i j
  rw [← h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

open Matrix in
theorem kernel_trivial_or_exists_denominator {T : Type} [Fintype T] (w : Matrix T (Fin N) ℤ) {B : ℕ} (hB : ∀ a i, |w a i| ≤ B) : (∃ μ ≠ 0, w *ᵥ μ = 0) ∨ ∃ q : ℕ, 0 < q ∧ q ≤ N.factorial * B ^ N ∧
    ∀ (k : Type) [Field k] (y : Fin N → k), (q : k) ≠ 0 → w.map (Int.castRingHom k) *ᵥ y = 0 → y = 0 := by
  obtain ⟨q, q0, h⟩ := LocalShift.kernel_trivial_or_exists_denominator w
  refine h.imp_right fun h => ?_
  obtain ⟨I, n⟩ := JacobianMinors.exists_det_ne_zero_of_injective2 (fun a i => (w a i : ℚ)) fun y e => h ℚ y (Nat.cast_ne_zero.2 q0.ne') (funext e)
  have e : ∀ (k : Type) [Field k], (((w.submatrix I id).det : ℤ) : k) = ((w.submatrix I id).map (Int.castRingHom k)).det := fun k _ => (Int.castRingHom k).map_det _
  refine ⟨(w.submatrix I id).det.natAbs, Int.natAbs_pos.2 fun z => n ((e ℚ).symm.trans (by rw [z, Int.cast_zero])), ?_, fun k _ y q z =>
    eq_zero_of_mulVec_eq_zero (M := (w.submatrix I id).map (Int.castRingHom k)) (fun z => q ?_) (funext fun i => congrFun z (I i))⟩
  · have := det_le (A := w.submatrix I id) (abv := AbsoluteValue.abs) fun i j => hB (I i) j
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · rw [← e] at z
    rw [Nat.cast_natAbs]
    rcases abs_choice (w.submatrix I id).det with a | a
    · rw [a, z]
    · rw [a, Int.cast_neg, z, neg_zero]
open Matrix LocalShift in
theorem tor [IsAlgClosed k] (F : MultiForm s N k) (y : Fin N → k) (n : ∀ m : ℕ, 0 < m → m ≤ N.factorial * ((s + 1) * d) ^ N → (m : k) ≠ 0) (m : IsMultihomogeneous d F) (hNondeg39 : StabilizerIntegral F)
    (z : matrixAction2 (diagonal y) F = 0) : y = 0 := by
  rcases kernel_trivial_or_exists_denominator (Matrix.of fun (α : F.support) i => ∑ l, (α.1 (l, i) : ℤ)) (B := (s + 1) * d) (fun α i => by
    rw [Matrix.of_apply, ← Nat.cast_sum, Nat.abs_cast, Nat.cast_le]
    exact (Finset.sum_le_card_nsmul _ _ d fun l _ => (Finset.single_le_sum (f := fun i => α.1 (l, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      ((Finset.mem_filter.1 (m α.2)).2 l)).trans_eq (by simp)) with ⟨μ, hMuNe9, e⟩ | ⟨q, q0, ql, h⟩
  · obtain ⟨K, _, _, O, t, _, hOSpec, t0, t1⟩ := exists_perfect_residue_extension k
    have le : ∀ t : K, t ≠ 0 → ∀ i, O.valuation t ^ μ i ≤ 1 := fun t t0 i => by
      have w := hNondeg39 K O (GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => t ^ μ i) (by
        rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ t0)) hOSpec (sub2 _ _ fun α hα => by
          have a : ∑ i, (∑ l, (α (l, i) : ℤ)) * μ i = 0 := congrFun e ⟨α, support_map_subset _ _ hα⟩
          simp only [← zpow_natCast, ← _root_.zpow_mul]
          rw [prod_zpow_eq_zpow_sum4 t0, Fintype.sum_prod_type_right, ← zpow_zero t, ← a]
          simp only [← Finset.mul_sum, mul_comm]) i i
      rw [← map_zpow₀, O.valuation_le_one_iff]
      exact (congrArg (· ∈ O) (diagonal_apply_eq (fun i => t ^ μ i) i)).mp w
    refine (hMuNe9 (funext fun i => ?_)).elim
    have p := O.valuation.pos_iff.2 t0
    have a := le t⁻¹ (inv_ne_zero t0) i
    rw [map_inv₀, _root_.inv_zpow, inv_le_one₀ (zpow_pos p _)] at a
    exact (zpow_eq_one_iff_right₀ p.le t1).1 ((le t t0 i).antisymm a)
  · refine h k y (n q q0 ql) (funext fun α => ?_)
    have a := act2 F y α
    rw [z] at a
    simpa [mulVec, dotProduct] using (mul_eq_zero.1 a.symm).resolve_right (mem_support_iff.1 α.2)
theorem exists_det_ne_zero_of_model (hBasicLaws : FormLaws) (fl : GoodModelLaws) (sf : GoodModelRigidity) (hj : StabilizerJordanDecomposition) {n a b : ℕ} (F : MultiForm s N k)
    (hq : ∀ m : ℕ, 0 < m → m ≤ N + N * ((s + 1) * d) + N.factorial * ((s + 1) * d) ^ N → (m : k) ≠ 0) (ha : 0 < a) (hd : 0 < d) (hF : IsMultihomogeneous d F) (h0 : F ≠ 0)
    (hM : importedIsModel n d a b (defectIdeal d F)) : ∃ I, (jacobianCoeffMatrix I F).det ≠ 0 := by
  let E := AlgebraicClosure k
  have hE : ∀ m : ℕ, 0 < m → m ≤ N + N * ((s + 1) * d) + N.factorial * ((s + 1) * d) ^ N → (m : E) ≠ 0 := fun m p l => by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 (hq m p l)
  have mm := (hBasicLaws.linearSubst4 s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : IsMultihomogeneous d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : HasGoodModelAt n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : HasGoodModelAt n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, matrixAction2 Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, hgSpec, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : IsMultihomogeneous d (linearSubst4 g.val (map (algebraMap k E) F)) := ((hBasicLaws.linearSubst4 s N E _).2.2.2.1 d hF').1 g.val
    have hFlagOne := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at hFlagOne
    have hT : StabilizerIntegral (linearSubst4 g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((hBasicLaws.linearSubst4 s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have hFlagSpec := ((fl s N n d a b E ⊤ _ hG).2.2 hFlagOne).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have hFlagK := ((fl s N n d a b K O _ hK).2.2 hFlagSpec).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK hFlagSpec ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact hFlagK
    rw [nilpotent_stabilizer_eq_zero hBasicLaws.linearSubst4 _ Z (fun m h => Nat.cast_succ (R := E) m ▸ hE _ m.succ_pos (by omega)) hG hT hgSpec h2, tor _ y (fun m p h => hE m p (by omega)) hG hT h1]
    simp
  refine JacobianMinors.exists_det_ne_zero_of_injective2 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : matrixAction2 (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((hBasicLaws.linearSubst4 s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

theorem discriminant_estimates_le_bound {σ : ℕ} (h : s + N + d ≤ σ) (hd : 0 < d) : N + N * ((s + 1) * d) + N.factorial * ((s + 1) * d) ^ N ≤ σ + σ * (σ * σ) + σ.factorial * (σ * σ) ^ σ := by
  have a : (s + 1) * d ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
  have b : N ≤ σ := by omega
  exact add_le_add (add_le_add b (Nat.mul_le_mul b a)) (Nat.mul_le_mul (Nat.factorial_le b)
    ((Nat.pow_le_pow_left a N).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) b)))
end ProjectiveVarieties2.E.Estimates28
