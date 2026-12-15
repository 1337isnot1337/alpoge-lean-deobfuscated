/- Reading edition
Proves that field embeddings preserve projective vanishing orders and jet constraints,
then transports maximizing polynomial pairs through field extensions and projective
coordinate changes.
-/

module
public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity
public import P.PrimeCoordinates.P.ProjectivePairScoreTransformations

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem targetPolynomial_map (l : OnePoint k) (x y : k[X]) :
    targetPolynomial (l.map φ) (x.map φ) (y.map φ) = (targetPolynomial l x y).map φ := by
  cases l <;> simp [targetPolynomial, Polynomial.map_sub]
theorem projectiveVanishingOrder_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (b.map φ) D (q.map φ) = projectiveVanishingOrder b D q := by
  cases b <;> simp [projectiveVanishingOrder, ← eq_rootMultiplicity_map φ.injective]
theorem satisfiesJetConstraints_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : SatisfiesJetConstraints n N b l D x y) :
    SatisfiesJetConstraints n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v hv => ?_⟩
  rw [targetPolynomial_map, projectiveVanishingOrder_map, Polynomial.map_eq_zero]
  exact h.2.2 v hv
theorem finiteVanishingProduct_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    finiteVanishingProduct n N (fun v => (b v).map φ) = (finiteVanishingProduct n N b).map φ := by
  rw [finiteVanishingProduct, finiteVanishingProduct, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem pairScore_le_max_after_baseChange {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaximizingPair (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    pairScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      diagonalPairScore (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    exists_jet_pair_det n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := exists_maximizing_nonneg (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := pairScore_dichotomy (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → diagonalPairScore (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → diagonalPairScore (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = finiteVanishingProduct n N (fun v => (id v).map φ) := by
    rw [finiteVanishingProduct_map, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := pairScore_dichotomy hinj hG (satisfiesJetConstraints_map φ hs) (satisfiesJetConstraints_map φ hs') hd' h'
  have hPairScoreEqOfEq : f' * y.map φ = g' * x.map φ →
      pairScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have hPairScoreLeOfNe : f' * y.map φ ≠ g' * x.map φ →
      pairScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := hPairScoreEqOfEq e' | have := hPairScoreLeOfNe e'
  all_goals omega
theorem pairScore_reindex_equivFin (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    pairScore (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = pairScore a N b l f g := by
  rw [pairScore, pairScore, Equiv.sum_comp N.equivFin.symm fun v : N => localPairScore (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => localPairScore (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem exists_affine_chart_for_finite_field [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem exists_maximizing_pair_in_chart {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaximizingPair (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      pairScore (fun v => 2 * n v) N b (fun v => v.map φ) F G = diagonalPairScore (fun v => 2 * n v) N f g ∧
      (∀ s, projectivePairEval F G (b s) = (projectivePairEval f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        pairScore (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          diagonalPairScore (fun v => 2 * n v) N f g := by
  obtain ⟨hMapPairFirst, hMapPairSecond⟩ := pairScore_map_field φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, hMobiusScore, hlv⟩ :=
    pairScore_mobius_points γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact hMapPairSecond s, fun F' G' hFG => ?_⟩
  · rw [hMobiusScore, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact hMapPairFirst
  obtain ⟨hInvCoprime, hInvMobiusScore, -⟩ := pairScore_mobius_points γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at hInvMobiusScore
  rw [← hInvMobiusScore]
  exact pairScore_le_max_after_baseChange φ h hInvCoprime

end AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
