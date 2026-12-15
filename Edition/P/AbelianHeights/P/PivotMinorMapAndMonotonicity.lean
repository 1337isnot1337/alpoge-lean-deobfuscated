/- Reading edition
Collects monotonicity of bound predicates in the size parameter, shows ring homomorphisms
commute with pivot minors and kernel entries, and relates determinants after dividing
selected rows by a nonzero scalar.
-/

module
public import P.AbelianHeights.P.PivotMinorKernelDefinitions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

open MvPolynomial Matrix ArithmeticCore.V.Vojta

theorem bounded_mono202 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono202 hb he, hz⟩

theorem algOfSize_mono45 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x :=
  exceptional_mono h hg

theorem valuation_bound_mono4 {s s' ρ b : ℕ} {ι α β γ K : Type} [Field K] [CharZero K] {w : ι → K} {θ : α → ι}
    {u : β → ι} {v : γ → ι} (h : wittValuationBound s ρ b w θ u v) (hs : s ≤ s') : wittValuationBound s' ρ b w θ u v :=
  fun p _ hp => h p (lt_of_le_of_lt hs hp)

section Maps
variable {R S Q : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
  (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

theorem map_pivotMinor : (pivotMinor A col σ).map φ = pivotMinor (fun j q => φ (A j q)) col σ := by
  ext i j
  simp [pivotMinor]

theorem map_det_pivotMinor : φ (pivotMinor A col σ).det = (pivotMinor (fun j q => φ (A j q)) col σ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_pivotMinor]

theorem map_kernelRowEntry (i : Fin (g - k)) (j : Fin g) :
    φ (kernelRowEntry A col σ i j) = kernelRowEntry (fun j q => φ (A j q)) col σ i j := by
  unfold kernelRowEntry
  rcases σ.symm j with i' | s
  · simp only [Sum.elim_inl]
    split_ifs
    · exact map_det_pivotMinor φ A col σ
    · exact map_zero φ
  · have h : (pivotMinor (fun j q => φ (A j q)) col σ).adjugate = (pivotMinor A col σ).adjugate.map φ := by
      rw [← map_pivotMinor, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    simp [h, vecMul, dotProduct, map_sum]

end Maps

theorem det_scaled_rows_mul_pow {K : Type} [Field K] {r k g : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) (ν : Fin r → Fin g → K)
    (C : Fin k → Fin g → K) {μ : K} (hμ : μ ≠ 0) :
    (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)).det * μ ^ r =
      (Matrix.of fun a b => Sum.elim ν C a (σ b)).det := by
  have h : (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)) =
      Matrix.diagonal (Sum.elim (fun _ => μ⁻¹) fun _ => 1) * Matrix.of fun a b => Sum.elim ν C a (σ b) := by
    ext a b
    rcases a with i | i <;> simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [h, det_mul, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const_one,
    mul_one]
  rw [one_pow, mul_one, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ, one_pow, one_mul]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction
