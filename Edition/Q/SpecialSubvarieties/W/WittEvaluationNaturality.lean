/- Reading edition
Shows that evaluating polynomials at Witt vector tuples commutes with algebra maps, that
the matrix action on tuples is functorial, and that evaluation depends only on truncations
covering the variables used.
-/

module
public import Q.SpecialSubvarieties.W.WittVectorFilteredDegreeBounds

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_X (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem ev_map_eq (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem map_ev_wittVariables (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (wittVariables p k i) = z i := by
  ext j
  simp [wittVariables, ev, WittVector.map_coeff]
theorem map_constantLift (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (constantLift p k S c) = constantLift p k S' c := by
  ext j
  simp [constantLift, WittVector.map_coeff]
theorem map_arithmeticAction (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (act2 B z i) =
      act2 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [act2, Matrix.mulVec, dotProduct, map_sum, map_constantLift]
theorem map_oneUnitWitt (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (oneUnitWitt p y) = oneUnitWitt p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [oneUnitWitt, hj, WittVector.map_coeff]
theorem map_chart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chart2 p e i0 y i) = chart2 p e i0 (fun v => φ (y v)) i := by
  simp only [chart2, map_mul, map_pow, WittVector.map_teichmuller, map_oneUnitWitt]
  split_ifs <;> simp [map_oneUnitWitt]
theorem arithmeticAction_comp_apply (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    act2 B' (act2 B z) = act2 (B' * B) z := by
  unfold act2
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem arithmeticAction_one_apply (z : Fin n → WittVector p S) :
    act2 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold act2
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem arithmeticAction_add_apply (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    act2 B (fun i => z i + z' i) = fun i => act2 B z i + act2 B z' i := by
  unfold act2
  exact Matrix.mulVec_add _ z z'
theorem ev_witt_variables (P : MvPolynomial (V n) k) : ev k (wittVariables p k) P = P := by
  have hX : (fun v : V n => (wittVariables p k v.1).coeff v.2) = X := by
    funext v
    simp [wittVariables]
  simp only [ev, hX, aeval_X_left_apply]
theorem ev_eq_of_truncate_eq {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, hvMem⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le hvMem⟩) (h v.1)
theorem truncate_arithmeticAction_congr {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (act2 B z i) = WittVector.truncate m (act2 B z' i) := by
  simp only [act2, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end WittAuxiliary
