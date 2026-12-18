/- Reading edition
Proves ev, constantLift, and act2 commute with k-algebra maps while oneUnitWitt and
chart2 commute with ring maps, plus act2 action and wittVariables laws. Gives
m-truncation congruence for act2 and (m+1)-truncation for ev on P supported in v.2 ≤ m.
-/

module
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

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
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_ev_wittVariables (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (wittVariables p k i) = z i := by
  ext j; simp [ev, wittVariables]
theorem map_constantLift (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (constantLift p k S c) = constantLift p k S' c := by
  ext j; simp [constantLift]
theorem map_arithmeticAction (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (act2 B z i) =
      act2 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [act2, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_constantLift]
theorem map_oneUnitWitt (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (oneUnitWitt p y) = oneUnitWitt p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [oneUnitWitt, h]
theorem map_chart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chart2 p e i0 y i) = chart2 p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [chart2, h, map_oneUnitWitt]
theorem arithmeticAction_comp_apply (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    act2 B' (act2 B z) = act2 (B' * B) z := by
  simp only [act2, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem arithmeticAction_one_apply (z : Fin n → WittVector p S) :
    act2 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [act2]
theorem arithmeticAction_add_apply (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    act2 B (fun i => z i + z' i) = fun i => act2 B z i + act2 B z' i :=
  Matrix.mulVec_add _ z z'
theorem ev_witt_variables (P : MvPolynomial (V n) k) : ev k (wittVariables p k) P = P := by
  have : ev k (wittVariables p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, wittVariables]
  rw [this]; rfl
theorem ev_eq_of_truncate_eq {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hVMemSupport _
    simpa [ev] using truncate_eq_iff_coeff.1 (h v.1) v.2 (hP hVMemSupport)
theorem truncate_arithmeticAction_congr {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (act2 B z i) = WittVector.truncate m (act2 B z' i) := by
  simp only [act2, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end WittAuxiliary
