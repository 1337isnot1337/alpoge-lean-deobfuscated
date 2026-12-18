/- Reading edition
Establishes uniqueness and composition properties of rational period maps and constructs
pairing-preserving sections for compatible families satisfying the stated surjectivity
hypotheses. The theorem names one2, inv2 and embed2 are archive names. They give the
identity bound, the splitting family and the rational map realizing a matrix on period
coordinates.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.RationalPeriodMaps
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem real_linear_ext_on_rational_points {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (withTensor a) = f' (withTensor a)) : f = f' :=
  LinearMap.ext (withTensor_span_induction (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem rat_linear_ext_on_scaled_lattice {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : RatCharSpace (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ intLattice (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ intLattice (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def symplecticBilin (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem one2 (hW : CellAssignment W) : IsIsogenyBounded W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem bound_comp_symplectic_period_map (hOmega : CellAssignment Ω) (hW : CellAssignment W) {ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)} (l : IsPeriodLinear Ω W ψ) (i : ∀ a b, hyPolar (ψ a) (ψ b) = hyPolar a b) {C : ℕ} {y : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h)}
    (s : IsIsogenyBounded W W C y) : IsIsogenyBounded Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hOmega
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := exists_real_extension_commuting ψ
  have e1 : ∀ x, remaining_condition W (ψ' x) = N *ᵥ remaining_condition Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (real_linear_ext_on_rational_points (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (withTensor a)) = N *ᵥ P (withTensor a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (real_linear_ext_on_rational_points (f := (symplecticBilin h).compl₁₂ ψ' ψ') (f' := symplecticBilin g) fun a => real_linear_ext_on_rational_points fun b =>
    show sym (ψ' (withTensor a)) (ψ' (withTensor b)) = sym (withTensor a) (withTensor b) by rw [e, e, sym_withTensor, sym_withTensor, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem inv2 {ι : Type} [Fintype ι] [DecidableEq ι] (hOmega : CellAssignment Ω) (hW : CellAssignment W) {φ : ι → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)} {l : ℕ} (iso : EquivariantBasisChanges W Ω φ l) (on : ∀ x : ι → RatCharSpace (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → RatCharSpace (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, IsPeriodLinear Ω W (ψ i) ∧ ∀ a b, hyPolar (ψ i a) (ψ i b) = hyPolar a b := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hOmega
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, hyPolar a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [hyPolar])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [hyPolar] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [hyPolar] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : RatCharSpace (Fin h) ≃ₗ[ℚ] (ι → RatCharSpace (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => RatCharSpace (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → RatCharSpace (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.ratio_scalar_descends t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.ratio_scalar_descends t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [hyPolar]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem period_map_comp_scaled_triple {ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)} {a : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)} {φ : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)} (hOmega : CellAssignment Ω) (hW : CellAssignment W) (l : ℕ)
    (p : IsPeriodLinear Ω W ψ) (q : IsPeriodLinear Ω Ω a) (r : IsPeriodLinear W Ω φ) : IsPeriodLinear W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hOmega
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  refine (t'.ratio_scalar_descends t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.ratio_scalar_descends t).1 r, (t.ratio_scalar_descends t).1 q, (t.ratio_scalar_descends t').1 p]
theorem embed2 (hOmega : CellAssignment Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ intLattice (Fin g), ∀ x, remaining_condition Ω x = N *ᵥ remaining_condition Ω (withTensor (m • b)) → ∃ c, x = withTensor c) :
    ∃ a : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), ∀ b, remaining_condition Ω (withTensor (a b)) = N *ᵥ remaining_condition Ω (withTensor b) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hOmega
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : RatCharSpace (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, remaining_condition Ω (T b) = N *ᵥ remaining_condition Ω (withTensor b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ rationalEmbedding, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : rationalEmbedding ∘ₗ rationalProjection r ∘ₗ T = T := rat_linear_ext_on_scaled_lattice m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := rationalProjection_smul_withTensor r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨rationalProjection r ∘ₗ T, fun b => (congrArg (remaining_condition Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem exists_integral_coordinates_of_mem_lattice {x : V (Fin g)} (m : x ∈ standardLattice2 g) : ∃ c, x = withTensor c := by
  have : standardLattice2 g ≤ (rationalEmbedding (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end CanonicalHeights2.P.RationalPeriodMaps
