/- Reading edition
Extends rational linear maps to real coordinates and constructs compatible group
homomorphisms from period matrices and lattice kernel conditions, with a separate
injectivity criterion. Warning: several plain names mislead. `progression2` is the
rational-to-real cast map; `hb` and `den` are basis and density steps for it;
`ofList2` gives the period coordinate equivalence; `hfNeZero2` proves a rational
number is zero; `one2` is uniqueness of the group point over a fixed coordinate;
`exists_addMonoidHom_isLevelStructure` constructs the group homomorphism; `eq_zero_of_zsmul_eq_zero`
is a matrix intertwining identity with no integer scalar multiple in its statement;
`IsLevelStructure` is compatibility of a map with the period matrix, not a level
structure in the usual sense.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.L.LevelFourThetaParametrization
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.InducedByPeriodMap
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def progression2 (n : Type) : RatCharSpace n →ₗ[ℚ] V n := (AddMonoidHom.mk' (withTensor : RatCharSpace n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem rat_cast_single_one_apply (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : withTensor (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (rat_cast_single_one_apply i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (rat_cast_single_one_apply i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (withTensor a) = L' (withTensor a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem exists_real_linear_extension (f : RatCharSpace n →ₗ[ℚ] RatCharSpace n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (withTensor a) = withTensor (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = withTensor (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ progression2 n) (g := progression2 n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem ofList2 {Ω : Matrix n n ℂ} (h : CellAssignment Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, remaining_condition Ω a = P a :=
  h.exists_differential_equiv_rat.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem huSpec3 {Ω : Matrix n n ℂ} (h : CellAssignment Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ remaining_condition Ω (withTensor a) = N' *ᵥ remaining_condition Ω (withTensor a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := ofList2 h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem with_tensor_mem_lattice_iff {a : RatCharSpace (Fin g)} : withTensor a ∈ standardLattice2 g ↔ a ∈ intLattice (Fin g) := LevelFourTheta.mem_lattice_iff_exists_shift.trans RationalLattice.mem_lattice_iff_eq_shift_point.symm
theorem exists_rat_lift_of_mem_lattice {b : V (Fin g)} (m : b ∈ standardLattice2 g) : ∃ a, withTensor a = b := by
  obtain ⟨l, rfl⟩ := LevelFourTheta.mem_lattice_iff_exists_shift.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem hfNeZero2 {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem eq_zero_of_rat_smul_mem_lattice {a : RatCharSpace (Fin g)} (m : ∀ q : ℚ, q • a ∈ intLattice (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => hfNeZero2 fun q => (m q).1 i trivial) (funext fun i => hfNeZero2 fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ standardLattice2 h)
def IsLevelStructure (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → remaining_condition W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → LayeredIndex (Fin h) 4 → Q} {τ : RatCharSpace (Fin h) →+ T} {π : RatCharSpace (Fin g) →+ G} {ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem one2 (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem exists_addMonoidHom_isLevelStructure (theta_data_of_period_lattice_map : LevelFourThetaPullback) (alg : ThetaAlgebraicityFromTorsion) (theta_pair_coordinates_result : PairedCoordinatesCutOutByTorsion) (B : Base Λ u) (s : CellAssignment Ω) (s' : CellAssignment W) (periodPoints2 : PointsOverEmbedding e W x τ ρ) (hπ : ∀ a, (remaining_condition Ω (withTensor a), π a) ∈ u)
    (hΛ : ∀ a, remaining_condition Ω a ∈ Λ → a ∈ standardLattice2 g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : AuxIndex2 Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (hThetaLattice : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (hSurjTheta : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, remaining_condition W (withTensor (ψ a)) = N *ᵥ remaining_condition Ω (withTensor a)) (hk : ∀ a, π a = 0 → ψ a ∈ intLattice _) :
    ∃ F : G →+ T, IsLevelStructure u W ρ N F ∧ weightedSimplex y (x ∘ F) := by
  obtain ⟨P, hP⟩ := ofList2 s
  obtain ⟨P', hP'⟩ := ofList2 s'
  have hSurj : ∀ z, ∃ b, remaining_condition W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ standardLattice2 h, remaining_condition W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := exists_rat_lift_of_mem_lattice (hΛ v m)
    exact ⟨_, with_tensor_mem_lattice_iff.2 (hk a (one2 B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', hHSpec, hEvalScalar, -, r1⟩ := theta_data_of_period_lattice_map g h Λ W N s' lt
  have nz : ∀ z, hHSpec z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := hSurj (N *ᵥ z)
    obtain ⟨κ, hK6, hThetaCoordEq⟩ := r1 z b hb
    rw [hThetaCoordEq]
    exact smul_ne_zero hK6 (s'.thetaTorsion_ne_zero (by decide) (by decide) b)
  have hEvalProportional : ∀ z b t, remaining_condition W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, hHSpec z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, hThetaCoordEq⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := periodPoints2.val t b a
    exact ⟨κ * c, by rw [hThetaCoordEq, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ hHSpec y t0 hEvalScalar (fun z => ⟨t1 z, nz z⟩) t2 hThetaLattice fun z k hK6 m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := exists_rat_lift_of_mem_lattice (hΛ _ m)
    have e1 : withTensor ((k : ℚ)⁻¹ • a) = v := ((progression2 _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • withTensor a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hK6)])
    rw [← hP, ← e1]
    exact (hEvalProportional _ _ _ (hN _) (periodPoints2.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → remaining_condition W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.jet_block_map_eq_top p
    obtain ⟨b₀, h₀⟩ := hSurj (N *ᵥ z₀)
    obtain ⟨κ, hK6, hThetaCoordEq⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := periodPoints2.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, hThetaCoordEq, inv_smul_smul₀ hK6])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => periodPoints2.inj (by
    obtain ⟨z, m⟩ := B.jet_block_map_eq_top p
    obtain ⟨w, m'⟩ := B.jet_block_map_eq_top q
    obtain ⟨b, hb⟩ := hSurj (N *ᵥ z)
    obtain ⟨b', hb'⟩ := hSurj (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, theta_pair_coordinates_result g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 hSurjTheta ⟨hHSpec, hEvalScalar, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := hSurj (N *ᵥ z)
  exact hEvalProportional z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : CellAssignment Ω) (s' : CellAssignment W) (hπ : ∀ a, (remaining_condition Ω (withTensor a), π a) ∈ u) (hΛ : ∀ a, remaining_condition Ω a ∈ Λ → a ∈ standardLattice2 g)
    (hN : ∀ a, remaining_condition W (withTensor (ψ a)) = N *ᵥ remaining_condition Ω (withTensor a)) (hk : ∀ a, ψ a ∈ intLattice _ → π a = 0) {F : G →+ T} (hF : IsLevelStructure u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := ofList2 s
  obtain ⟨P', hP'⟩ := ofList2 s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => eq_zero_of_rat_smul_mem_lattice fun q => with_tensor_mem_lattice_iff.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := exists_real_linear_extension ψ
  obtain ⟨M, hM⟩ := exists_real_linear_extension χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.jet_block_map_eq_top p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : remaining_condition W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (withTensor a)) = N *ᵥ P (withTensor a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (withTensor a)) = withTensor a
    rw [hL, hM]
    exact congrArg withTensor (LinearMap.congr_fun hχ a)) v
  have hFZero := hF _ p _ m e1
  rw [z, map_zero] at hFZero
  have hMemSubgroup := (QuotientAddGroup.eq_zero_iff _).1 hFZero.symm
  obtain ⟨a, ha⟩ := exists_rat_lift_of_mem_lattice hMemSubgroup
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at hMemSubgroup
  rw [← hP] at m
  exact (one2 B m (hπ _)).trans (hk _ (with_tensor_mem_lattice_iff.1 hMemSubgroup))

theorem eq_zero_of_zsmul_eq_zero (B : Base Λ u) (s : CellAssignment Ω) (hπ : ∀ a, (remaining_condition Ω (withTensor a), π a) ∈ u) (hΛ : ∀ a, remaining_condition Ω a ∈ Λ → a ∈ standardLattice2 g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)} (h : ∀ b, (M *ᵥ remaining_condition Ω (withTensor b), π (a b)) ∈ u) (b : RatCharSpace (Fin g)) : remaining_condition Ω (withTensor (a b)) = M *ᵥ remaining_condition Ω (withTensor b) := by
  obtain ⟨P, hP⟩ := ofList2 s
  obtain ⟨D, hD⟩ : ∃ D : RatCharSpace (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ remaining_condition Ω (withTensor b) - remaining_condition Ω (withTensor (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ progression2 _ - progression2 _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (withTensor b)) - withTensor (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ standardLattice2 g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := exists_rat_lift_of_mem_lattice (m b)
  have c0 : c = 0 := eq_zero_of_rat_smul_mem_lattice fun q => with_tensor_mem_lattice_iff.1 (by
    have e1 : withTensor (q • c) = D (q • b) := ((progression2 _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (progression2 _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end CanonicalHeights2.P.InducedByPeriodMap
