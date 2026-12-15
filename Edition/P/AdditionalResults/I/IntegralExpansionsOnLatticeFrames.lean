/- Reading edition
Establishes modular transformation laws for normalized lattice invariants and torsion
coordinates, then develops homogeneous functions from integral shifted Fourier expansions.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
public import P.Consequences.M.ModularCorollaryAssemblyChainPart2
public import P.Consequences.F.FrickeAndWeierstrassPropertyAssembly

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace LargeGaloisImages.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem root_mem_of_monic2 {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, hImageEq2⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, hImageEq2, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem mem_of_pow_mem3 {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem frame_u_ne_zero (P : SixthRootPoint) : P.u ≠ 0 := fun h => latticeDisc_ne_zero P.τ (by rw [← P.additional_joint_input_proof, h]; simp)
theorem j_eq_c4_cube (P : SixthRootPoint) : modularJ P.τ = P.c₄ ^ 3 := by
  rw [← j_invariant_core_facts.2.2.2.1, latticeJ, ← P.additional_joint_input_proof, SixthRootPoint.c₄]; ring
theorem j_sub_1728_eq_c6_sq (P : SixthRootPoint) : modularJ P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.additional_joint_input_proof
  have := frame_u_ne_zero P
  rw [latticeDiscriminant] at h
  rw [j_eq_c4_cube, SixthRootPoint.c₄, SixthRootPoint.c₆]
  field_simp
  linear_combination (-1728) * h
theorem exists_frame_over (τ : ℍ) : ∃ P : SixthRootPoint, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (latticeDiscriminant τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def act2 (g : SL(2, ℤ)) (P : SixthRootPoint) : SixthRootPoint := ⟨g • P.τ, recursiveStep.automorphyFactor g P.τ ^ 2 * P.u, by
  rw [(recursiveStep.lattice_invariants_smul g P.τ).2.2, ← P.additional_joint_input_proof]; ring⟩
theorem automorphy_factor_ne_zero4 (g : SL(2, ℤ)) (P : SixthRootPoint) : recursiveStep.automorphyFactor g P.τ ≠ 0 := fun h => frame_u_ne_zero (act2 g P) (by simp [act2, h])
theorem c4_modular_action (g : SL(2, ℤ)) (P : SixthRootPoint) : (act2 g P).c₄ = P.c₄ := by
  have := automorphy_factor_ne_zero4 g P
  simp only [act2, SixthRootPoint.c₄, (recursiveStep.lattice_invariants_smul g P.τ).1]; field_simp
theorem c6_modular_action (g : SL(2, ℤ)) (P : SixthRootPoint) : (act2 g P).c₆ = P.c₆ := by
  have := automorphy_factor_ne_zero4 g P
  simp only [act2, SixthRootPoint.c₆, (recursiveStep.lattice_invariants_smul g P.τ).2.1]; field_simp
def inverseTorsionAction (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := reduceMod N (g⁻¹).1 *ᵥ a
theorem reduceMod_mul2 (X Y : EntrywiseBound) : reduceMod N (X * Y) = reduceMod N X * reduceMod N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem inverse_torsion_action_one (a : Fin 2 → ZMod N) : inverseTorsionAction 1 a = a := by simp [inverseTorsionAction, reduceMod]
theorem inverse_torsion_action_mul (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : inverseTorsionAction (g * h) a = inverseTorsionAction h (inverseTorsionAction g a) := by
  rw [inverseTorsionAction, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (reduceMod_mul2 (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem inverse_torsion_action_injective (g : SL(2, ℤ)) : Function.Injective (inverseTorsionAction (N := N) g) := fun a b e => by
  simpa only [← inverse_torsion_action_mul, mul_inv_cancel, inverse_torsion_action_one] using congrArg (inverseTorsionAction g⁻¹) e
theorem inverse_torsion_action_ne_zero (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : inverseTorsionAction g a ≠ 0 :=
  fun e => h (inverse_torsion_action_injective g (e.trans (mulVec_zero _).symm))
theorem x_modular_action [Fact (1 < N)] (g : SL(2, ℤ)) (P : SixthRootPoint) (a : Fin 2 → ZMod N) : (act2 g P).x N a = P.x N (inverseTorsionAction g a) := by
  have := automorphy_factor_ne_zero4 g P
  have e := recursiveStep.torsion_wp_smul N g (inverseTorsionAction g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ inverseTorsionAction g a = inverseTorsionAction g⁻¹ (inverseTorsionAction g a) by rw [inverseTorsionAction.eq_1 g⁻¹, inv_inv], ← inverse_torsion_action_mul,
    mul_inv_cancel, inverse_torsion_action_one] at e
  simp only [act2, SixthRootPoint.x, e]; field_simp

variable (O N) in
def integralQExpansionRing [Fact (1 < N)] : Subring (SixthRootPoint → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), hasShiftedQExpansion N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.X_pow_mul2 B).add (add_comm B A ▸ c.X_pow_mul2 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.const_mul2 (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem mem_of_integral_shifted_expansion {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : hasShiftedQExpansion N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : SixthRootPoint => f P.τ) ∈ integralQExpansionRing O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem mem_of_integral_fourier_expansion {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : HasShiftedQExpansion N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : SixthRootPoint => f P.τ) ∈ integralQExpansionRing O N := mem_of_integral_shifted_expansion (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem constant_mem_expansion_ring {c : ℂ} (h : c ∈ O) : (fun _ : SixthRootPoint => c) ∈ integralQExpansionRing O N := by
  obtain ⟨f, A, φ, a, b⟩ := (integralQExpansionRing O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.const_mul2 c, fun P => by simp [← b]⟩
theorem invariant_eq_integral_poly_in_j {F : SixthRootPoint → ℂ} (h : F ∈ integralQExpansionRing O N) (inv : ∀ g P, F (act2 g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (modularJ P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := exists_polynomial_in_j O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := exists_frame_over τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def periodScale (P : SixthRootPoint) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : SixthRootPoint → ℂ) : Prop := ∃ φ ∈ integralQExpansionRing O N, F = φ * periodScale ^ k
theorem Hom.mul {k l : ℕ} {F G : SixthRootPoint → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : SixthRootPoint → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.sum2 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → SixthRootPoint → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → SixthRootPoint → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.sum2 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.mem_qExpansionRing {k : ℕ} {F : SixthRootPoint → ℂ} (a : Hom O N (6 * k) F) : F ∈ integralQExpansionRing O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := inv_discriminant_integral_qSeries N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert mem_of_integral_shifted_expansion (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, periodScale, div_pow, P.additional_joint_input_proof, latticeDisc_eq_discriminant]; field_simp
theorem hom_c4 : Hom O N 2 SixthRootPoint.c₄ := by
  obtain ⟨d, h⟩ := exists_integral_eisenstein_four_series N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_of_integral_shifted_expansion h (by simp), funext fun P => by simp only [SixthRootPoint.c₄, latticeC4_eq_E4, Pi.mul_apply, Pi.pow_apply, periodScale]; ring⟩
theorem hom_c6 : Hom O N 3 SixthRootPoint.c₆ := by
  obtain ⟨d, h⟩ := exists_integral_eisenstein_six_series N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_of_integral_shifted_expansion h (by simp), funext fun P => by simp only [SixthRootPoint.c₆, latticeC6_eq_E6, Pi.mul_apply, Pi.pow_apply, periodScale]; ring⟩
end
end LargeGaloisImages.A
