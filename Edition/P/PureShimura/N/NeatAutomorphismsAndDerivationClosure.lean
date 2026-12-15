/- Reading edition
Studies generalized eigenspaces of complex matrices to show that neat Lie automorphisms
lie in stabilizer algebras whenever compatible derivations do, and that ℓ-adic matrices
congruent to 1 modulo ℓ² are neat.
-/

import P.PureShimura.R.ReductionInterfacesForLieGaloisBounds
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.B
open Matrix PureShimura2.L Polynomial
variable {n : ℕ} {L : LieLattice2 n} {g A B M : SquareMatrix n ℂ} {v a b : Vec2 n ℂ} {s t : ℂ} {W : Submodule ℂ (Vec2 n ℂ)}

theorem exists_dual_eq_one2 {K V : Type} [Field K] [AddCommGroup V] [Module K V] {c : V} (h : c ≠ 0) : ∃ f : V →ₗ[K] K, f c = 1 :=
  ((LinearMap.toSpanSingleton K V c).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton K h)).imp fun f e => by
    simpa using LinearMap.congr_fun e 1
theorem size2 : ∃ φ : ℂ → ℂ, φ 1 = 0 ∧ ∀ s t, s ≠ 0 → t ≠ 0 → φ (s * t) = φ s + φ t ∧ (φ s = φ t → ∃ k, 0 < k ∧ s ^ k = t ^ k) := by
  obtain ⟨f, hf⟩ := exists_dual_eq_one2 (K := ℚ) Complex.two_pi_I_ne_zero
  refine ⟨fun s => s.log - f s.log * (2 * Real.pi * Complex.I), by simp, fun s t s0 t0 => ⟨?_, fun e => ?_⟩⟩
  · obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show (s * t).log.exp = (s.log + t.log).exp by
      rw [Complex.exp_add, Complex.exp_log s0, Complex.exp_log t0, Complex.exp_log (mul_ne_zero s0 t0)])
    simp only [e, map_add, ← zsmul_eq_mul, map_zsmul, hf]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨q, hq⟩ : ∃ q : ℚ, s.log = t.log + q * (2 * Real.pi * Complex.I) := ⟨f s.log - f t.log, by push_cast; linear_combination e⟩
    refine ⟨q.den, q.pos, ?_⟩
    rw [← Complex.exp_log s0, ← Complex.exp_log t0, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨q.num, by
      rw [hq, mul_add, ← mul_assoc, show (q.den * q : ℂ) = q.num by exact_mod_cast Rat.den_mul_eq_num q]⟩
def HasLocalProductExpansion (W : Submodule ℂ (Vec2 n ℂ)) : Subalgebra ℂ (SquareMatrix n ℂ) where
  carrier := {x | ∀ w ∈ W, x *ᵥ w ∈ W}
  mul_mem' h h' w u := by rw [← mulVec_mulVec]; exact h _ (h' w u)
  add_mem' h h' w u := (add_mulVec _ _ w).symm ▸ add_mem (h w u) (h' w u)
  algebraMap_mem' r w u := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r u
theorem aeval_mem_subalgebra3 {S : Subalgebra ℂ (SquareMatrix n ℂ)} (h : A ∈ S) (p : ℂ[X]) : aeval A p ∈ S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℂ A)
theorem empty2 {S : Subalgebra ℂ (SquareMatrix n ℂ)} {r : ℕ} (z : M ^ r = 0) {ρ : ℂ[X]} (e : ρ.eval 0 = 1) (h : aeval M (X * ρ) ∈ S) : M ∈ S := by
  have : ∀ p, aeval M (X ^ 0 * p) ∈ S := Nat.decreasingInduction (motive := fun i _ => ∀ p, aeval M (X ^ i * p) ∈ S)
    (fun i _ ih p => by
      obtain ⟨q, hq⟩ : X ∣ p - C (p.eval 0) * ρ ^ i := by simp [X_dvd_iff, coeff_zero_eq_eval_zero, e]
      rw [show X ^ i * p = X ^ (i + 1) * q + C (p.eval 0) * (X * ρ) ^ i by linear_combination X ^ i * hq, map_add, map_mul _ (C _),
        map_pow, aeval_C]
      exact add_mem (ih q) (mul_mem (S.algebraMap_mem _) (pow_mem h i)))
    (fun p => by rw [map_mul, map_pow, aeval_X, z, zero_mul]; exact zero_mem _) r.zero_le
  simpa using this X
theorem wittVariables {r : ℕ} (z : M ^ r = 0) (h : ∀ x, (M + 1) * ad L ℂ x = ad L ℂ ((M + 1) *ᵥ x) * (M + 1)) : ∃ ρ : ℂ[X], ρ.eval 0 = 1 ∧
    ∀ x, aeval M (X * ρ) * ad L ℂ x - ad L ℂ x * aeval M (X * ρ) = ad L ℂ (aeval M (X * ρ) *ᵥ x) := by
  obtain ⟨β, hBetaZero, hβ⟩ : ∃ β : ℕ → ℂ[X], β 0 = 1 ∧ ∀ k m : ℕ, ((m + 1).choose (k + 1) : ℂ) = (m + 1) * (β k).eval (m : ℂ) :=
    ⟨fun k => C ((k + 1).factorial : ℂ)⁻¹ * descPochhammer ℂ k, by simp, fun k m => by
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, mul_left_comm, eq_inv_mul_iff_mul_eq₀
        (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero)]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm.trans (Nat.succ_descFactorial_succ m k)⟩
  obtain ⟨V, hV⟩ : ∃ V : SquareMatrix n ℂ[X], ∀ t, V.map (evalRingHom t) = ∑ k ∈ Finset.range (r + 1), (β k).eval t • M ^ (k + 1) :=
    ⟨∑ k ∈ Finset.range (r + 1), β k • (M ^ (k + 1)).map C, fun t => by ext i j; simp [Matrix.sum_apply, eval_finset_sum]⟩
  have hPowExpand : ∀ m : ℕ, (M + 1) ^ (m + 1) = (m + 1 : ℂ) • V.map (evalRingHom (m : ℂ)) + 1 := fun m => by
    rw [(Commute.one_right M).add_pow, Finset.sum_range_succ', hV, Finset.smul_sum,
      Finset.sum_subset (Finset.range_mono (Nat.le_add_right (m + 1) (r + 1))) fun k _ u => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using u), Nat.cast_zero, mul_zero],
      Finset.sum_subset (Finset.range_mono (Nat.le_add_left (r + 1) (m + 1))) fun k _ u => by
        rw [pow_eq_zero_of_le (by simp at u; omega) z, smul_zero, smul_zero]]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, smul_smul, ← hβ, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  have hp : ∀ m x, (M + 1) ^ m * ad L ℂ x = ad L ℂ ((M + 1) ^ m *ᵥ x) * (M + 1) ^ m := fun m x => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mulVec_mulVec, mul_assoc]
  refine ⟨∑ k ∈ Finset.range (r + 1), C ((β k).eval (-1)) * X ^ k, by simp [eval_finset_sum, Finset.sum_range_succ', hBetaZero], fun x => ?_⟩
  obtain ⟨Z, hZSpec⟩ : ∃ Z : SquareMatrix n ℂ[X], ∀ t, Z.map (evalRingHom t) = V.map (evalRingHom t) * ad L ℂ x - ad L ℂ x * V.map (evalRingHom t) -
      ad L ℂ (V.map (evalRingHom t) *ᵥ x) * ((t + 1) • V.map (evalRingHom t) + 1) :=
    ⟨V * (ad L ℂ x).map C - (ad L ℂ x).map C * V - ad L _ (V *ᵥ (C ∘ x)) * ((X + 1 : ℂ[X]) • V + 1), fun t => by
      ext i j
      simp [ad, mul_apply, Matrix.sum_apply, mulVec, dotProduct, eval_finset_sum, one_apply, apply_ite (eval t)]⟩
  have key : ∀ A B Y : SquareMatrix n ℂ, (A + 1) * Y = (B + Y) * (A + 1) → A * Y - Y * A - B * (A + 1) = 0 := fun A B Y e => by
    linear_combination (norm := noncomm_ring) e
  have hZeroZ : Z = 0 := Matrix.ext fun i j => eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m => by
    have := hp (m + 1) x
    rw [hPowExpand, add_mulVec, smul_mulVec, one_mulVec, ad_add, ad_smul] at this
    refine congrFun (congrFun ((hZSpec m).trans ((smul_eq_zero_iff_right (Nat.cast_add_one_ne_zero (R := ℂ) m)).1 ?_)) i) j
    rw [smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc]
    exact key _ _ _ this)
  have := hZSpec (-1)
  rw [hZeroZ, neg_add_cancel, zero_smul, zero_add, mul_one, Matrix.map_zero _ (map_zero _), eq_comm, sub_eq_zero, hV] at this
  simpa only [Finset.mul_sum _ _ X, mul_left_comm X, ← pow_succ', map_sum, map_mul, map_pow, aeval_X, aeval_C, ← Algebra.smul_def] using this

def E (g : SquareMatrix n ℂ) (t : ℂ) : Submodule ℂ (Vec2 n ℂ) := Module.End.maxGenEigenspace (toLinAlgEquiv' g) t
theorem mem_genEigenspace_iff : v ∈ E g t ↔ ∃ k, (g - t • 1) ^ k *ᵥ v = 0 := by
  simp only [E, Module.End.mem_maxGenEigenspace, ← toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]
theorem sub_smul_one_mulVec (g : SquareMatrix n ℂ) (t : ℂ) (v) : (g - t • 1) *ᵥ v = g *ᵥ v - t • v := by rw [sub_mulVec, smul_mulVec, one_mulVec]
theorem pow_sub_smul_mulVec_comm {k : ℕ} (h : (g - t • 1) ^ k *ᵥ v = 0) : (g - t • 1) ^ k *ᵥ g *ᵥ v = 0 := by
  rw [mulVec_mulVec, (((Commute.refl g).sub_left ((Commute.one_left g).smul_left t)).pow_left k).eq, ← mulVec_mulVec, h, mulVec_zero]
theorem le_of_eigenspace_le (st : g ∈ HasLocalProductExpansion W) {Q : Submodule ℂ (Vec2 n ℂ)} (h : ∀ t, g.charpoly.IsRoot t → ∀ v ∈ W, v ∈ E g t → v ∈ Q) : W ≤ Q :=
  (Submodule.eq_iSup_inf_genEigenspace (p := W) (f := toLinAlgEquiv' g) ⊤ (fun x u => st x u)
    (Module.End.iSup_maxGenEigenspace_eq_top (toLinAlgEquiv' g))).le.trans
    (iSup_le fun t v u => by
      by_cases z : v = 0
      · exact z ▸ zero_mem _
      refine h t ?_ v u.1 u.2
      obtain ⟨k, e⟩ := mem_genEigenspace_iff.1 u.2
      rw [IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← neg_sub, det_neg, eq_zero_of_pow_eq_zero ((det_pow _ k).symm.trans
        (exists_mulVec_eq_zero_iff.1 ⟨v, z, e⟩)), mul_zero])
theorem linearMap_eq_of_eigenspaces (g : SquareMatrix n ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] {f f' : Vec2 n ℂ →ₗ[ℂ] V}
    (h : ∀ t, g.charpoly.IsRoot t → ∀ v ∈ E g t, f v = f' v) (v) : f v = f' v :=
  le_of_eigenspace_le (W := ⊤) (Q := LinearMap.eqLocus f f') (fun _ _ => trivial) (fun t r v _ => h t r v) trivial
theorem truncatedExp (g : SquareMatrix n ℂ) (h : ∀ t, g.charpoly.IsRoot t → ∀ v ∈ E g t, A *ᵥ v = B *ᵥ v) : A = B :=
  toLin'.injective (LinearMap.ext (linearMap_eq_of_eigenspaces g h))
theorem exists_eigenspace_function (g : SquareMatrix n ℂ) (φ : ℂ → ℂ) : ∃ D : SquareMatrix n ℂ, ∀ t, ∀ v ∈ E g t, D *ᵥ v = φ t • v := by
  classical
  have h : DirectSum.IsInternal (E g) := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.independent_maxGenEigenspace _) (Module.End.iSup_maxGenEigenspace_eq_top _)
  refine ⟨LinearMap.toMatrix' (DirectSum.toModule ℂ _ _ (fun t => φ t • (E g t).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (E g)) h).symm.toLinearMap), fun t v u => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
    (DirectSum.coeLinearMap_lof (E g) t ⟨v, u⟩).symm, DirectSum.toModule_lof]
  rfl
theorem genEigenspace_induction {P : Vec2 n ℂ → Prop} (z : P 0) (h : ∀ v ∈ E g t, P ((g - t • 1) *ᵥ v) → P v) (u : v ∈ E g t) : P v := by
  obtain ⟨k, e⟩ := mem_genEigenspace_iff.1 u
  clear u
  induction k generalizing v with
  | zero => rwa [show v = 0 by simpa using e]
  | succ k ih => exact h v (mem_genEigenspace_iff.2 ⟨_, e⟩) (ih (by rwa [mulVec_mulVec, ← pow_succ]))
theorem ad_mulVec_mem_eigenspace_mul2 (h : ∀ x, g * ad L ℂ x = ad L ℂ (g *ᵥ x) * g) (u : a ∈ E g s) (w : b ∈ E g t) : ad L ℂ a *ᵥ b ∈ E g (s * t) :=
  genEigenspace_induction (P := fun a => ∀ b ∈ E g t, ad L ℂ a *ᵥ b ∈ E g (s * t)) (fun b _ => by rw [ad_zero, zero_mulVec]; exact zero_mem _)
    (fun a _ ih b => genEigenspace_induction (P := fun b => ad L ℂ a *ᵥ b ∈ E g (s * t)) (by rw [mulVec_zero]; exact zero_mem _) fun b w aeval_homogeneous_mul_pow => by
      obtain ⟨k, e⟩ := mem_genEigenspace_iff.1 (add_mem (ih _ (mem_genEigenspace_iff.2 ((mem_genEigenspace_iff.1 w).imp fun _ => pow_sub_smul_mulVec_comm))) (Submodule.smul_mem _ s aeval_homogeneous_mul_pow))
      refine mem_genEigenspace_iff.2 ⟨k + 1, ?_⟩
      rw [pow_succ, ← mulVec_mulVec, ← e, sub_smul_one_mulVec, sub_smul_one_mulVec, sub_smul_one_mulVec, mulVec_mulVec b g, h, ← mulVec_mulVec, ad_sub, ad_smul, sub_mulVec, smul_mulVec,
        mulVec_sub (ad L ℂ a), mulVec_smul, smul_sub, smul_smul, sub_add_sub_cancel]) u b w
theorem mem_stabilizer_of_derivations (u : IsUnit g) (h : ∀ x, g * ad L ℂ x = ad L ℂ (g *ᵥ x) * g)
    (ne : ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1)
    (H : ∀ d : SquareMatrix n ℂ, (∀ x, d * ad L ℂ x - ad L ℂ x * d = ad L ℂ (d *ᵥ x)) → (∀ v, g *ᵥ v = v → d *ᵥ v = 0) →
      (∀ W, g ∈ HasLocalProductExpansion W → d ∈ HasLocalProductExpansion W) → d ∈ HasLocalProductExpansion W) : g ∈ HasLocalProductExpansion W := by
  classical
  obtain ⟨φ, hPhi, hφ⟩ := size2
  have t0 : ∀ {t}, g.charpoly.IsRoot t → t ≠ 0 := fun r z => ((isUnit_iff_isUnit_det g).1 u).ne_zero (by
    rw [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, ← z, r, mul_zero, z])
  have st : ∀ {D : SquareMatrix n ℂ} {ψ : ℂ → ℂ}, (∀ t, ∀ v ∈ E g t, D *ᵥ v = ψ t • v) → ∀ W, g ∈ HasLocalProductExpansion W → D ∈ HasLocalProductExpansion W := fun e W s =>
    le_of_eigenspace_le (Q := W.comap (mulVecLin _)) s fun t _ v a b => (e t v b).symm.subst (motive := (· ∈ W)) (W.smul_mem _ a)
  have fx : ∀ v, g *ᵥ v = v → v ∈ E g 1 := fun v e => mem_genEigenspace_iff.2 ⟨1, by rw [pow_one, sub_smul_one_mulVec, one_smul, e, sub_self]⟩
  have hEigenInv : ∀ {t v}, v ∈ E g t → g *ᵥ v ∈ E g t := fun a => mem_genEigenspace_iff.2 ((mem_genEigenspace_iff.1 a).imp fun _ => pow_sub_smul_mulVec_comm)
  obtain ⟨D, hD⟩ := exists_eigenspace_function g φ
  obtain ⟨S, hS⟩ := exists_eigenspace_function g Inv.inv
  have d1 := H D (linearMap_eq_of_eigenspaces g (f := (LinearMap.mulLeft ℂ D - LinearMap.mulRight ℂ D) ∘ₗ adLinear L ℂ) (f' := adLinear L ℂ ∘ₗ D.mulVecLin)
    fun s p a u => truncatedExp g fun t q b w => by
      show (D * ad L ℂ a - ad L ℂ a * D) *ᵥ b = ad L ℂ (D *ᵥ a) *ᵥ b
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hD _ _ (ad_mulVec_mem_eigenspace_mul2 h u w), hD _ _ w, hD _ _ u, (hφ s t (t0 p) (t0 q)).1, ad_smul,
        smul_mulVec, mulVec_smul, add_smul, add_sub_cancel_right]) (fun v e => by rw [hD _ _ (fx v e), hPhi, zero_smul]) (st hD)
  have s1 : ∀ x, S * ad L ℂ x = ad L ℂ (S *ᵥ x) * S := linearMap_eq_of_eigenspaces g (f := LinearMap.mulLeft ℂ S ∘ₗ adLinear L ℂ)
    (f' := LinearMap.mulRight ℂ S ∘ₗ adLinear L ℂ ∘ₗ S.mulVecLin) fun s _ a u => truncatedExp g fun t _ b w => by
      show (S * ad L ℂ a) *ᵥ b = (ad L ℂ (S *ᵥ a) * S) *ᵥ b
      rw [← mulVec_mulVec, ← mulVec_mulVec, hS _ _ (ad_mulVec_mem_eigenspace_mul2 h u w), hS _ _ w, hS _ _ u, ad_smul, smul_mulVec, mulVec_smul, smul_smul, mul_inv]
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = S * g := ⟨_, sub_add_cancel _ _⟩
  have m1 : ∀ t ≠ 0, ∀ v ∈ E g t, M *ᵥ v = t⁻¹ • (g - t • 1) *ᵥ v := fun t z v a => by
    rw [eq_sub_of_add_eq hM, sub_mulVec, ← mulVec_mulVec, hS _ _ (hEigenInv a), one_mulVec, sub_smul_one_mulVec, smul_sub, inv_smul_smul₀ z]
  obtain ⟨r, z⟩ : IsNilpotent M := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (Module.End.isNilpotent_iff_of_finite.2 fun v => by
    simpa [E, Module.End.mem_maxGenEigenspace] using le_of_eigenspace_le (g := g) (W := ⊤) (Q := E M 0) (fun _ _ => trivial) (fun t p v _ a => by
      obtain ⟨k, e⟩ := mem_genEigenspace_iff.1 a
      refine mem_genEigenspace_iff.2 ⟨k, ?_⟩
      rw [zero_smul, sub_zero]
      clear a
      induction k generalizing v with
      | zero => simpa using e
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, m1 t (t0 p) v (mem_genEigenspace_iff.2 ⟨_, e⟩), mulVec_smul,
          ih _ trivial (by rwa [mulVec_mulVec, ← pow_succ]), smul_zero]) (Submodule.mem_top (x := v)))
  obtain ⟨ρ, hRhoSpec, hρ⟩ := wittVariables (L := L) z fun x => by rw [hM, mul_assoc, h, ← mul_assoc, s1, mulVec_mulVec, mul_assoc]
  have hEval := empty2 z hRhoSpec (H _ hρ (fun v e => by
    rw [mul_comm, map_mul, aeval_X, ← mulVec_mulVec, m1 1 one_ne_zero v (fx v e), sub_smul_one_mulVec, one_smul, e, sub_self, smul_zero, mulVec_zero])
    fun W s => aeval_mem_subalgebra3 (eq_sub_of_add_eq hM ▸ sub_mem (mul_mem (st hS W s) s) (one_mem _)) _)
  have hRootIff : ∀ {t}, t ∈ g.charpoly.roots.toFinset ↔ g.charpoly.IsRoot t := Multiset.mem_toFinset.trans (mem_roots g.charpoly_monic.ne_zero)
  have e : g = aeval D (Lagrange.interpolate g.charpoly.roots.toFinset φ id) * (M + 1) := truncatedExp g fun t p v a => by
    rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ (hEigenInv a), mulVec_smul, ← toLinAlgEquiv'_apply (aeval D _), ← aeval_algHom_apply,
      Module.End.aeval_apply_of_mem_apply_eq_smul (hD _ _ (hEigenInv a)), Lagrange.eval_interpolate_at_node _ (fun s p t q e => ?_) (hRootIff.2 p),
      id, inv_smul_smul₀ (t0 p)]
    obtain ⟨k, hk, e⟩ := (hφ s t (t0 (hRootIff.1 p)) (t0 (hRootIff.1 q))).2 e
    exact congrArg Units.val (div_eq_one.1 (ne (.mk0 s (t0 (hRootIff.1 p)) / .mk0 t (t0 (hRootIff.1 q))) (div_mem (Subgroup.subset_closure (hRootIff.1 p))
      (Subgroup.subset_closure (hRootIff.1 q))) (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [div_pow, div_eq_one]; exact Units.ext e⟩)))
  rw [e]
  exact mul_mem (aeval_mem_subalgebra3 d1 _) (add_mem hEval (one_mem _))
theorem neat_of_congruent_mod_sq (ℓ : ℕ) [p : Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) {g : SquareMatrix n ℚ_[ℓ]} (h : ∀ i k, ‖(g - 1) i k‖ ≤ (ℓ : ℝ) ^ (-2 : ℤ)) :
    ∀ z ∈ Subgroup.closure {u : ℂˣ | (g.map j).charpoly.IsRoot u}, IsOfFinOrder z → z = 1 := by
  have hEllNeZero : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 p.out.ne_zero
  obtain ⟨O, hIntMem, hNonunit⟩ := (Ideal.span {(ℓ : (PadicInt.subring ℓ).map j)}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, m : ‖t‖ ≤ 1, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have : (ℓ : ℚ_[ℓ]) * t = 1 := j.injective (by simpa using congrArg Subtype.val e)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) Padic.norm_p_lt_one m).ne (by rw [← norm_mul, this, norm_one])
  have v1 : O.valuation ℓ < 1 := O.mem_nonunits_iff.1 (hNonunit ⟨ℓ, Ideal.mem_span_singleton_self _, map_natCast _ ℓ⟩)
  have v0 : 0 < O.valuation ℓ := O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 p.out.ne_zero)
  obtain ⟨γ, g1, g2, hValBound⟩ : ∃ γ, γ < O.valuation ℓ ∧ O.valuation (ℓ ^ 2) ≤ γ ∧ ∀ i k, O.valuation ((g.map j - 1) i k) ≤ γ :=
    ⟨_, by rw [map_pow, sq]; exact mul_lt_of_lt_one_right v0 v1, le_rfl, fun i k => by
      rw [show (g.map j - 1) i k = ℓ ^ 2 * j ((g - 1) i k / ℓ ^ 2) by
        rw [← map_natCast j, ← map_pow, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hEllNeZero)]; simp [one_apply, apply_ite j], map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hIntMem ⟨_, show ‖_‖ ≤ 1 by
        rw [norm_div, Padic.norm_p_pow]; exact div_le_one_of_le₀ (h i k) (by positivity), rfl⟩))⟩
  have u1 : ∀ {z : ℂ}, O.valuation (z - 1) ≤ γ → O.valuation z = 1 := fun {z} a => by
    simpa using O.valuation.map_one_add_of_lt (a.trans_lt (g1.trans v1))
  have cl : ∀ z ∈ Subgroup.closure {u : ℂˣ | (g.map j).charpoly.IsRoot u}, O.valuation ((z : ℂ) - 1) ≤ γ := fun z m => by
    induction m using Subgroup.closure_induction with
    | mem u r =>
      obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ _).symm.trans r)
      obtain ⟨i₀, hi⟩ := Function.ne_iff.1 v0
      obtain ⟨i, -, hMax⟩ := Finset.univ.exists_max_image (fun i => O.valuation (v i)) ⟨i₀, Finset.mem_univ _⟩
      refine le_of_mul_le_mul_right ?_ ((O.valuation.pos_iff.2 hi).trans_le (hMax i₀ (Finset.mem_univ _)))
      rw [scalar_apply, ← smul_one_eq_diagonal, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e
      rw [← map_mul, show (u - 1) * v i = ((g.map j - 1) *ᵥ v) i by rw [sub_mulVec, one_mulVec, ← e, sub_one_mul]; rfl]
      exact O.valuation.map_sum_le fun k m => (map_mul _ _ _).trans_le (mul_le_mul' (hValBound i k) (hMax k m))
    | one => simp
    | mul x y _ _ a b =>
      rw [show ((x * y : ℂˣ) : ℂ) - 1 = x * (y - 1) + (x - 1) by push_cast; ring]
      exact O.valuation.map_add_le (by rwa [map_mul, u1 a, one_mul]) a
    | inv x _ a => rwa [← one_mul (O.valuation _), ← u1 a, ← map_mul, mul_sub, x.mul_inv, mul_one, Valuation.map_sub_swap]
  refine fun z m f => by_contra fun n => g1.not_ge ?_
  obtain ⟨q, hq, c, e⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have c0 := Nat.pos_of_mul_pos_left (e ▸ f.orderOf_pos)
  have hSubOneNe : ((z ^ c : ℂˣ) : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (mt Units.val_eq_one.1
    (pow_ne_one_of_lt_orderOf c0.ne' (e ▸ lt_mul_of_one_lt_left c0 hq.one_lt)))
  have hGeomSumZero : ∑ i ∈ Finset.range q, ((z ^ c : ℂˣ) : ℂ) ^ i = 0 := (mul_eq_zero_iff_right hSubOneNe).1 (by
    rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, ← pow_mul', ← e, pow_orderOf_eq_one, Units.val_one, sub_self])
  have hValQLe : O.valuation q ≤ γ := by
    have := O.valuation.map_sum_le (s := Finset.range q) fun i _ => cl _ (pow_mem (pow_mem m c) i)
    simpa only [Finset.sum_sub_distrib, Units.val_pow_eq_pow_val (z ^ c), hGeomSumZero, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub,
      Valuation.map_neg] using this
  by_cases k : q = ℓ
  · rwa [← k]
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (((Nat.coprime_primes hq p.out).2 k).pow_right 2)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x ≤ γ) => (map_mul O.valuation (u : ℂ) x).trans_le
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O u))).trans h)
  exact v1.le.trans (le_of_eq_of_le (by rw [show (a * q + b * ℓ ^ 2 : ℂ) = 1 by exact_mod_cast e, map_one])
    (O.valuation.map_add_le (i a _ hValQLe) (i b _ g2)))
theorem embedding_exists : neatOfCongruenceModSq := fun ℓ _ j _ _ => neat_of_congruent_mod_sq ℓ j
theorem neatSubalgebraStatement_holds : NeatSubalgebraStatement := fun _ L g a ne => ⟨{d | (IsDerivation L d ∧ ∀ v, g *ᵥ v = v → d *ᵥ v = 0) ∧ ∀ W, g ∈ HasLocalProductExpansion W → d ∈ HasLocalProductExpansion W}, fun _ => And.left,
  fun W => ⟨fun h _ e => (show _ = g from e) ▸ mem_stabilizer_of_derivations a.1 a.2 ne fun d p q r => h d ⟨⟨p, q⟩, r⟩, fun h _ u => u.2 W (h g rfl)⟩⟩
end PureShimura2.baseMultiplicity.B
