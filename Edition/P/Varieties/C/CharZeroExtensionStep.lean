/- Reading edition
Uses injectivity of an algebra map to transfer characteristic zero to an extension field
and then assembles further hypotheses into a specialization statement for families of
forms.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.G.GaloisTwistedMatrixFiniteness
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial SmoothHypersurfaces2.MatrixCocycleDescent
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem char_zero_extension_step : CoreHypotheses → finiteStabilizer3 → galoisCocycleScalar → finiteTwistsOverField := by
  intro o sf is s N n d a b K Ω _ _ _ _ _ T F₀ a0 hF0 f₀
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hEquivar := fun F => (o.linearSubst4 s N Ω F).2.1
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hStabEq : ∀ g h : GL (Fin N) Ω, linearSubst4 g.val E = linearSubst4 h.val E → linearSubst4 (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← hEquivar, e, hEquivar, Units.mul_inv, (o.linearSubst4 s N Ω E).1]
  let A : Subgroup (GL (Fin N) Ω) := .ofDiv {g | linearSubst4 g.val E = E} ⟨1, (o.linearSubst4 s N Ω E).1⟩ fun g a h b => hStabEq g h (Eq.trans a (Eq.symm b))
  have : Finite A := sf s N n d a b Ω E (by rw [hE]; exact ((o.combineInputs s N n d a b K F₀).2 Ω _).2 f₀.1)
  obtain ⟨S, hS⟩ : ∃ S : Set (MultiForm s N K), ∀ F, F ∈ S ↔ IsEverywhereIntegralForm n d a b T F ∧ ∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = linearSubst4 g.val (map (algebraMap K Ω) F₀) :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  choose! g hg using fun F m => ((hS F).1 m).2
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MultiForm s N K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, galoisActionGL σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => hStabEq _ _ (by
    have := ((o.linearSubst4 s N Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := hF0 Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (T.finite_toSet.insert _)
  obtain ⟨t, l, f, q⟩ := Descent9.fin S g c M fun F m i j i' j' => hM _ (Descent9.indexWeight (c F m) i j i' j') fun O p σ I => by
    have u := (O.valuation_le_one_iff _).2 (p _ (Set.mem_insert _ _))
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')))] at u
    obtain ⟨ζ, e⟩ := is s N n d a b K Ω T F₀ F (g F) O σ (Nat.card A) a0 f₀ ((hS F).1 m).1 (hg F m) (fun t v => p t (Set.mem_insert_of_mem _ v)) I
      (((O.valuation_le_one_iff _).2 (natCast_mem O _)).antisymm u) ((Units.val_pow_eq_pow_val (galoisActionGL σ (g F) * (g F)⁻¹) _).symm.trans
        (congrArg Units.val (show (galoisActionGL σ (g F) * (g F)⁻¹) ^ Nat.card A = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c F m σ⟩ : A))))))
    exact Descent9.embed2 e i j i' j'
  refine ⟨f.toFinset, fun F f₁ h₁ => ?_⟩
  have m := (hS F).2 ⟨f₁, h₁⟩
  obtain ⟨F₁, m₁, γ, μ, e⟩ := q F m
  obtain ⟨hBase, -, -, -, hUniq⟩ := (o.linearSubst4 s N K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)
  have k : map (algebraMap K Ω) F = C (μ ^ ((s + 1) * d)) * map (algebraMap K Ω) (linearSubst4 γ.val F₁) := by
    rw [hBase, ← ((o.linearSubst4 s N Ω _).2.2.2.1 d (hUniq d ((hS F₁).1 (l m₁)).1.1.isMultihomogeneous_action)).2.1, hg F m, hg F₁ (l m₁), hEquivar, e]
  obtain ⟨α, α0⟩ := exists_coeff_ne_zero f₁.1.ne
  have hCoeffEq := congrArg (fun P : MultiForm s N Ω => P.coeff α) k
  simp only [coeff_C_mul, coeff_map] at hCoeffEq
  have n0 := right_ne_zero_of_mul (hCoeffEq.symm.trans_ne ((map_ne_zero _).2 α0))
  rw [← (div_eq_iff n0).2 hCoeffEq, ← map_div₀, ← map_C, ← map_mul] at k
  obtain ⟨u, hFEq⟩ : ∃ u : Kˣ, F = C (u : K) * linearSubst4 γ.val F₁ := ⟨.mk0 _ (div_ne_zero α0 ((map_ne_zero _).1 n0)), map_injective _ (algebraMap K Ω).injective k⟩
  refine ⟨u⁻¹, γ⁻¹, ?_⟩
  rw [hFEq, (o.linearSubst4 s N K _).2.2.1, (o.linearSubst4 s N K F₁).2.1, Units.mul_inv, (o.linearSubst4 s N K F₁).1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact f.mem_toFinset.2 m₁

end ProjectiveVarieties2.D
