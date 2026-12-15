/- Reading edition
Shows that commuting integer matrices give commuting reductions. Uses local product
expansions to find a finite set controlling Galois automorphisms that fix specialized
data.
-/

import P.PureShimura.L.LocalProductExpansionGalois

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LocalExpansionGalois
open MvPolynomial PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2 Siegel2.FrobeniusProjectiveFiltration
open Siegel2.F (embed2)
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : BoxOutputIndex C ζ m l Y} {I : BoundedIndexData C m'} {p : Vec2 D.n ℝ} {Ψ psiWithZero : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem commute_gather_of_same_value {k : ℕ} {A B : SquareMatrix k ℤ} (h : sameValueAt l (A * B) (B * A)) : Commute (gatherAt l A) (gatherAt l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem HasLocalProductExpansion.point2 (S : HasLocalProductExpansion Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ psiWithZero)
    (hb : ∀ o, b o ∈ psiWithZero ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ integralHull u) {ξ : Fin m' → F} (G : BoundedRepresentation Λ F) (ok : G.withinBounds I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial psiWithZero ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (hXiMul : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : integralHull T →+* F) (g : Λ.G), (∀ x, φ x ∈ integralHull ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.slotDegree g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have hTauNeZero : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : psiWithZero ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : psiWithZero => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_ringHom_extending (Polynomial.eval₂RingHom (i.comp (intPolyEval (Subtype.val : psiWithZero → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (intPolyEval fun ψ : psiWithZero => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (intPolyEval Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (intPolyEval _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : psiWithZero => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [intPolyEval]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [intPolyEval, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [hTauNeZero], by simp [intPolyEval, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [intPolyEval, hXiMul, ← hτ]⟩)
  have hWSpec := var_mem_integral_hull w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ integralHull w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨hWSpec (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have hUMem : ∀ o, u o ∈ integralHull w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨hWSpec (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have hTMem : ∀ r, T r ∈ integralHull w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨hWSpec (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : integralHull T ≤ integralHull w := fun _ => map_mem_integralHull_of_gens (.id L) fun r => (hTMem r).1
  have hVMem : ∀ x, V x ∈ integralHull w := fun x => map_mem_integralHull_of_gens (.id L) (fun o => (hUMem o).1) (hV x)
  have hValEq31 : ∀ x ∈ integralHull T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (val_of_cleared_denominator _ h).trans (val_of_cleared_denominator φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.v_spec x).1)
    (G.j.comp φ) (fun o => (hUMem o).1) hVMem fun o => by
      rw [val_comp, (hUMem o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((hValEq31 _ (var_mem_integral_hull T _)).trans (hTMem (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (valuation_pow2 _ (var_mem_integral_hull T _) _).trans e1⟩,
    fun r => ⟨_, (hValEq31 _ (var_mem_integral_hull T _)).trans (hTMem (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← val_coe, hValEq31 _ x.2]
    refine map_mem_integralHull_of_gens (.id F) (fun k => hφ k ▸ ?_) (val_mem_adjoin_of_mem φ (var_mem_integral_hull w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [var_mem_integral_hull _ _, var_mem_integral_hull _ _, mem_integralHull_of_pow_mem S.e0 (hτ ▸ var_mem_integral_hull _ _), var_mem_integral_hull _ _]
  · rw [hValEq31 _ (S.mul_mem_integralHull h), val_mul52 φ (natCast_mem _ _) (m1 ψ h).1, val_natCast2, (m1 ψ h).2]
  · rw [hValEq31 _ (S.v_spec x).2, val_mul52 φ (natCast_mem _ _) (hVMem x), val_natCast2]
    exact congrArg _ (G.j.injective (((val_comp φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem HasLocalProductExpansion.mul_supported (S : HasLocalProductExpansion Λ I.c₀ p Ψ t N e M ν a i J T u V) (theta_values_galois_transform : GaloisConjugationStatement) (pairModel_property : KummerInertiaRootGeneration) (pu : DifferenceCoefficientValuationBound) (key_lemma_holds : PureShimura2.N.InertiaAutomorphismRoot) (isActiveSlot : PowerValuesCommuteWithCells C)
    {x} {k : ComplexSubfield} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : FieldInequalityAt I ζ x fun i => y i) (ad : IsSubalgebraAdmissible D U (x false))
    (pr : D.IsCellProjection U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (hYMem15 : ∀ i, (y i : ℂ) ∈ O)
    (hValPow6 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (hValPi2 : O.valuation π < 1)
    (hMax2 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (hValEq31 : O.valuation (y I.z) = O.valuation π ^ j) (exists_kernel_factorization : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, embed2 (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (hLeMul3 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (hValOne18 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (intPolyEval T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : BoundedRepresentation Λ F) (ev : integralHull ξ →+* ℂ) (gt : G.IsSpecialization3 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ integralHull ξ)
    (φ : integralHull T →+* F) (g : Λ.G) (hAtZero3 : ∀ x, φ x ∈ integralHull ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (hCombined3 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (hConstraint : ∀ x, val φ (ν * V x) = ν * Λ.slotDegree g (G.U false) x) : ∃ s : Finset (integralHull ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.slotDegree g (G.U false) a) → fiberTranslationCentralizer Λ (gatherAt l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have hDivisorSpec := isUnit_of_dvd2 (dvd_mul_right _ _) hValOne18
  have hNuNeZero := nz (isUnit_of_dvd2 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have hJNeZero : j ≠ 0 := by rintro rfl; exact exists_kernel_factorization (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : integralHull T →+* ℂ, ∀ b ∈ integralHull T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ hAtZero3), fun b h => by
    rw [val_of_cleared_denominator _ h, val_of_cleared_denominator φ h, val_of_cleared_denominator ev (hAtZero3 _)]; rfl⟩
  have hQMem : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : integralHull T, q b ∈ O := fun O h b => by
    rw [← val_coe, hq _ b.2, val_coe]
    exact mem_integral_hull_iff.1 (val_mem_adjoin_of_mem ev (var_mem_integral_hull ξ) (hAtZero3 b) (hAtZero3 b)) O fun i => hy i ▸ h i
  have hQAlgebraic : ∀ b : integralHull T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((mem_all_valuation_iff_integral (algebraMap ℚ ℂ)).2 fun O h => hQMem O (fun i =>
    (mem_all_valuation_iff_integral (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have hValPowEqY : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (var_mem_integral_hull T _), ← hy, ← f1, val_of_cleared_denominator φ (var_mem_integral_hull T _), valuation_pow2 ev (hAtZero3 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← hValPowEqY, h, zero_pow S.e0.ne'])
  have hValMulNEq : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.mul_mem_integralHull h), hCombined3 ψ h, val_mul52 ev (natCast_mem _ _) (var_mem_integral_hull ξ _), val_natCast2, hy]
  have hValEvMulNu : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [val_mul52 ev (natCast_mem _ _) (mU z), val_natCast2, gt]
  have hValQMulNu : ∀ z, val q (ν * V z) = ν * Λ.slotDegree g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.v_spec z).2, hConstraint]; exact hValEvMulNu _
  obtain ⟨W, hW⟩ := hermitianDomain2 (integralHull T).subtype Subtype.val_injective q O (hQMem O hYMem15)
  have lt : ∀ b ∈ integralHull T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => val_of_cleared_denominator q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (val_natCast2 q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨hQMem O hYMem15 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, hValPowEqY, hValEq31]; exact pow_lt_one₀ zero_le' hValPi2 hJNeZero)) hValOne18 fun ψ h => ⟨(hValPow6 ψ h).1, by
        rw [hValMulNEq ψ h, map_mul, hDivisorSpec, one_mul, (hValPow6 ψ h).2, ← hValPowEqY, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.pow_eq_of_valuation_lt_one (y := y) (z := z) pu (fun r => (hW ⟨_, var_mem_integral_hull T r⟩).1)
    (S.exists_poly_derivation_extends key_lemma_holds (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un hLeMul3) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.hPairEq ι (S.fixes_tower_of_fixes_up ι (alg_equiv_fixes_var ι)) (val q · = 0) (fun b c d f h => by rw [val_mul52 q c f, h, zero_mul])
      (fun ψ b => (val_sub19 q (map_mem_integralHull S.e0 ι _ (S.mul_mem_integralHull b)) (S.mul_mem_integralHull b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [val_mul52 q (natCast_mem _ _) (S.mul_mem_integralHull b), val_natCast2, hValMulNEq ψ b]
        exact mul_ne_zero (nz hDivisorSpec) (mul_ne_zero (nz hDivisorSpec) (O.valuation.ne_zero_iff.1
          ((hValPow6 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have hAutAction : ∀ (ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.slotDegree γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.slotDegree (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => eq_of_forall_U_eq Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ hNuNeZero ((hValQMulNu (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, hSigmaSpec⟩ := pairModel_property k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow hJNeZero] at hValEq31; exact z0 (O.valuation.zero_iff.1 hValEq31)) hValPi2 hMax2 hValEq31 exists_kernel_factorization hLeMul3 hValPowEqY
  obtain ⟨ι₀, h₀⟩ := powAct S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (up_mem_adjoin r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.act2 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.mul_mem_integralHull b)).symm.trans (by
    rw [hValMulNEq ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have hSigmaFixZeta : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := theta_values_galois_transform D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 hSigmaFixZeta fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.is_galois_of_algebraic_alg_closed σ _ _ w hSigmaFixZeta mk
  have e₀ := hAutAction ι₀ γ₀ h a₀ fun z => (h₀ _ (S.v_spec z).2).symm.trans (by
    rw [hValQMulNu, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (map_mem_integralHull S.e0 ι₀ b c) c)).2 (by
    rw [val_sub19 q (map_mem_integralHull S.e0 ι₀ b c) c, ← h₀ b c, val_of_cleared_denominator q c]; exact s1 _ (hQAlgebraic _) (hQMem O hYMem15 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, fiberTranslationCentralizer Λ (gatherAt l v) (g * z.2 * g⁻¹) := fun z hz => by
    have hOneMem := fun ι => mem_integralHull_of_pow_mem (T := T) S.e0 (S.ratio_pow_card_eq_one ι ▸ one_mem _)
    have one := ((valuation_pow2 q (hOneMem z.1) _).symm.trans (congrArg _ (S.ratio_pow_card_eq_one z.1))).trans (val_one2 q)
    obtain ⟨c, hc⟩ := hSigmaSpec (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← val_mul52 q (hOneMem ι₀) (var_mem_integral_hull T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (var_mem_integral_hull T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (hOneMem _) _) (pow_mem (hOneMem _) _))).2 (by
      rw [val_sub19 q (pow_mem (hOneMem _) _) (pow_mem (hOneMem _) _), valuation_pow2 q (hOneMem _), valuation_pow2 q (hOneMem _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (commute_gather_of_same_value (isActiveSlot σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
  have := (isTranscendenceBasis_up S.e0 S.bas).isAlgebraic_field
  have := PureShimura2.N.twoVarietyResultProof (K := baseKernel (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨isLocallyConstant_galois_apply (K := baseKernel (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.slotDegree γ V z) ∧ ¬ fiberTranslationCentralizer Λ (gatherAt l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.slotDegree γ V z) ∧ ¬ fiberTranslationCentralizer Λ (gatherAt l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : integralHull T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => PureShimura2.N.isLocallyConstant_eval b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, hAtZero3 b⟩, fun τ γ b c d => by_contra fun hContradiction => ?_⟩
  obtain ⟨ι, hι⟩ := powAct S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ integralHull T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.act2 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (map_mem_integralHull S.e0 ι _ (S.mul_mem_integralHull h)), hq _ (S.mul_mem_integralHull h), hι _ (S.mul_mem_integralHull h), hCombined3 ψ h, map_mul, map_natCast, b])
  have e' := hAutAction ι γ' γ a' fun z => by
    rw [hq _ (map_mem_integralHull S.e0 ι _ (S.v_spec z).2), hι _ (S.v_spec z).2, hConstraint, map_mul, map_natCast, BoxOutputIndex.slotDegree, d]; exact hValEvMulNu _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ hContradiction⟩)
  have hImageMem := map_mem_integralHull S.e0 ι _ z.2
  refine f ((lt _ (sub_mem hImageMem z.2)).2 ?_)
  rw [hq _ (sub_mem hImageMem z.2), val_sub19 φ hImageMem z.2, hι _ z.2, val_coe]
  exact c _ (Finset.mem_image_of_mem _ hz)

end PureShimura2.H.LocalExpansionGalois
