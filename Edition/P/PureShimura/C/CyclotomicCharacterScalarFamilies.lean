/- Reading edition
Shows the p-adic cyclotomic character satisfies the cyclotomic action predicate and is the
unique such unit, and that diagonal scalar matrices built from its powers form a
degree-compatible family.
-/

import P.PureShimura.P.PrimeUniverseBasicLemmas
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.S.SmallPrimeLevelGaloisStructures

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.A
open Matrix Complex PadicInt
open Transfer4 (RulePiece)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem eq_self_of_valuation_approx_rat (v : RulePiece p) {σ : IsIntegralAutomorph} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem pieceRange (hBase76 : GaloisFixedFieldDescent) (u : Upper p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (hBase76 p u a h2).2 ((hBase76 p u a h2).1 fun _ s => eq_self_of_valuation_approx_rat u.v s.1 ha) (eq_self_of_valuation_approx_rat u.v (fun a => (u.v.fr a).1) ha)
theorem hgIntegrable {D : Datum2} {C : D.ThetaFamilyData} {u : Upper p} {w : normProduct.Place2 p} (e : ValuationCompatible u w) {y : Vec2 D.n ℝ} (g : SourceHypotheses.Good C u.v y) : normProduct.inSomeLocalChart w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : Transfer4.digitIndex C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (valuation_lt_one_iff e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev ratIndicator (p : ℕ) [Fact p.Prime] : IsIntegralAutomorph →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem cyclotomic_character_spec (σ : IsIntegralAutomorph) : IsCyclotomicCharacter2 σ (ratIndicator p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem eq_cyclotomicCharacter {σ : IsIntegralAutomorph} {z : ℤ_[p]ˣ} (h : IsCyclotomicCharacter2 σ z) : z = ratIndicator p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (cyclotomic_character_spec σ i _ r.pow_eq_one))))
def charPowDiagonal (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : IsIntegralAutomorph) : SquareMatrix n ℤ_[p] := diagonal fun _ => (ratIndicator p σ ^ w).1
theorem curve_valuation_ratio_cases (u : Upper p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.AllAlgebraic {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem scalar_family_degree_compatible (u : Upper p) (w : ℤ) : u.DegreeCompatible ∅ (charPowDiagonal p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [charPowDiagonal], fun σ _ τ _ => by
    simp [charPowDiagonal, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, curve_valuation_ratio_cases u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (ratIndicator p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← cyclotomic_character_spec σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (ratIndicator p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (ratIndicator p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (ratIndicator p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (ratIndicator p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, charPowDiagonal, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : Upper p → (IsIntegralAutomorph → SquareMatrix n ℤ_[p]) → SquareMatrix n ℂ} (s : MainAssembly2 S) (u : Upper p) {ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]} (r : u.DegreeCompatible ∅ ρ) (P : SquareMatrix n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (cartan_form_lie_y (ρ σ)).map u.j = u.j (ratIndicator p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.exists_integral_conjugate u ∅ ρ _ _ r (scalar_family_degree_compatible u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, cartan_form_lie_y, charPowDiagonal, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (ratIndicator p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (ratIndicator p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (scalar_family_degree_compatible u w) fun σ _ z c => by rw [eq_cyclotomicCharacter c]; rfl, smul_eq_diagonal_mul]
theorem consequence_of_common_and_shared {D : Datum2} {y : Vec2 D.n ℝ} (h : y ∈ D.X) : D.bracket2 y * D.bracket2 y = D.bracket2 y ∧ D.bracket2 y * D.pm y = 0 ∧ D.pm y * D.bracket2 y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.bracket2 y = I • D.complexAdjoint y := by
  have c : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := L.ad_complex_cube (connectedComponentIn_subset _ _ h)
  have a : D.complexAdjoint y ^ 2 = -(I • D.complexAdjoint y * I • D.complexAdjoint y) := by simp [pow_two, smul_smul]
  have b : I • D.complexAdjoint y * (I • D.complexAdjoint y * I • D.complexAdjoint y) = I • D.complexAdjoint y := by
    rw [← neg_neg (I • D.complexAdjoint y * I • D.complexAdjoint y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [Datum2.bracket2, Datum2.pm, a]
  generalize I • D.complexAdjoint y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem hCeilLtSize (hBase76 : GaloisFixedFieldDescent) (tor : H.ConditionalRationalTorsionBound) (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (good : hasTranslationInvariantSize.unipotentGrowth) (hAux67 : PadicComparisonExists) (main_of_countable_algebraicClosure : universeConstructionInputs) (sigma_equivariant : transferAcrossDomain) (cyc : cyclotomicActionAtBasepoint) (S : Scheme2)
    (hSelection2 : LatticeModel.hasUniformReductionData S) (con : boundedRepresentatives S) : TangentFrameCondition S := fun D selectionMatrix y k hyMem r hRelZero => by
  obtain ⟨g, c, ζ, z, hSelection2⟩ := hSelection2 D selectionMatrix
  obtain ⟨c', ζ', z', con⟩ := con D selectionMatrix
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g selectionMatrix
  have le : D.partner D.y₀ ≤ g.𝔱 := sInf_le g.hundred_le_lam.1.2
  have cm : D.IsSpecialPoint D.y₀ := ⟨g.hundred_le_lam.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.hundred_le_lam.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, hKSpec, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, hNPos, hNSpec⟩ := (good D (S.C D)).1 k y hyMem
  haveI := hyMem.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := instCharPResidue (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have hundred_le_lam : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have hZetaPairMemSup : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hKZeroLeSup : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hKLeSup : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := hSelection2 p v (by omega) one.1 (fx _ (hZetaPairMemSup _ (.inl rfl)))
  obtain ⟨u, hUEq, hUSpec⟩ := main_of_countable_algebraicClosure.1 p e.toLoc
  have hPowerOfTwoConstraints : ValuationCompatible u e.w := fun x => by rw [hUEq]; exact e.hMemIff14 x
  have hSupMemRange : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    pieceRange hBase76 u (by omega) (by rw [hUEq]; exact one.2 a ha)
  have hSupMemK : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := hSupMemRange a ha; exact (u.hj b).1
  obtain ⟨sigma, hSigmaSpec⟩ := hAux67 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (sigma_equivariant D (S.C D) p sigma hSigmaSpec).1 u y ⟨hyMem.1, hSupMemK _ (l1 hyMem.2.2.1), fun i j => hSupMemK _ (l1 (hyMem.2.2.2 i j))⟩
  obtain ⟨thetaZero, t₀, -⟩ := (sigma_equivariant D (S.C D) p sigma hSigmaSpec).1 u _ ⟨h₀.1, hSupMemK _ (hKZeroLeSup h₀.2.2.1), fun i j => hSupMemK _ (hKZeroLeSup (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : thetaZero = (-ε) • I • permutationTags D.y₀ := by
    obtain ⟨-, ρ, mk, shifted_power_root_bound, a⟩ := t₀
    obtain ⟨p1, p2, hNegFirst, hNegSecond, hCommonConsequence⟩ := consequence_of_common_and_shared h₀.1
    have f := fun σ h => cyc u hUEq hUSpec σ h _ _ (cyclotomic_character_spec σ) (mk σ h)
    have m1 := fun i j => hSupMemRange _ (hKLeSup (hK i j).1)
    have hEntryMem := fun i j => hSupMemRange _ (hKLeSup (hK i j).2)
    have hEpsBound := wt hSigmaSpec u shifted_power_root_bound _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have hNegEpsBound := wt hSigmaSpec u shifted_power_root_bound _ (-ε) hEntryMem fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, hNegFirst, hNegSecond, mul_one]; module
    have hZeroBound := wt hSigmaSpec u shifted_power_root_bound (1 - D.bracket2 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (hEntryMem i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, hNegFirst, hNegSecond, mul_one, one_mul, zpow_zero]; module
    apply L.ad_injective (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul, L.ad_smul]
    rw [sub_mul, sub_mul, one_mul, hEpsBound, hNegEpsBound] at hZeroBound
    show _ = _ • I • D.complexAdjoint D.y₀
    rw [← hCommonConsequence]; push_cast at hZeroBound ⊢
    linear_combination (norm := module) hZeroBound
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w sigma Q _ y thetaZero θ (by omega) (by rw [hUEq]; exact one.1) (hSupMemRange _ (hZetaPairMemSup _ (.inr rfl))) hPowerOfTwoConstraints hSigmaSpec q ⟨i, ch⟩
      (hgIntegrable hPowerOfTwoConstraints (by rw [hUEq]; exact hNSpec p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, shifted_power_root_bound, a⟩ := t
    obtain ⟨x, x1, hXSpec⟩ := LatticeModel.exists_algebraic_fixing_generator k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact hSigmaSpec.loc u {x} ρ Q ⟨curve_valuation_ratio_cases u x1, shifted_power_root_bound.2.1, fun σ h τ h' => shifted_power_root_bound.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, b1, b2⟩ := shifted_power_root_bound.2.2.2 η h; ⟨b, b1, fun σ h => b2 σ (s h)⟩⟩
      fun σ h => v σ _ (hXSpec σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura2.AdicBranch.A
