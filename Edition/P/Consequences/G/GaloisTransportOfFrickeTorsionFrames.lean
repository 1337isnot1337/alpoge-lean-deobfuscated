/- Reading edition
Relates Fricke values to uniformization coordinates under lattice scaling and identifies
the action of a complex automorphism on torsion points through a signed frame matrix.
-/

module
public import P.Consequences.F.FrickeValuesDetermineMatricesUpToSign
public import P.Consequences.F.FramePeriodLatticeHomothety
public import P.Consequences.S.ScaledLatticeTorsionParametrization
public import P.Consequences.W.WeierstrassUniformizationHom
public import P.Consequences.T.TorsionHomomorphismMatrices
public import P.Consequences.S.SmallFamilyMatrixAgreementRigidity
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def latticeScalingEquiv3 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma eisenstein_series_scaled_lattice {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeScalingEquiv3 L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_p_scaled_lattice {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticeScalingEquiv3 L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma fricke_eq_scaled_uniformization_x {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : IsCompatiblePeriodPair V Λ) (hc : c ≠ 0)
    (hCardLe18 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPairOf σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    frickeFunction 0 p u σ = V.c₄ * V.c₆ / V.Δ * (uniformizationX V Λ (c * torsionPoint p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (periodPairOf σ).lattice := fun z => by
    rw [hCardLe18]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (periodPairOf σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_series_scaled_lattice hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (periodPairOf σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_series_scaled_lattice hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * latticeC4 σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [latticeC4]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * latticeC6 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [latticeC6]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * latticeDiscriminant σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [latticeDiscriminant]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : uniformizationX V Λ (c * torsionPoint p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * torsionWeierstrassP p u σ := by
    rw [uniformizationX, sub_add_cancel, weierstrass_p_scaled_lattice hc h, torsionWeierstrassP]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * latticeC4 σ * ((c ^ 6)⁻¹ * latticeC6 σ) / ((c ^ 12)⁻¹ * latticeDiscriminant σ) *
      ((c ^ 2)⁻¹ * torsionWeierstrassP p u σ) =
      (c ^ 12)⁻¹ * (latticeC4 σ * latticeC6 σ * torsionWeierstrassP p u σ) / ((c ^ 12)⁻¹ * latticeDiscriminant σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_torsion_map_eq_signed_action (f : Frame W p L) (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (hDeriv5 : IsCompatiblePeriodPair (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (hLatticeOneScale : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c₁ * ω)
    (hBetaPowLeLambda : IsCompatiblePeriodPair (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (hLatticeTwo : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (periodPairOf (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      mapAffinePointTo (τ : ℂ →+* ℂ) h (weierstrassPoint (W.map (f.ι.comp a)) Λ₁ (c₁ * torsionPoint p v (f.τ a))) =
        weierstrassPoint (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * torsionPoint p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set mappedCurve := W.map (f.ι.comp a)
  set ambient := W.map (f.ι.comp b) with hFrame
  have hF := weierstrassP_surjective_and_fibers
  obtain ⟨e₁, he₁, heOneSpec2⟩ := exists_scaled_torsion_parametrization (f.τ a) p hDeriv5 hc₁ hLatticeOneScale
  obtain ⟨e₂, he₂, heTwoSpec⟩ := exists_scaled_torsion_parametrization (f.τ b) p hBetaPowLeLambda hc₂ hLatticeTwo
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [jInv2, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [jInv2, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [jInv2, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : ambient.c₄ * ambient.c₆ / ambient.Δ ≠ 0 := by
    rw [hFrame, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have hDetAux4 : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (uniformizationX mappedCurve Λ₁ (c₁ * torsionPoint p v (f.τ a))) =
      uniformizationX ambient Λ₂ (c₂ * torsionPoint p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (frickeFunction 0 p v (f.τ a)) = frickeFunction 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.compat12, hτ, f.xi_apply_galois, f.compat12]
    rw [fricke_eq_scaled_uniformization_x p hDeriv5 hc₁ hLatticeOneScale v,
      fricke_eq_scaled_uniformization_x p hBetaPowLeLambda hc₂ hLatticeTwo (f.S s a *ᵥ v)] at key
    have hc₄ : τ mappedCurve.c₄ = ambient.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ mappedCurve (τ : ℂ →+* ℂ)).symm
    have hC6 : τ mappedCurve.c₆ = ambient.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ mappedCurve (τ : ℂ →+* ℂ)).symm
    have hd : τ mappedCurve.Δ = ambient.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ mappedCurve (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ mappedCurve.b₂ = ambient.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ mappedCurve (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, hC6, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have hpPow : ∀ v, torsionHomMatrix e₁ e₂ (mapAffinePointTo (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      torsionHomMatrix e₁ e₂ (mapAffinePointTo (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases hWitness : v = 0
    · left
      simp [hWitness]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [torsion_matrix_apply2 he₂, map_neg, heOneSpec2, heTwoSpec]
    have hza : c₁ * torsionPoint p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← weierstrassPoint_eq_zero_iff hF hDeriv5, ← heOneSpec2]
      exact fun h₀ => hWitness (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * torsionPoint p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← weierstrassPoint_eq_zero_iff hF hBetaPowLeLambda, ← heTwoSpec]
      exact fun h₀ => hWitness (eq_zero_of_mulVec_eq_zero hDetAux4 (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := weierstrassPoint_exists_some hF hDeriv5 hza
    obtain ⟨hnb, hPb⟩ := weierstrassPoint_exists_some hF hBetaPowLeLambda hzb
    obtain ⟨h', hMapEq12⟩ := map_affine_point_to_some (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, hMapEq12, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := matrix_agreement_rigidity p {1, -1} (torsionHomMatrix e₁ e₂
      (mapAffinePointTo (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (hpPow v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      mapAffinePointTo (τ : ℂ →+* ℂ) h (weierstrassPoint mappedCurve Λ₁ (c₁ * torsionPoint p v (f.τ a))) =
        weierstrassPoint ambient Λ₂ (c₂ * torsionPoint p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← heOneSpec2, ← heTwoSpec, ← torsion_matrix_apply2 he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end ArithmeticResults.DegreeTheory
